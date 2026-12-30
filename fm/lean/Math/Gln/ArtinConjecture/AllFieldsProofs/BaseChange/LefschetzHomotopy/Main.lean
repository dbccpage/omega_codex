import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.Traces
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.Telescoping
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.ReductionEquivalence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

section Core
variable {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]

private def homotopyNullAny {R : Type} [CommRing R] {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (hom : ∀ i j, K.X i ⟶ L.X j) : Homotopy (Homotopy.nullHomotopicMap hom) 0 := by
  have e : Homotopy.nullHomotopicMap hom =
      Homotopy.nullHomotopicMap' (fun i j (_ : (ComplexShape.down ℕ).Rel j i) => hom i j) := by
    ext i : 1
    simp only [Homotopy.nullHomotopicMap', Homotopy.nullHomotopicMap]
    congr 1
    · simp only [dNext]
      by_cases h : (ComplexShape.down ℕ).Rel i ((ComplexShape.down ℕ).next i)
      · have h' : (ComplexShape.down ℕ).next i + 1 = i := h
        simp [h']
      · simp [K.shape _ _ h]
    · simp only [prevD]
      by_cases h : (ComplexShape.down ℕ).Rel ((ComplexShape.down ℕ).prev i) i
      · simp [h]
      · simp [L.shape _ _ h]
  exact (Homotopy.ofEq e).trans (Homotopy.nullHomotopy' _)

omit [IsDomain W] [IsDiscreteValuationRing W] in
private theorem subsingleton_extendScalars {R : Type} [CommRing R] (r : W →+* R) (M : ModuleCat.{0} W)
    [Subsingleton M] : Subsingleton ((ModuleCat.extendScalars r).obj M) := by
  exact ModuleCat.subsingleton_of_isZero
    ((ModuleCat.extendScalars r).map_isZero (ModuleCat.isZero_of_subsingleton M))

theorem core (I : Ideal W) {C P : ChainComplex (ModuleCat.{0} W) ℕ}
    [∀ i, Module.Free W (C.X i)] [∀ i, Module.Free W (P.X i)] [∀ i, Module.Finite W (P.X i)]
    (hb : ∃ d, ∀ i, d ≤ i → Subsingleton (P.X i)) (u : C ⟶ P)
    (hu : QuasiIso ((extendScalarsChainComplex (IsLocalRing.residue W)).map u)) (f : C ⟶ C) (g : P ⟶ P) (H : Homotopy (f ≫ u) (u ≫ g))
    (t : ∀ i, Module.Dual W (C.X i) ⊗[W] C.X i) (ht : ∃ d, ∀ i, d ≤ i → t i = 0) (s : ∀ i j, C.X i ⟶ C.X j)
    (h : ∀ i x, (f - Homotopy.nullHomotopicMap s).f i x - dualTensorHom W _ _ (t i) x ∈ I • (⊤ : Submodule W (C.X i))) :
    ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace W _ (g.f i).hom - ∑ᶠ i : ℕ, (-1) ^ i * contractLeft W _ (t i) ∈ I := by
  obtain ⟨d₁, hd₁⟩ := hb
  obtain ⟨d₂, hd₂⟩ := ht
  have fin₁ : (Function.support fun i : ℕ => (-1) ^ i * LinearMap.trace W _ (g.f i).hom).Finite := by
    refine (Set.finite_lt_nat d₁).subset fun i hi => ?_
    by_contra hlt
    have := hd₁ i (not_lt.1 hlt)
    exact hi (by
      show (-1) ^ i * LinearMap.trace W _ (g.f i).hom = 0
      rw [Subsingleton.elim (g.f i).hom 0, map_zero, mul_zero])
  have fin₂ : (Function.support fun i : ℕ => (-1) ^ i * contractLeft W _ (t i)).Finite := by
    refine (Set.finite_lt_nat d₂).subset fun i hi => ?_
    by_contra hlt
    exact hi (by
      show (-1) ^ i * contractLeft W _ (t i) = 0
      rw [hd₂ i (not_lt.1 hlt), map_zero, mul_zero])
  have key : ∀ J : Ideal W, J ≠ ⊥ →
      (∀ i x, (f - Homotopy.nullHomotopicMap s).f i x - dualTensorHom W _ _ (t i) x ∈ J • (⊤ : Submodule W (C.X i))) →
      ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace W _ (g.f i).hom - ∑ᶠ i : ℕ, (-1) ^ i * contractLeft W _ (t i) ∈ J := by
    intro J hJ hJh
    obtain ⟨v, ⟨K1⟩, ⟨K2⟩⟩ := exists_homotopyInverse_red J hJ u hu
    obtain ⟨tb, ⟨d₃, hd₃⟩, htbc, htbT⟩ := exists_red_tensor J C f t ⟨d₂, hd₂⟩ s hJh
    let q := Ideal.Quotient.mk J
    let E := ModuleCat.extendScalars q
    let F := extendScalarsChainComplex q
    let T : F.obj C ⟶ F.obj C := F.map f - Homotopy.nullHomotopicMap (fun i j => E.map (s i j))
    have hT : ∀ i, (T.f i).hom = dualTensorHom (W ⧸ J) _ _ (tb i) := htbT
    have hbR : ∃ d, ∀ i, d ≤ i → Subsingleton ((F.obj P).X i) :=
      ⟨d₁, fun i hi => by have := hd₁ i hi; exact subsingleton_extendScalars q (P.X i)⟩
    have HF : Homotopy (F.map f ≫ F.map u) (F.map u ≫ F.map g) := by
      have := E.mapHomotopy H
      simpa only [Functor.map_comp] using this
    have HT : Homotopy (F.map f) T := by
      have e : F.map f = T + Homotopy.nullHomotopicMap (fun i j => E.map (s i j)) := by
        simp only [T, sub_add_cancel]
      exact (Homotopy.ofEq e).trans (((Homotopy.refl T).add (homotopyNullAny _)).trans (Homotopy.ofEq (add_zero T)))
    have Hg : Homotopy (v ≫ T ≫ F.map u) (F.map g) :=
      (((HT.compRight (F.map u)).compLeft v).symm.trans ((HF.compLeft v).trans
        ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans (K1.compRightId (F.map g)))))
    have step1 := finsum_trace_eq_of_homotopy (F.obj P) hbR Hg
    have step2 : ∀ i, LinearMap.trace (W ⧸ J) _ ((v ≫ T ≫ F.map u).f i).hom =
        contractLeft (W ⧸ J) _ (TensorProduct.map ((F.map u ≫ v).f i).hom.dualMap LinearMap.id (tb i)) := by
      intro i
      have := trace_comp_dualTensorHom (v.f i).hom ((F.map u).f i).hom (tb i)
      rw [← hT i] at this
      simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_assoc] using this
    have step3 : ∀ i, contractLeft (W ⧸ J) _ (TensorProduct.map ((F.map u ≫ v).f i).hom.dualMap LinearMap.id (tb i)) =
        contractLeft (W ⧸ J) _ (TensorProduct.map ((Homotopy.nullHomotopicMap K2.hom).f i).hom.dualMap LinearMap.id (tb i)) +
        contractLeft (W ⧸ J) _ (tb i) := by
      intro i
      have hc := K2.comm i
      have e : ((F.map u ≫ v).f i).hom = ((Homotopy.nullHomotopicMap K2.hom).f i).hom + LinearMap.id := by
        rw [hc]; rfl
      have hd : ∀ (A B : ((F.obj C).X i) →ₗ[W ⧸ J] ((F.obj C).X i)), (A + B).dualMap = A.dualMap + B.dualMap := by
        intro A B; ext φ x; simp [LinearMap.dualMap_apply]
      rw [e, hd, TensorProduct.map_add_left, LinearMap.dualMap_id, TensorProduct.map_id,
        LinearMap.add_apply, map_add, LinearMap.id_apply]
    have step4 := finsum_contract_nullHomotopic (F.obj C) tb ⟨d₃, hd₃⟩ T hT K2.hom
    have supp : ∀ φ : ℕ → W ⧸ J, (∀ i, d₃ ≤ i → φ i = 0) → (Function.support φ).Finite := fun φ hφ =>
      (Set.finite_lt_nat d₃).subset fun i hi => by
        by_contra hlt
        exact hi (hφ i (not_lt.1 hlt))
    have e1 : Ideal.Quotient.mk J (∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace W _ (g.f i).hom) =
        ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace (W ⧸ J) _ ((F.map g).f i).hom := by
      have := (Ideal.Quotient.mk J).toAddMonoidHom.map_finsum fin₁
      refine this.trans (finsum_congr fun i => ?_)
      change Ideal.Quotient.mk J ((-1) ^ i * LinearMap.trace W _ (g.f i).hom) = _
      rw [map_mul, map_pow, map_neg, map_one]
      congr 1
      exact (trace_extendScalarsChainComplex J P g i).symm
    have e2 : Ideal.Quotient.mk J (∑ᶠ i : ℕ, (-1) ^ i * contractLeft W _ (t i)) =
        ∑ᶠ i : ℕ, (-1) ^ i * contractLeft (W ⧸ J) _ (tb i) := by
      have := (Ideal.Quotient.mk J).toAddMonoidHom.map_finsum fin₂
      refine this.trans (finsum_congr fun i => ?_)
      change Ideal.Quotient.mk J ((-1) ^ i * contractLeft W _ (t i)) = _
      rw [map_mul, map_pow, map_neg, map_one]
      congr 1
      exact (htbc i).symm
    have e3 : ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace (W ⧸ J) _ ((F.map g).f i).hom =
        ∑ᶠ i : ℕ, (-1) ^ i * contractLeft (W ⧸ J) _ (tb i) := by
      rw [← step1]
      have e4 : (∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace (W ⧸ J) _ ((v ≫ T ≫ F.map u).f i).hom) =
          ∑ᶠ i : ℕ, ((-1) ^ i * contractLeft (W ⧸ J) _
            (TensorProduct.map ((Homotopy.nullHomotopicMap K2.hom).f i).hom.dualMap LinearMap.id (tb i)) +
            (-1) ^ i * contractLeft (W ⧸ J) _ (tb i)) :=
        finsum_congr fun i => by rw [step2 i, step3 i, mul_add]
      rw [e4, finsum_add_distrib (supp _ ?_) (supp _ ?_), step4, zero_add]
      · intro i hi
        show (-1) ^ i * contractLeft (W ⧸ J) _ _ = 0
        rw [hd₃ i hi, map_zero, map_zero, mul_zero]
      · intro i hi
        show (-1) ^ i * contractLeft (W ⧸ J) _ (tb i) = 0
        rw [hd₃ i hi, map_zero, mul_zero]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e1, e2, e3, sub_self]
  by_cases hI : I = ⊥
  · subst hI
    have hm : maximalIdeal W ≠ ⊤ := (maximalIdeal.isMaximal W).ne_top
    have hne : ∀ a : ℕ, maximalIdeal W ^ (a + 1) ≠ ⊥ := by
      intro a
      rw [← Ideal.zero_eq_bot]
      exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact IsDiscreteValuationRing.not_a_field W)
    have hall : ∀ n : ℕ, ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace W _ (g.f i).hom -
        ∑ᶠ i : ℕ, (-1) ^ i * contractLeft W _ (t i) ∈ maximalIdeal W ^ n := by
      intro n
      cases n with
      | zero => simp
      | succ a => exact key _ (hne a) (fun i x => Submodule.smul_mono_left bot_le (h i x))
    have hinf := (Submodule.mem_iInf _).2 hall
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hm] at hinf
    exact hinf
  · exact key I hI h

end Core
end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
