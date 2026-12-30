import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.MultiplicityIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.ArchimedeanEquality
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LEpsilonFactorComparison₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par
variable {x : LocalCorrespondence.LF} {m n : ℕ}

theorem detOn_conj (f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (A B : Mat n)
    (h : ∀ a, f (A.mulVecLin a) = B.mulVecLin (f a)) (S : Submodule ℂ (Fin n → ℂ)) :
    detOn A S = detOn B (S.map f.toLinearMap) := by
  have e : (∀ a ∈ S, A.mulVecLin a ∈ S) ↔
      ∀ a ∈ S.map f.toLinearMap, B.mulVecLin a ∈ S.map f.toLinearMap := by
    constructor
    · rintro hA _ ⟨a, ha, rfl⟩
      exact ⟨_, hA a ha, h a⟩
    · intro hB a ha
      obtain ⟨b, hb, he⟩ := hB _ ⟨a, ha, rfl⟩
      have : b = A.mulVecLin a := f.injective (he.trans (h a).symm)
      exact this ▸ hb
  unfold detOn
  by_cases hA : ∀ a ∈ S, A.mulVecLin a ∈ S
  · rw [dif_pos hA, dif_pos (e.1 hA), ← LinearMap.det_conj _ (f.submoduleMap S)]
    refine congrArg LinearMap.det (LinearMap.ext fun b => Subtype.ext ?_)
    show f (A.mulVecLin ((f.submoduleMap S).symm b : S)) = B.mulVecLin b
    rw [h]
    congr 1
    exact f.apply_symm_apply _
  · rw [dif_neg hA, dif_neg (mt e.2 hA)]

theorem iso_facts {V U : WD x n} (h : V.Iso U) (Φ : x.W) :
    (∀ s, V.WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ s) ∧ ∀ (ε : LocalCorrespondence.EpsilonFactorFunction) (ψ : AddChar x.K Circle) (s : ℂ),
      V.eps ε Φ ψ s = U.eps ε Φ ψ s := by
  obtain ⟨X, hN, hρ⟩ := h
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear X.val.mulVecLin (X⁻¹).val.mulVecLin
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun a => by simp [Matrix.mulVec_mulVec])
  have hf : ∀ a, f a = X.val *ᵥ a := fun a => rfl
  have cρ : ∀ w a, f (V.ρ w *ᵥ a) = U.ρ w *ᵥ f a := fun w a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hρ]
  have cN : ∀ a, f (V.N *ᵥ a) = U.N *ᵥ f a := fun a => by
    rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN]
  have e1 : U.inv = V.inv.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero, ← cρ, f.injective.eq_iff]
  have e2 : U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy.map f.toLinearMap := by
    ext a
    obtain ⟨b, rfl⟩ := f.surjective a
    rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    simp only [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, e1, Submodule.mem_map_equiv, f.symm_apply_apply, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, ← cN, f.map_eq_zero_iff]
  have c : ∀ (t : ℂ) a, f ((t • V.ρ Φ).mulVecLin a) = (t • U.ρ Φ).mulVecLin (f a) := fun t a => by
    show f ((t • V.ρ Φ) *ᵥ a) = (t • U.ρ Φ) *ᵥ f a
    simp only [Matrix.smul_mulVec, map_smul, cρ]
  refine ⟨fun s => ?_, fun ε ψ s => ?_⟩
  · rw [WD.WeilDeligneLFactorInv, WD.WeilDeligneLFactorInv, e2]
    refine detOn_conj f _ _ (fun a => ?_) _
    show f ((1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ a) = (1 - (x.q : ℂ) ^ (-s) • U.ρ Φ) *ᵥ f a
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, Matrix.smul_mulVec, map_smul, cρ]
  · have ht : V.tr = U.tr := by
      funext w
      show (V.ρ w).trace = (U.ρ w).trace
      rw [← Matrix.trace_units_conj X (V.ρ w), ← hρ w, mul_assoc, Units.mul_inv, mul_one]
    rw [WD.eps, WD.eps, ht, e1, e2, detOn_conj f _ _ (c _), detOn_conj f _ _ (c _)]

theorem differentiable_Linv (V : WD x n) (Φ : x.W) : Differentiable ℂ (V.WeilDeligneLFactorInv Φ) := by
  rw [show V.WeilDeligneLFactorInv Φ = fun s => _ from funext (ArtinGaloisProofs.e_e22.invLFactor_eq_prod V Φ)]
  exact ArtinGaloisProofs.e_e22.diff_prod (fun l s => 1 - (x.q : ℂ) ^ (-s) * l)
    (fun l => (((differentiable_neg.const_cpow (.inl (LocalFieldBasicFacts.q_ne x)))).mul_const l).const_sub 1) _

section inf
variable {F : Type} [Field F] [NumberField F]

theorem diff_invLFactorInfinite (φ : Fam F) : Differentiable ℂ (invLFactorInfinite φ) := by
  unfold invLFactorInfinite
  refine Differentiable.fun_finsetProd fun w _ => ?_
  by_cases h : w.IsReal
  · simpa only [dif_pos h] using ArtinGaloisProofs.e_e22.differentiable_invLFactorReal (φ.re w h)
  · simpa only [dif_neg h] using ArtinGaloisProofs.e_e22.differentiable_invLFactorComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h))

theorem realCharacter_one₅ (e : ℕ) (u : ℂ) : ArchimedeanLanglandsParameter.realQuasiCharacter e u 1 = 1 := by simp [ArchimedeanLanglandsParameter.realQuasiCharacter]

theorem chC_one (l : ℤ) (u : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u 1 = 1 := by simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]

theorem toNat_odd (e : ℕ) : (decide (Odd e)).toNat = e % 2 := by
  rcases Nat.even_or_odd e with h | h
  · simp [Nat.even_iff.1 h, Nat.odd_iff]
  · simp [Nat.odd_iff.1 h, h]

omit [NumberField F] in
theorem realFac {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {P : RealParameter₄} (h : HasRealParameter₂ a P) (s : ℂ) :
    CompletedLFunctionResults.ArchLocalLFactorInv a True s = invLFactorReal P s ∧ CompletedLFunctionResults.archimedeanEpsilon a True 1 s = epsilonReal P := by
  obtain ⟨b, l, u, e, j, hj, hW, he, rfl⟩ := h
  obtain ⟨h1, h2⟩ := (CompletedLFunctionTheory.coord F τ n a b l u 1 s hW).2 e j hj he
  rw [h1, h2]
  unfold invLFactorReal epsilonReal SymmetricPowerDeduction.Loc.ParameterLFactorInv SymmetricPowerDeduction.Loc.parameterEpsilon
  constructor <;> simp only [← Multiset.mapAddMonoidHom_apply, map_sum, Multiset.prod_sum,
      Finset.prod_filter, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rcases lt_trichotomy (l i) 0 with hl | hl | hl
    · rw [if_neg hl.ne, if_neg hl.le.not_gt, dif_neg (by omega), if_neg hl.ne]
      simp
    · rw [if_pos hl, if_neg (by omega), dif_neg (by omega), if_pos hl]
      simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.RealWeilLFactorInv, toNat_odd]
      congr 2
      apply Complex.ext <;> simp
    · rw [if_neg hl.ne', if_pos hl, dif_pos (by omega)]
      have hc : ((l i).toNat : ℂ) = (l i : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hl.le
      simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.RealWeilLFactorInv, hc]
      congr 2
      apply Complex.ext <;> simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rcases lt_trichotomy (l i) 0 with hl | hl | hl
    · rw [if_neg hl.ne, if_neg hl.le.not_gt, dif_neg (by omega), if_neg hl.ne]
      simp
    · rw [if_pos hl, if_neg (by omega), dif_neg (by omega), if_pos hl]
      simp [WeilDeligneTheory.locR, WeilDeligneTheory.realEpsilon, toNat_odd, realCharacter_one₅]
    · rw [if_neg hl.ne', if_pos hl, dif_pos (by omega)]
      have hc : l i + 1 = (((l i).toNat + 1 : ℕ) : ℤ) := by omega
      rw [hc, zpow_natCast]
      simp [WeilDeligneTheory.locR, WeilDeligneTheory.realEpsilon, realCharacter_one₅]

omit [NumberField F] in
theorem complex_linv_eps_eq {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {P : ComplexParameter₅} (h : HasComplexParameter₂ a P) (s : ℂ) :
    CompletedLFunctionResults.ArchLocalLFactorInv a False s = invLFactorComplex P s ∧ CompletedLFunctionResults.archimedeanEpsilon a False 1 s = epsilonComplex P := by
  obtain ⟨b, l, u, hW, rfl⟩ := h
  obtain ⟨h1, h2⟩ := (CompletedLFunctionTheory.coord F τ n a b l u 1 s hW).1
  rw [h1, h2]
  unfold invLFactorComplex epsilonComplex
  constructor <;> simp only [← Multiset.mapAddMonoidHom_apply, map_sum, Multiset.prod_sum]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [Nat.cast_natAbs]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Int.abs_eq_natAbs, zpow_natCast]
    simp [chC_one]

theorem re_congr (φ : Fam F) {w w' : InfinitePlace F} (e : w' = w) (h : w.IsReal) (h' : w'.IsReal) :
    φ.re w' h' = φ.re w h := by subst e; rfl

theorem co_congr (φ : Fam F) {w w' : InfinitePlace F} (e : w' = w) (h : w.IsComplex) (h' : w'.IsComplex) :
    φ.co w' h' = φ.co w h := by subst e; rfl

theorem infFac {A : CompletedLFunctionResults.Aux F} (hc : A.c = 1) (ht : ∀ w, A.t w = w.embedding) (ε : LocalCorrespondence.EpsilonFactorFunction) {φ : Fam F}
    {ψ : AutomorphicRepresentation.Fam F φ.n} (h : IsSameParameterFamily φ ψ) (w : InfinitePlace F) (s : ℂ) :
    (CompletedLFunctionResults.InverseLocalLFactor₂ A ψ (.inr w) s = if hw : w.IsReal then invLFactorReal (φ.re w hw) s
      else invLFactorComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 hw)) s) ∧
    CompletedLFunctionResults.epsAt ε A ψ (.inr w) s = if hw : w.IsReal then epsilonReal (φ.re w hw)
      else epsilonComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 hw)) := by
  simp only [CompletedLFunctionResults.InverseLocalLFactor₂, CompletedLFunctionResults.epsAt, hc, Units.val_one, map_one]
  have hm := InfinitePlace.mk_embedding w
  have key : ∀ τ : F →+* ℂ, τ = w.embedding → ∀ p : Prop, (p ↔ w.IsReal) →
      (CompletedLFunctionResults.ArchLocalLFactorInv (ψ.inf τ) p s = if hw : w.IsReal then invLFactorReal (φ.re w hw) s
        else invLFactorComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 hw)) s) ∧
      CompletedLFunctionResults.archimedeanEpsilon (ψ.inf τ) p 1 s = if hw : w.IsReal then epsilonReal (φ.re w hw)
        else epsilonComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 hw)) := by
    rintro τ rfl p hp
    by_cases hw : w.IsReal
    · have hP := h.2.1 w.embedding (hm.symm ▸ hw)
      rw [re_congr φ hm hw] at hP
      obtain rfl : p = True := eq_true (hp.2 hw)
      simp only [dif_pos hw]
      exact realFac hP s
    · have hw' := InfinitePlace.not_isReal_iff_isComplex.1 hw
      have hP := h.2.2 w.embedding (hm.symm ▸ hw')
      rw [if_pos (by rw [hm]), co_congr φ hm hw'] at hP
      obtain rfl : p = False := eq_false (mt hp.1 hw)
      simp only [dif_neg hw]
      exact complex_linv_eps_eq hP s
  exact key _ (ht w) _ Iff.rfl

end inf
end ArtinGaloisProofs.LEpsilonFactorComparison₂
