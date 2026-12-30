import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineDeterminant
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateHodgeTateWeights
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)

theorem res_comp_eq_res_conj {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) (γ g : DworkFamily.St.Γ p) :
    DworkFamily.St.res ((γ : Ql p →+* Ql p).comp j) g = DworkFamily.St.res j (γ⁻¹ * g * γ) := by
  apply AlgEquiv.ext; intro z
  apply ((γ : Ql p →+* Ql p).comp j).injective
  rw [RegularReciprocity.PadicHodgeComparison.res_spec' ((γ : Ql p →+* Ql p).comp j) g z]
  simp only [RingHom.comp_apply]
  rw [RegularReciprocity.PadicHodgeComparison.res_spec' j]
  simp [AlgEquiv.mul_apply]

theorem ht_move {p n : ℕ} [Fact p.Prime] {k : Fld} (fd : FiniteDimensional ℚ k) {P : Ideal Zb}
    {j : Qb →+* Ql p} (hj : DworkFamily.St.Ind j P) (ρ : Rep p n) (γ : DworkFamily.St.Γ p) (M : Multiset ℤ)
    (h : DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j ρ))
    (h' : DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup ((γ : Ql p →+* Ql p).comp j) k P)
      (DworkFamily.St.pullbackToLocalGalois ((γ : Ql p →+* Ql p).comp j) ρ) 1 M) :
    DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j ρ) γ M := by
  have C := RegularReciprocity.PadicHodgeComparison.ctx p
  have hj' : DworkFamily.St.Ind ((γ : Ql p →+* Ql p).comp j) P := TotallyRealModularity.H.i.induces_conjEmbedding γ hj
  have o := RegularReciprocity.PadicHodgeComparison.open_loc C k hj' fd
  obtain ⟨-, -, -, d, -⟩ := C.law.res n (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.localGaloisSubgroup ((γ : Ql p →+* Ql p).comp j) k P)
    (DworkFamily.St.pullbackToLocalGalois j ρ) (DworkFamily.St.pullbackToLocalGalois ((γ : Ql p →+* Ql p).comp j) ρ) 1 γ o
    (fun g hg => by
      rw [RegularReciprocity.PadicHodgeComparison.mem_locR] at hg ⊢
      rwa [res_comp_eq_res_conj] at hg)
    (fun g _ => by simp [DworkFamily.St.pullbackToLocalGalois, res_comp_eq_res_conj])
  have t := ((d (C.law.hodgeTateOfDeRham _ _ _ h)).2 1 M).2 h'
  rwa [one_mul] at t

instance emb_finite {l : ℕ} [Fact l.Prime] (x : WeilDeligneTheory.Pt) : Finite {σ : x.K →+* Ql l // Continuous σ} := by
  refine Finite.of_injective (fun σ : {σ : x.K →+* Ql l // Continuous σ} => σ.1.comp (algebraMap x.k x.K)) ?_
  intro σ τ h
  apply Subtype.ext
  apply RingHom.ext
  intro a
  exact WeilDeligneTheory.F.dense_ext σ.2 τ.2 (fun b => RingHom.congr_fun h b) a

def EmbeddingProductCharacter {l : ℕ} [Fact l.Prime] (x : WeilDeligneTheory.Pt) (m : (x.k →+* Ql l) → ℕ) : x.Kˣ →* (Ql l)ˣ :=
  letI := Fintype.ofFinite {σ : x.K →+* Ql l // Continuous σ}
  ∏ σ : {σ : x.K →+* Ql l // Continuous σ},
    (Units.map σ.1.toMonoidHom) ^ (-(m (σ.1.comp (algebraMap x.k x.K)) : ℤ))

theorem embeddingProductCharacter_val {l : ℕ} [Fact l.Prime] (x : WeilDeligneTheory.Pt) (m : (x.k →+* Ql l) → ℕ) (u : x.Kˣ) :
    (EmbeddingProductCharacter x m u : Ql l) = ∏ᶠ σ : {σ : x.K →+* Ql l // Continuous σ},
      σ.1 (u : x.K) ^ (-(m (σ.1.comp (algebraMap x.k x.K)) : ℤ)) := by
  letI := Fintype.ofFinite {σ : x.K →+* Ql l // Continuous σ}
  rw [finprod_eq_prod_of_fintype]
  simp [EmbeddingProductCharacter, Units.coe_prod]

theorem blk_prod {l : ℕ} [Fact l.Prime] {x : WeilDeligneTheory.Pt} {j : Qb →+* Ql l} (hl : (l : Zb) ∈ x.P)
    (hj : PadicHodge.Ind j x.P) (m : (x.k →+* Ql l) → ℕ) :
    LocalCoefficients.Gal.HasBlk x j (fun u => (EmbeddingProductCharacter x m u : Ql l)) (m (j.comp (algebraMap x.k Qb))) := by
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := x) hj
  letI := Fintype.ofFinite {σ : x.K →+* Ql l // Continuous σ}
  let E : {σ : x.K →+* Ql l // Continuous σ} := ⟨e, he.2.1⟩
  have B : ∀ σ : {σ : x.K →+* Ql l // Continuous σ}, LocalCoefficients.Gal.HasBlk x j (fun u : x.Kˣ => σ.1 (u : x.K))
      (if σ = E then -1 else 0) := fun σ => by
    obtain ⟨δ, hδ⟩ := LocalCoefficients.Gal.conj_emb he σ.2
    have hb := LocalCoefficients.Gal.blk_conj hl he δ
    have cond : (∀ a, δ (e a) = e a) ↔ σ = E := by
      constructor
      · intro q; apply Subtype.ext; apply RingHom.ext; intro a; rw [hδ a, q a]
      · intro q a; rw [← hδ a, q]
    rw [if_congr cond rfl rfl] at hb
    convert hb using 2 with u
    exact hδ _
  have B2 := LocalCoefficients.Gal.HasBlk.prod (x := x) (j := j) hj Finset.univ
    (A := fun σ u => σ.1 (u : x.K) ^ (-(m (σ.1.comp (algebraMap x.k x.K)) : ℤ)))
    (h := fun σ => (-(m (σ.1.comp (algebraMap x.k x.K)) : ℤ)) * (if σ = E then -1 else 0))
    (fun σ => (B σ).zpow hj _)
  convert B2 using 1
  · funext u; rw [embeddingProductCharacter_val, finprod_eq_prod_of_fintype]
  · simp only [mul_ite, mul_neg, mul_one, mul_zero, neg_neg]
    rw [Finset.sum_ite_eq' Finset.univ E]
    simp only [Finset.mem_univ, if_true, E]
    congr 2
    exact RingHom.ext fun a => (he.2.2 a).symm

theorem mu_ex {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (x : WeilDeligneTheory.Pt) (ν : AbsGaloisRat → (AutomorphyLiftingStatement.Ol l)ˣ)
    (hν : TensorProductLifting.IsCh x.D ν) (A : x.Kˣ →* (Ql l)ˣ) (χ : (x.v.adicCompletionIntegers x.k)ˣ →* (Ql l)ˣ)
    (hc : Continuous fun u => (χ u : Ql l)) (hf : IsOfFinOrder χ)
    (h : ∀ w : x.W, (w : AbsGaloisRat) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ∀ u : (x.v.adicCompletionIntegers x.k)ˣ,
      ((u : x.v.adicCompletionIntegers x.k) : x.K) = (WeilDeligneTheory.weilReciprocityMap x w : x.K) →
        ((ν w : AutomorphyLiftingStatement.Ol l) : Ql l) = χ u * A (WeilDeligneTheory.weilReciprocityMap x w)) :
    ∃ μ : x.Kˣ →* ℂˣ, Continuous μ ∧
      ∀ w : x.W, ((ν w : AutomorphyLiftingStatement.Ol l) : Ql l) = ι.symm (μ (WeilDeligneTheory.weilReciprocityMap x w)) * A (WeilDeligneTheory.weilReciprocityMap x w) := by
  have W0 : ∀ w : x.W, (w : AbsGaloisRat) ∈ x.D := fun w => (WeilDeligneTheory.weil.le x).2 w.2
  let M : x.W →* (Ql l)ˣ := MonoidHom.mk' (fun w => WeilDeligneTheory.A.uq l (ν w) * (A (WeilDeligneTheory.weilReciprocityMap x w))⁻¹) fun a b => by
    have e : ν (a * b) = ν a * ν b := hν.1 _ (W0 a) _ (W0 b)
    rw [map_mul, Subgroup.coe_mul, e, map_mul, map_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  have Mv : ∀ w : x.W, ((ν w : AutomorphyLiftingStatement.Ol l) : Ql l) = M w * A (WeilDeligneTheory.weilReciprocityMap x w) := fun w => by
    simp [M, WeilDeligneTheory.A.coe_integralUnit_inclusion]
  let w₁ : x.W := ⟨WeilDeligneTheory.Phi x.k x.P, (WeilDeligneTheory.weil.phi x).1⟩
  have o₁ : WeilDeligneTheory.F.od (WeilDeligneTheory.weilReciprocityMap x w₁) = 1 := by rw [WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, (WeilDeligneTheory.weil.phi x).2.1]; rfl
  have memI : ∀ y : x.Kˣ, y ∈ WeilDeligneTheory.F.CompletionUnits x.v → (y : x.K) ∈ x.v.adicCompletionIntegers x.k := fun y hy => by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂, WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hy]
    simp
  let φ : WeilDeligneTheory.F.CompletionUnits x.v →* (x.v.adicCompletionIntegers x.k)ˣ :=
    { toFun := fun y => ⟨⟨(y.1 : x.K), memI _ y.2⟩, ⟨((y.1⁻¹ : x.Kˣ) : x.K), memI _ (inv_mem y.2)⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have cφ : Continuous φ := by
    rw [Units.continuous_iff]
    constructor
    · exact (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
    · exact (Units.continuous_coe_inv.comp continuous_subtype_val).subtype_mk _
  obtain ⟨n, hn, hχn⟩ := hf.exists_pow_eq_one
  have pw : ∀ u, (χ u : Ql l) ^ n = 1 := fun u => by
    have := congrArg (fun f => ((f u : (Ql l)ˣ) : Ql l)) hχn
    simpa using this
  let T : Set (Ql l) := {z | z ^ n = 1 ∧ z ≠ 1}
  have Tf : T.Finite := (Polynomial.nthRoots n (1 : Ql l)).toFinset.finite_toSet.subset fun z hz => by
    simp [Polynomial.mem_nthRoots hn, hz.1]
  have So : IsOpen {y : WeilDeligneTheory.F.CompletionUnits x.v | (χ (φ y) : Ql l) = 1} := by
    have e : {y : WeilDeligneTheory.F.CompletionUnits x.v | (χ (φ y) : Ql l) = 1} = (fun y => (χ (φ y) : Ql l)) ⁻¹' Tᶜ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff, T, not_and, not_not]
      exact ⟨fun h _ => h, fun h => h (pw _)⟩
    rw [e]
    exact Tf.isClosed.isOpen_compl.preimage (hc.comp cφ)
  have So' : IsOpen (Subtype.val '' {y : WeilDeligneTheory.F.CompletionUnits x.v | (χ (φ y) : Ql l) = 1} : Set x.Kˣ) :=
    (WeilDeligneTheory.F.isOpen_completionUnits x.v).isOpenMap_subtype_val _ So
  let toU : x.Kˣ → (x.v.adicCompletionIntegers x.k)ˣ := fun y => if hy : y ∈ WeilDeligneTheory.F.CompletionUnits x.v then φ ⟨y, hy⟩ else 1
  have toU_mul : ∀ a b, a ∈ WeilDeligneTheory.F.CompletionUnits x.v → b ∈ WeilDeligneTheory.F.CompletionUnits x.v → toU (a * b) = toU a * toU b := by
    intro a b ha hb
    simp only [toU, dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
    rw [← map_mul]; rfl
  have adj : ∀ y : x.Kˣ, y * WeilDeligneTheory.weilReciprocityMap x w₁ ^ (-WeilDeligneTheory.F.od y) ∈ WeilDeligneTheory.F.CompletionUnits x.v := fun y =>
    WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 (by rw [WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, o₁]; ring)
  let Λ : x.Kˣ →* (Ql l)ˣ := MonoidHom.mk'
    (fun y => χ (toU (y * WeilDeligneTheory.weilReciprocityMap x w₁ ^ (-WeilDeligneTheory.F.od y))) * M w₁ ^ WeilDeligneTheory.F.od y) fun a b => by
      have e : a * b * WeilDeligneTheory.weilReciprocityMap x w₁ ^ (-WeilDeligneTheory.F.od (a * b)) =
          (a * WeilDeligneTheory.weilReciprocityMap x w₁ ^ (-WeilDeligneTheory.F.od a)) * (b * WeilDeligneTheory.weilReciprocityMap x w₁ ^ (-WeilDeligneTheory.F.od b)) := by
        rw [WeilDeligneTheory.F.completion_ord_mul, neg_add, zpow_add, mul_mul_mul_comm]
      rw [e, toU_mul _ _ (adj a) (adj b), map_mul, WeilDeligneTheory.F.completion_ord_mul, zpow_add]
      exact mul_mul_mul_comm _ _ _ _
  let μ : x.Kˣ →* ℂˣ := (Units.map ι.toRingHom.toMonoidHom).comp Λ
  refine ⟨μ, ?_, fun w => ?_⟩
  · refine continuous_of_continuousAt_one μ ?_
    refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
    have m1 : (1 : x.Kˣ) ∈ (Subtype.val '' {y : WeilDeligneTheory.F.CompletionUnits x.v | (χ (φ y) : Ql l) = 1} : Set x.Kˣ) :=
      ⟨1, by simp, rfl⟩
    filter_upwards [So'.mem_nhds m1] with y hy
    obtain ⟨y', hy', rfl⟩ := hy
    have od0 : WeilDeligneTheory.F.od y'.1 = 0 := WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 y'.2
    have tu : toU (y'.1 * WeilDeligneTheory.weilReciprocityMap x w₁ ^ (-WeilDeligneTheory.F.od y'.1)) = φ y' := by
      simp only [od0, neg_zero, zpow_zero, mul_one, toU, dif_pos y'.2]
    have c1 : χ (φ y') = 1 := Units.ext hy'
    symm
    simp only [μ, Λ, MonoidHom.comp_apply, MonoidHom.mk'_apply]
    rw [tu, c1, od0, zpow_zero, mul_one, map_one]
  · set o := WeilDeligneTheory.F.od (WeilDeligneTheory.weilReciprocityMap x w)
    set w' : x.W := w * w₁ ^ (-o) with hw'
    have rw' : WeilDeligneTheory.weilReciprocityMap x w' = WeilDeligneTheory.weilReciprocityMap x w * WeilDeligneTheory.weilReciprocityMap x w₁ ^ (-o) := by
      rw [hw', map_mul, map_zpow]
    have od0 : WeilDeligneTheory.F.od (WeilDeligneTheory.weilReciprocityMap x w') = 0 := by
      rw [rw', WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, o₁]; ring
    have i : (w' : AbsGaloisRat) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P := ((WeilDeligneTheory.weil.ker x _ w'.2).1).1 (by
      have := WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x w'
      omega)
    have hin : WeilDeligneTheory.weilReciprocityMap x w' ∈ WeilDeligneTheory.F.CompletionUnits x.v := WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 od0
    have hu : (((toU (WeilDeligneTheory.weilReciprocityMap x w')) : x.v.adicCompletionIntegers x.k) : x.K) = (WeilDeligneTheory.weilReciprocityMap x w' : x.K) := by
      simp only [toU, dif_pos hin]; rfl
    have e1 := h w' i _ hu
    rw [Mv] at e1
    have Mw' : M w' = χ (toU (WeilDeligneTheory.weilReciprocityMap x w')) := Units.ext (mul_right_cancel₀ (A (WeilDeligneTheory.weilReciprocityMap x w')).ne_zero e1)
    have Mw : M w' * M w₁ ^ o = M w := by
      rw [hw', map_mul, map_zpow, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    rw [Mv w]
    congr 1
    have : ((μ (WeilDeligneTheory.weilReciprocityMap x w) : ℂ)) = ι ((Λ (WeilDeligneTheory.weilReciprocityMap x w) : (Ql l)ˣ) : Ql l) := rfl
    rw [this, RingEquiv.symm_apply_apply]
    simp only [Λ, MonoidHom.mk'_apply]
    rw [← rw', ← Mw', Mw]

end ArtinGaloisProofs.ConjugateHodgeTateWeights
