import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ConjugateSelfDualDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.DeterminantWeight
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.DeterminantWeightDivisibility
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}
  {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} {r : DworkFamily.St.Rep p C.N}

def del (r : DworkFamily.St.Rep p C.N) (g : GQ) : PadicHodge.Qp p := (r g).val.det

theorem det_castRep {n m : ℕ} (h : m = n) (ρ : DworkFamily.St.Rep p n) (g : GQ) :
    (ArtinGalois.BMid.castRepDimension h ρ g).val.det = (ρ g).val.det := by
  subst h; rfl

theorem bel' (hL : Linked C k w ι f r) : ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension hL.rank r) := hL.bel

theorem del_cont (hL : Linked C k w ι f r) : ContinuousOn (del r) (DworkFamily.St.Gal k) :=
  (continuous_id.matrix_det.comp_continuousOn (bel' hL).2.1.2).congr fun g _ => (det_castRep hL.rank r g).symm

theorem del_mul (hL : Linked C k w ι f r) {a b : GQ} (ha : a ∈ DworkFamily.St.Gal k) (hb : b ∈ DworkFamily.St.Gal k) :
    del r (a * b) = del r a * del r b := by
  have := congrArg (fun M => (Units.val M).det) ((bel' hL).2.1.1 a ha b hb)
  simpa [del, det_castRep] using this

theorem del_ne (g : GQ) : del r g ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (r g).isUnit).ne_zero

theorem del_one (hL : Linked C k w ι f r) : del r 1 = 1 := by
  have := del_mul hL (one_mem _) (one_mem (DworkFamily.St.Gal k))
  rw [one_mul] at this
  exact mul_left_cancel₀ (del_ne 1) (by rw [mul_one]; exact this.symm)

theorem del_conj (hL : Linked C k w ι f r) {a x : GQ} (ha : a ∈ DworkFamily.St.Gal k) (hx : x ∈ DworkFamily.St.Gal k) :
    del r (a⁻¹ * x * a) = del r x := by
  rw [del_mul hL (mul_mem (inv_mem ha) hx) ha, del_mul hL (inv_mem ha) hx, mul_comm (del r a⁻¹), mul_assoc,
    ← del_mul hL (inv_mem ha) ha, inv_mul_cancel, del_one hL, mul_one]

theorem del_mul_del_conj_eq_one (hL : Linked C k w ι f r) {g : GQ} (hg : g ∈ DworkFamily.St.Gal k) :
    del r g * del r (Qb.conj * g * Qb.conj) = 1 := by
  have := ConjugateSelfDualDeterminant.det_conjugate_self_dual ConjugateSelfDualDeterminant.belAtt hL.pol (bel' hL) g hg
  simpa [del, det_castRep] using this

theorem del_norm (hL : Linked C k w ι f r) {g : GQ} (hg : g ∈ DworkFamily.St.Gal k) : ‖del r g‖ = 1 := by
  have : ‖del r g - 1‖ < 1 := hL.det g hg
  calc ‖del r g‖ = ‖(del r g - 1) + 1‖ := by rw [sub_add_cancel]
    _ = 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact this.ne), norm_one,
        max_eq_right this.le]

theorem open_k : IsOpen (DworkFamily.St.Gal k : Set GQ) := k.fixingSubgroup_isOpen

theorem toAbsoluteGalois_decomposition_eq_loc (g : 𝔾 p) (s : PadicHodge.Γ p) : toAbsoluteGalois p (C.B.dec g s) = C.B.toZ.loc (toAbsoluteGalois p g) s := by
  rw [L.Base.dec_apply, L.Base.dec₀_eq, map_mul, map_mul, map_inv, Z.Base.toAbsoluteGalois_decomposition_eq_local, ← Z.Base.loc_mul_left, one_mul]

theorem mem_localGaloisGroup {g : 𝔾 p} {γ : PadicHodge.Γ p} : γ ∈ localGaloisGroupAt C k g ↔ C.B.toZ.loc (toAbsoluteGalois p g) γ ∈ DworkFamily.St.Gal k := by
  rw [localGaloisGroupAt, L.Base.fixingSubgroup_fld]
  change toAbsoluteGalois p (C.B.dec g γ) ∈ DworkFamily.St.Gal k ↔ _
  rw [toAbsoluteGalois_decomposition_eq_loc]


theorem sum_h : ∑ i, C.h i = 0 := by
  have e : ∑ i, C.h i = ∑ i, -C.h i := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Const.h, Fin.val_rev]
    have : (C.N : ℤ) = 2 * C.b + 1 := by simp [Const.N]
    rw [Nat.cast_sub (by omega : (i : ℕ) + 1 ≤ C.N), this]
    push_cast; ring
  rw [Finset.sum_neg_distrib] at e
  omega

theorem sum_stepWeights (b κ : ℕ) : (ArtinGalois.Data.stepWeights b κ).sum = 0 := by
  change ∑ x ∈ Finset.Icc (-(b : ℤ)) b, x * (κ : ℤ) = 0
  rw [← Finset.sum_mul]
  have : ∑ x ∈ Finset.Icc (-(b : ℤ)) b, x = ∑ x ∈ Finset.Icc (-(b : ℤ)) b, -x :=
    Finset.sum_bij' (fun x _ => -x) (fun x _ => -x) (by intro x hx; simp at hx ⊢; omega) (by intro x hx; simp at hx ⊢; omega)
      (by simp) (by simp) (by simp)
  rw [Finset.sum_neg_distrib] at this
  simp [show ∑ x ∈ Finset.Icc (-(b : ℤ)) b, x = 0 by omega]

theorem good_seven (hL : Linked C k w ι f r) {g : 𝔾 p} (hg : g ∈ C.B.LimitFieldOfE) (hs : C.sgn g ≠ 1) (s : PadicHodge.Γ p) :
    ArtinSoluble.P.HasWt (fun γ => ArtinSoluble.P.padicLogarithm (del r (C.B.toZ.loc (toAbsoluteGalois p g) γ))) s ((0 : ℤ) : PadicHodge.Qp p) := by
  obtain ⟨hc, ht, -⟩ := hL.ord g hg hs
  have := DetWt.hasWt_det (ρ := at' C r g) hc.1 (s := s) (fun t => ⟨_, by simp [ArtinGalois.Data.stepWeights, Const.N] <;> omega, ht t⟩) (ht s)
  rw [sum_stepWeights, neg_zero] at this
  refine this.congr (.of_forall fun γ => ?_)
  change ArtinSoluble.P.padicLogarithm ((r (toAbsoluteGalois p (C.B.dec g γ))).val.det) = _
  rw [toAbsoluteGalois_decomposition_eq_loc]; rfl

theorem good_one (hL : Linked C k w ι f r) : ∃ g ∈ C.B.LimitFieldOfE, C.sgn g = 1 ∧ ∀ s, ArtinSoluble.P.HasWt (fun γ => ArtinSoluble.P.padicLogarithm (del r (C.B.toZ.loc (toAbsoluteGalois p g) γ))) s
    (((w : ℤ) * (if s (C.B.j C.B.root) = C.B.j C.B.root then 1 else 0) : ℤ) : PadicHodge.Qp p) := by
  obtain ⟨g, hg, hm, ⟨𝒦, -, hc, ht⟩, -⟩ := hL.v1
  refine ⟨g, hg, hm.1, fun s => ?_⟩
  have := DetWt.hasWt_det hc.1 (s := s) (fun t => ⟨_, by simp, ht t⟩) (ht s)
  have key := this.congr (l' := fun γ => ArtinSoluble.P.padicLogarithm (del r (C.B.toZ.loc (toAbsoluteGalois p g) γ))) (.of_forall fun γ => by
    change ArtinSoluble.P.padicLogarithm ((r (toAbsoluteGalois p (C.B.dec g γ))).val.det) = _
    rw [toAbsoluteGalois_decomposition_eq_loc]; rfl)
  convert key using 2
  change _ = -(∑ i, hodge C w s i)
  simp only [hodge, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_h, neg_zero, zero_sub, neg_neg]
  split <;> simp_all [Finset.sum_ite_eq']

theorem exists_element_hasWt_plog_det (hk : IsGround C k) (hL : Linked C k w ι f r) {g : 𝔾 p} (hg : g ∈ C.B.LimitFieldOfE) :
    ∃ m : ℤ, ∀ s : PadicHodge.Γ p, s (C.B.j C.B.root) = C.B.j C.B.root →
      ArtinSoluble.P.HasWt (fun γ => ArtinSoluble.P.padicLogarithm (del r (C.B.toZ.loc (toAbsoluteGalois p g) γ))) s (((w : ℤ) * m : ℤ) : PadicHodge.Qp p) := by
  by_cases h1 : C.sgn g = 1
  swap
  · refine ⟨0, fun s _ => ?_⟩
    rw [mul_zero]
    exact good_seven hL hg h1 s
  obtain ⟨g₁, hg₁, h₁, G⟩ := good_one hL
  obtain ⟨s₂, a₂⟩ := hk.places g₁ hg₁ h₁
  obtain ⟨s₁, a₁⟩ := hk.places g hg h1
  let t := s₁⁻¹ * s₂
  refine ⟨if t (C.B.j C.B.root) = C.B.j C.B.root then 1 else 0, fun s hs => ?_⟩
  have hm := G (s * t)
  have fx : ((s * t) (C.B.j C.B.root) = C.B.j C.B.root) ↔ t (C.B.j C.B.root) = C.B.j C.B.root := by
    rw [AlgEquiv.mul_apply]
    exact ⟨fun e => s.injective (e.trans hs.symm), fun e => by rw [e, hs]⟩
  simp only [fx] at hm
  have := hm.conj t
  rw [mul_inv_cancel_right] at this
  refine this.congr ?_
  let a : 𝔾 p := (C.B.dec₀ s₂ * g₁)⁻¹ * (C.B.dec₀ s₁ * g)
  have ha : toAbsoluteGalois p a ∈ DworkFamily.St.Gal k := mul_mem (inv_mem a₂) a₁
  have e : ∀ γ, C.B.toZ.loc (toAbsoluteGalois p g) γ = (toAbsoluteGalois p a)⁻¹ * C.B.toZ.loc (toAbsoluteGalois p g₁) (t⁻¹ * γ * t) * toAbsoluteGalois p a := fun γ => by
    rw [← toAbsoluteGalois_decomposition_eq_loc, ← toAbsoluteGalois_decomposition_eq_loc, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg _ ?_
    simp only [L.Base.dec_apply, a, t, map_mul, map_inv]
    group
  filter_upwards [ClassFieldsTheory.LA.ev_open (Z.PadicHeckeCharacter.open_loc C.B.toZ (open_k (k := k)) (toAbsoluteGalois p g))] with γ m
  have m' : C.B.toZ.loc (toAbsoluteGalois p g) γ ∈ DworkFamily.St.Gal k := m
  have mx : C.B.toZ.loc (toAbsoluteGalois p g₁) (t⁻¹ * γ * t) ∈ DworkFamily.St.Gal k := by
    have := mul_mem (mul_mem ha m') (inv_mem ha)
    rw [e] at this
    simpa [mul_assoc] using this
  rw [e, del_conj hL ha mx]

theorem good (hk : IsGround C k) (hL : Linked C k w ι f r) (h : GQ) : ∃ m : ℤ, ∀ s : PadicHodge.Γ p,
    s (C.B.j C.B.root) = C.B.j C.B.root →
      ArtinSoluble.P.HasWt (fun γ => ArtinSoluble.P.padicLogarithm (del r (C.B.toZ.loc h γ))) s (((w : ℤ) * m : ℤ) : PadicHodge.Qp p) := by
  by_cases hE : h ∈ C.B.E
  · simpa using exists_element_hasWt_plog_det hk hL (g := ofAbsGaloisRat p h) (show toAbsoluteGalois p (ofAbsGaloisRat p h) ∈ C.B.E by simpa using hE)
  have h' : h * Qb.conj ∈ C.B.E :=
    (Subgroup.mul_mem_iff_of_index_two C.B.index).2 (iff_of_false hE C.B.imaginary)
  obtain ⟨m, hm⟩ := exists_element_hasWt_plog_det hk hL (g := ofAbsGaloisRat p (h * Qb.conj)) (show toAbsoluteGalois p (ofAbsGaloisRat p (h * Qb.conj)) ∈ C.B.E by simpa using h')
  rw [toAbsGaloisRat_ofAbsGaloisRat] at hm
  refine ⟨-m, fun s hs => ?_⟩
  have n := (hm s hs).neg
  rw [← Int.cast_neg, ← mul_neg] at n
  refine n.congr ?_
  filter_upwards [ClassFieldsTheory.LA.ev_open (Z.PadicHeckeCharacter.open_loc C.B.toZ (open_k (k := k)) (h * Qb.conj))] with γ hm'
  have m' : C.B.toZ.loc (h * Qb.conj) γ ∈ DworkFamily.St.Gal k := hm'
  have e : C.B.toZ.loc h γ = Qb.conj * C.B.toZ.loc (h * Qb.conj) γ * Qb.conj := by
    rw [C.B.toZ.loc_mul_left, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, ConjugateSelfDualDeterminant.conj_sq, mul_one]
  have d := del_mul_del_conj_eq_one hL m'
  rw [← e] at d
  rw [show del r (C.B.toZ.loc h γ) = (del r (C.B.toZ.loc (h * Qb.conj) γ))⁻¹ from eq_inv_of_mul_eq_one_right d]
  rw [← zpow_neg_one, ArtinSoluble.P.padicLogarithm_zpow (del_norm hL m')]
  simp

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.DeterminantWeightDivisibility
