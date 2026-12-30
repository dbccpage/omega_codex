import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.RootCounts

noncomputable section

namespace PadicSections
namespace G

open Classical

theorem bivariateTransport_eval_map_eq_zero {p l : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K}
    (e1 : D.Om → HE.RatFuncZModClosure p) (m b : ℕ) (P : Polynomial (Polynomial D.Om))
    (hP : ∀ n i, (P.coeff n).coeff i ∈ HE.LevelConstants p l D m b) (y : HE.RatFuncZModGaloisGroup p)
    (hy : y ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b) (α : HE.RatFuncZModClosure p) (hα : (bivariateTransport e1 P).eval α = 0) :
    (bivariateTransport e1 P).eval (y α) = 0 := by
  have hmap : (bivariateTransport e1 P).map (y : HE.RatFuncZModClosure p →+* HE.RatFuncZModClosure p) = bivariateTransport e1 P := by
    ext n
    rw [Polynomial.coeff_map, coeff_bivariateTransport]
    exact level_group_fixes_polynomial_eval e1 m b y hy _ (hP n)
  have h := Polynomial.eval₂_at_apply (p := bivariateTransport e1 P) (y : HE.RatFuncZModClosure p →+* HE.RatFuncZModClosure p) α
  rw [← Polynomial.eval_map, hmap] at h
  have h2 : (y : HE.RatFuncZModClosure p →+* HE.RatFuncZModClosure p) α = y α := rfl
  rw [h2] at h
  rw [h, hα, map_zero]

theorem partnerOfProLHasLPowerOrder_of (hP : PartnerPositivePowStable) (hD : DetectingPolynomialExists) : PartnerOfProLHasLPowerOrder := by
  intro hR1 p l _ hl hpl ka K _ _ _ _ _ hK D hRD io ch hKo m t ht htc e1 he1 m' b hm g hg hgl x hxs
    hx M _ hMo
  obtain ⟨P₀, hmon, hco, hsep, hdet⟩ :=
    hD p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1 m' b hm M inferInstance hMo
  obtain ⟨N, hN, hcnt⟩ := hR1 p l hl hpl ka K hK D hRD io ch hKo m t ht htc e1 he1
    (HE.GLa l D m' b) (HE.LevelConstants p l D m' b) (Or.inl ⟨m', b, hm, rfl, rfl⟩) P₀ hmon hco hsep
  obtain ⟨a, ha⟩ := hgl N hN.2.1
  set f := bivariateTransport e1 P₀ with hfdef
  have hf0 : f ≠ 0 := hsep.ne_zero
  set R : Set (HE.RatFuncZModClosure p) := {α | f.eval α = 0} with hRdef
  have hRfin : R.Finite := Polynomial.finite_setOfPred_isRoot hf0
  set y := x ^ (l ^ a) with hydef
  have hyU : y ∈ HE.LevelConstantsFixingSubgroup p l D e1 m' b := pow_mem hx _
  have hpair : ∀ j, 1 ≤ j → ((g ^ (l ^ a)) ^ j, y ^ j) ∈ HE.PartnerPairLimitSetOfLevel p l D e1 t m' b := by
    intro j hj
    have h := hP p l K D e1 t m' b g x (l ^ a * j) (Nat.mul_pos (pow_pos hl.pos _) hj) hxs
    simpa [pow_mul] using h
  have hcount : ∀ j, 1 ≤ j → {α | f.eval α = 0 ∧ (y ^ j) α = α}.ncard =
      {α | f.eval α = 0 ∧ y α = α}.ncard := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [← ih]
      refine (hcnt ((g ^ (l ^ a)) ^ j) ((g ^ (l ^ a)) ^ (j + 1)) (y ^ j) (y ^ (j + 1)) ?_ ?_
        (hpair j hj) (hpair (j + 1) (by omega))).symm
      · exact pow_mem (pow_mem hg _) _
      · rw [pow_succ, inv_mul_cancel_left]; exact ha
  have : Finite R := hRfin.to_subtype
  have hroot : ∀ j, ∀ α ∈ R, (y ^ j) α ∈ R := fun j α hα =>
    bivariateTransport_eval_map_eq_zero e1 m' b P₀ hco (y ^ j) (pow_mem hyU j) α hα
  let F : ℕ → (R → R) := fun j r => ⟨(y ^ j) r.1, hroot j r.1 r.2⟩
  obtain ⟨i, j, hij, hF⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hstep : ∀ i j, i < j → F i = F j → ∃ J, 1 ≤ J ∧ ∀ α ∈ R, (y ^ J) α = α := by
    intro i j h hF
    refine ⟨j - i, by omega, fun α hα => ?_⟩
    have e := congrArg (fun φ => (φ ⟨α, hα⟩ : R).1) hF
    simp only [F] at e
    have h3 : (y ^ j) α = (y ^ i) ((y ^ (j - i)) α) := by
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [h3] at e
    exact ((y ^ i).injective e).symm
  obtain ⟨J, hJ, hJfix⟩ : ∃ J, 1 ≤ J ∧ ∀ α ∈ R, (y ^ J) α = α := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hstep i j h hF
    · exact hstep j i h hF.symm
  have hall : {α | f.eval α = 0 ∧ (y ^ J) α = α} = R := by
    ext α
    exact ⟨fun h => h.1, fun h => ⟨h, hJfix α h⟩⟩
  have hsub : {α | f.eval α = 0 ∧ y α = α} ⊆ R := fun α h => h.1
  have heq : {α | f.eval α = 0 ∧ y α = α} = R :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [← hcount J hJ, hall]) hRfin
  have hyM := (hdet y hyU).mpr (fun α hα => by
    have h4 : α ∈ {α | f.eval α = 0 ∧ y α = α} := heq ▸ hα
    exact h4.2)
  refine ⟨a, ?_⟩
  have h5 : (⟨x, hx⟩ : HE.LevelConstantsFixingSubgroup p l D e1 m' b) ^ (l ^ a) = ⟨y, hyU⟩ := Subtype.ext (by simp [hydef])
  rw [h5]; exact hyM

end G
end PadicSections

end
