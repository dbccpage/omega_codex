import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.LiftOnClasses
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem nsmul_at_succ {K : Type} [NormedCommRing K] {C : Ce K} {l : ℕ} (x : C.Z l) (n : ℕ) :
    l • C.at x (n + 1) = C.at x n := by
  have h := x.2
  simp only [CompatibleDivisionSequences, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero] at h
  have h2 := congrFun h n
  have h3 := congrArg Subtype.val h2
  simpa [Ce.at, LinearMap.funLeft_apply] using h3

theorem boundedLaurent_norm_natCast_le {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) {l : ℕ}
    {t : ℝ} (h : ‖(l : S)‖ ≤ t) : ‖(l : K)‖ ≤ t := by
  have e : (l : K) = L.c (l : S) := by rw [map_natCast]
  rw [e]
  refine (L.nr _ t ((norm_nonneg _).trans h)).2 fun j i => ?_
  rw [L.cs]; split_ifs
  · exact h
  · simpa using (norm_nonneg _).trans h

theorem system_at_add {K : Type} [NormedCommRing K] {C : Ce K} {l : ℕ} (x1 x2 : C.Z l) (n : ℕ) :
    C.at (x1 + x2) n = C.at x1 n + C.at x2 n := rfl

theorem LtL_W2_holds (hN1 : N1) (hN2 : N2) : W2 := by
  intro l r O S K S' K' _ _ _ _ _ D C C' s ρ hl hlS hlS' hρ0 hρ1 hNh hι
  have hy : IsCompatibleApproximateHom C C' s ρ := ⟨hρ0, hρ1, hNh, hι⟩
  have hlK' : ‖(l : K')‖ < 1 := by
    obtain ⟨t, ht1, ht2⟩ := exists_between hlS'
    exact lt_of_le_of_lt (boundedLaurent_norm_natCast_le C'.toLr ht1.le) ht2
  have key : ∀ x : C.toCe.Z l, ∃! y : C'.toCe.Z l,
      ∀ n, IsClassLift C C' s ρ (C.toCe.at x n) (C'.toCe.at y n) := by
    intro x
    choose g hg hg1 using fun n => exists_isClassLift hN1 hy (x.1 n).2
    have hsys : ∀ n, g n ∈ C'.toCe.G 1 ∧ l • g (n + 1) - g n ∈ C'.toCe.G ρ := by
      intro n
      refine ⟨hg1 n, ?_⟩
      have h1 := isClassLift_nsmul hN1 hy (x.1 (n + 1)).2 (hg (n + 1)) l
      have hx : l • C.toCe.at x (n + 1) = C.toCe.at x n := nsmul_at_succ x n
      change IsClassLift C C' s ρ (l • C.toCe.at x (n + 1)) _ at h1
      rw [hx] at h1
      exact sub_mem_of_isClassLift hN1 hy (x.1 n).2 h1 (hg n)
    obtain ⟨y, hy1, hy2⟩ := hN2 l K' C'.toCe ρ g hl hlK' hρ0.le hρ1 hsys
    refine ⟨y, fun n => isClassLift_of_sub_mem (hg n) (by rw [← neg_sub]; exact neg_mem (hy1 n)), fun y' hy' => ?_⟩
    exact hy2 y' fun n => sub_mem_of_isClassLift hN1 hy (x.1 n).2 (hy' n) (hg n)
  choose ψf hψ hψu using key
  have hadd : ∀ x1 x2, ψf (x1 + x2) = ψf x1 + ψf x2 := by
    intro x1 x2
    refine (hψu (x1 + x2) (ψf x1 + ψf x2) fun n => ?_).symm
    rw [system_at_add, system_at_add]
    exact liftRelation_add hN1 hy (x1.1 n).2 (x2.1 n).2 (hψ x1 n) (hψ x2 n)
  refine ⟨AddMonoidHom.mk' ψf hadd, (lift_iff_forall_isClassLift _).2 fun x n => hψ x n, fun ψ' hψ' => ?_⟩
  exact AddMonoidHom.ext fun x => hψu x (ψ' x) ((lift_iff_forall_isClassLift ψ').1 hψ' x)
end PadicSections.G.LocalCurveModels
