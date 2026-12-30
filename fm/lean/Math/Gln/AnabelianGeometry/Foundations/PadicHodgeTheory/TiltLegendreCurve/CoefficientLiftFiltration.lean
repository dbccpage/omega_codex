import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ApproximateHomomorphism
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem isApproximateHom_comp_isometry {S T : Type} [NormedCommRing S] [NormedCommRing T] {s : S → T} {ρ : ℝ} (hs : IsApproximateHom s ρ)
    (σ : S ≃+* S) (hσ : ∀ z, ‖σ z‖ = ‖z‖) : IsApproximateHom (fun c => s (σ c)) ρ := by
  refine ⟨by simpa using hs.1, fun x y hx hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs.2 (σ x) (σ y) (by rw [hσ]; exact hx) (by rw [hσ]; exact hy)
  refine ⟨by show ‖s (σ x)‖ ≤ _; rw [← hσ x]; exact h1, by show ‖s (σ (x + y)) - _ - _‖ ≤ _; rw [map_add]; exact h2,
    by show ‖s (σ (x * y)) - _‖ ≤ _; rw [map_mul]; exact h3⟩

section G
variable {l : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData 0 O}

theorem preserves_filtration_of_coefficient_lift (hN1 : N1) (C : PolarGapLaurentChart D ℂ_[l] K) (hΓ : D.Γ = {(0, 0)}) {s : ℂ_[l] → ℂ_[l]} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs : IsApproximateHom s ρ) (ψ : C.toCe.Z l →+ C.toCe.Z l) (h : C.LiftsCoefficientMap C s ρ ψ) :
    C.toCe.IsRadiusContinuous C.toCe ψ := by
  refine ⟨ρ, hρ0, ρ, hρ1, fun x n hx => ?_⟩
  obtain ⟨w, hw1, hwρ, hxw⟩ := exists_eq_class_pt_of_mem_filtration hN1 C hΓ hρ0.le hx
  have hB1 := lift_sub_class_pt_mem_filtration C C s hs ψ h x n hw1 hxw
  have hsw : ‖s w‖ ≤ ρ := ((hs.2 w 0 hw1.le (by simp)).1).trans (max_le hwρ le_rfl)
  have hcl : C.toCe.cl (C.pt 0 (s w)) ∈ C.toCe.G ρ :=
    AddSubgroup.subset_closure ⟨_, ⟨lt_of_le_of_lt (norm_pt_sub_one_le₂ C.toLr 0 (s w)) (lt_of_le_of_lt hsw hρ1),
      (norm_pt_sub_one_le₂ C.toLr 0 (s w)).trans hsw⟩, rfl⟩
  have := add_mem hB1 hcl
  rwa [sub_add_cancel] at this

end G

theorem norm_pow_pow_sub_self_le_max {S : Type} [NormedCommRing S] [IsUltrametricDist S] {q : ℕ} {ρ : ℝ} {c : S} (hc : ‖c‖ ≤ 1)
    (hc1 : ∀ n : ℕ, ‖c ^ n‖ ≤ 1) (h : ‖c ^ q - c‖ ≤ ρ) (j : ℕ) : ‖c ^ q ^ j - c‖ ≤ max ρ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : c ^ q ^ (j + 1) - c = ((c ^ q ^ j) ^ q - c ^ q) + (c ^ q - c) := by rw [pow_succ, pow_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h.trans (le_max_left _ _)))
    obtain ⟨r, hr⟩ : ∃ r, (c ^ q ^ j) ^ q - c ^ q = (c ^ q ^ j - c) * r ∧ ‖r‖ ≤ 1 := by
      refine ⟨∑ i ∈ Finset.range q, (c ^ q ^ j) ^ i * c ^ (q - 1 - i), ?_, ?_⟩
      · rw [mul_comm, Commute.geom_sum₂_mul (Commute.all _ _)]
      · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        intro i _
        refine (norm_mul_le _ _).trans ?_
        rw [← pow_mul]
        have := hc1 (q ^ j * i); have := hc1 (q - 1 - i)
        nlinarith [norm_nonneg (c ^ (q ^ j * i)), norm_nonneg (c ^ (q - 1 - i))]
    rw [hr.1]
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (c ^ q ^ j - c), norm_nonneg r, hr.2, ih, le_max_left ρ 0]

end PadicSections.G.LocalCurveModels
