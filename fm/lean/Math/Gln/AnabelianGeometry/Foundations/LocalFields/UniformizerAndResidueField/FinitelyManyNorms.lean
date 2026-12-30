import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.FiniteOrbit
noncomputable section
open Classical
namespace PadicSections.G.LocalFieldCompactness
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [hl : Fact l.Prime]

theorem cpt (k : FinitePadicSubfield l) (r : ℝ) : IsCompact {y : ℂ_[l] | y ∈ k.1 ∧ ‖y‖ ≤ r} := by
  let V : Submodule ℚ_[l] ℂ_[l] := k.1.toSubalgebra.toSubmodule
  haveI : FiniteDimensional ℚ_[l] V := k.2
  haveI : ProperSpace V := FiniteDimensional.proper ℚ_[l] V
  have hc : IsCompact (Metric.closedBall (0 : V) r) := isCompact_closedBall 0 r
  have hi := hc.image continuous_subtype_val
  convert hi using 1
  ext y
  constructor
  · rintro ⟨hy, hn⟩
    exact ⟨⟨y, hy⟩, by rw [mem_closedBall_zero_iff]; exact hn, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    exact ⟨v.2, hv⟩

theorem cpt2 (k : FinitePadicSubfield l) (r : ℝ) : IsCompact {y : ℂ_[l] | y ∈ k.1 ∧ r ≤ ‖y‖ ∧ ‖y‖ ≤ 1} := by
  refine (cpt k 1).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed (k.1 : Set ℂ_[l]) := PadicSections.G.FixedCoefficientsMem.closed_k k
    have h2 : IsClosed {y : ℂ_[l] | r ≤ ‖y‖} := isClosed_le continuous_const continuous_norm
    have h3 : IsClosed {y : ℂ_[l] | ‖y‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    exact (h1.inter (h2.inter h3))
  · rintro y ⟨hy, -, h⟩; exact ⟨hy, h⟩

theorem fin_vals (k : FinitePadicSubfield l) (r : ℝ) (hr : 0 < r) :
    (norm '' {y : ℂ_[l] | y ∈ k.1 ∧ r ≤ ‖y‖ ∧ ‖y‖ ≤ 1}).Finite := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (cpt2 k r) hr
  refine (htf.image norm).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t0, ht0, hd⟩ := Set.mem_iUnion₂.mp (hcov hy)
  have ht0' := hts ht0
  refine ⟨t0, ht0, ?_⟩
  have hlt : ‖y - t0‖ < ‖t0‖ := lt_of_lt_of_le (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hd) ht0'.2.1
  have e : y = (y - t0) + t0 := by ring
  have hne : ‖y - t0‖ ≠ ‖t0‖ := hlt.ne
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [← e, max_eq_right hlt.le] at this
  exact this.symm
end PadicSections.G.LocalFieldCompactness
