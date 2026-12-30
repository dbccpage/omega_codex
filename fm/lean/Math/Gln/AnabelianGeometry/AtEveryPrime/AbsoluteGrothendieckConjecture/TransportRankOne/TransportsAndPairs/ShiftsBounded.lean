import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ShiftsBounded
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationShift

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conjugationShift_norm_bounded_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (c : Fin M.h → ℂ_[p]) (hc : M.FormHasWeight 1 c) :
    ∃ C : ℝ, ∀ (v : X.F) (b : ℂ_[p]), isConjugationShiftAtEveryPrime M v c b → ‖b‖ ≤ C := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_form_right c).continuousOn
  have : Finite (X.F ⧸ M.V) := Subgroup.quotient_finite_of_isOpen M.V M.ex.1
  have hq : ∀ q : X.F ⧸ M.V, ∃ C : ℝ, ∀ (v : X.F) (b : ℂ_[p]), (v : X.F ⧸ M.V) = q → isConjugationShiftAtEveryPrime M v c b →
      ‖b‖ ≤ C := by
    intro q
    by_cases h : ∃ (v : X.F) (b : ℂ_[p]), (v : X.F ⧸ M.V) = q ∧ isConjugationShiftAtEveryPrime M v c b
    · obtain ⟨v0, b0, h0, hs0⟩ := h
      refine ⟨‖b0‖ + K, fun v b hv hs => ?_⟩
      have hw : v0⁻¹ * v ∈ M.V := QuotientGroup.eq.1 (h0.trans hv.symm)
      rw [conjugationShift_mul_eq_add_form_atEveryPrime M v0 (v0⁻¹ * v) hw c hc b0 b hs0 (by rwa [mul_inv_cancel_left])]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hK _ (Set.mem_univ _)))
    · exact ⟨0, fun v b hv hs => absurd ⟨v, b, hv, hs⟩ h⟩
  choose C hC using hq
  obtain ⟨C0, hC0⟩ := (Set.finite_range C).bddAbove
  exact ⟨C0, fun v b hs => (hC _ v b rfl hs).trans (hC0 ⟨_, rfl⟩)⟩

theorem eventually_norm_shift_le_of_notMem_range_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}
    (s : StepAtEveryPrime z z') (μ : ℝ) (hμ : 0 < μ) : ∀ᶠ n : ℕ in atTop, ∀ (z2 : PtAtEveryPrime M1') (t' : TrAtEveryPrime (s.pt n) z2) (v : X.F),
      t'.y.Conj v → ∀ l, l ∉ Set.range s.ι → ‖z'.G.θ l * z'.G.io (t'.a l)‖ ≤ μ := by
  choose C hC using fun l => conjugationShift_norm_bounded_atEveryPrime M' (z'.c l) (z'.c_wt l)
  have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hr : ‖(p : ℂ_[p])‖ < 1 := by
    rw [padicComplex_norm_prime₄]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hev : ∀ l, ∀ᶠ n : ℕ in atTop, ‖z'.G.θ l‖ * (‖(p : ℂ_[p])‖ ^ n * C l) ≤ μ := by
    intro l
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr).mul_const (C l)).const_mul
      ‖z'.G.θ l‖
    rw [zero_mul, mul_zero] at h1
    exact h1.eventually (ge_mem_nhds hμ)
  filter_upwards [eventually_all.2 hev] with n hn z2 t' v hv l hl
  have hs := isConjugationShift_of_transport_atEveryPrime hEx t' v hv l
  have hcl : (s.pt n).c l = (p : ℂ_[p]) ^ n • z'.c l := by
    simp only [StepAtEveryPrime.pt, PtAtEveryPrime.scale]
    rw [if_neg hl]
  have ha : t'.a l = (p : ℂ_[p]) ^ n * (t'.a l / (p : ℂ_[p]) ^ n) := by field_simp
  rw [hcl, ha] at hs
  have hb := hC l v _ (isConjugationShift_of_pow_smul_atEveryPrime M' v _ n _ hs)
  rw [norm_mul, z'.G.io_norm, ha, norm_mul, norm_pow]
  exact le_trans (by gcongr) (hn l)

end

end AbsoluteGrothendieck.TransportRankOne.Pair
