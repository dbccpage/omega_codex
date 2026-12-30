import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ModerateGrowth.IteratedDifferences
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ModerateGrowth.Decay
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.CapelliIntegral
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.X.Fr.Bd
open Filter Topology Set
open ArtinGalois.KA (entrywiseNorm)
open ArtinGaloisProofs.ThetaRegularity (mnorm_nonneg entry_le)
open scoped ContDiff Matrix.Norms.Elementwise
variable {N : ℕ} (s a b : Matrix (Fin N) (Fin N) ℂ)

def tw := a⁻¹ * s * a.map star

theorem star_mul' : (a * b).map star = a.map star * b.map star := Matrix.map_mul (f := starRingEnd ℂ)

theorem tw_tw : tw (tw s a) b = tw s (a * b) := by simp only [tw, Matrix.mul_inv_rev, star_mul', mul_assoc]

variable {s a}

theorem tw_mem (h : s * s.map star = 1) (u : IsUnit a.det) : tw s a * (tw s a).map star = 1 := by
  rw [tw, mul_assoc (a⁻¹ * s), ← star_mul', mul_assoc a⁻¹ s (a.map _), a.mul_nonsing_inv_cancel_left _ u, star_mul', mul_assoc, ← mul_assoc s, h, one_mul,
    show (a.map star).map star = a from Matrix.ext fun _ _ => star_star _, a.nonsing_inv_mul u]

theorem le_tw {R} (u : IsUnit a.det) (h : entrywiseNorm a ≤ R) (h' : entrywiseNorm a⁻¹ ≤ R) : entrywiseNorm s ≤ R ^ 2 * entrywiseNorm (tw s a) := by
  have : entrywiseNorm (tw (tw s a) a⁻¹) ≤ R * entrywiseNorm (tw s a) * R :=
    mnorm_mul_le (mnorm_mul_le (by rwa [a.nonsing_inv_nonsing_inv u]) le_rfl) (by simpa [entrywiseNorm] using h')
  rw [tw_tw, a.mul_nonsing_inv u, show tw s 1 = s by simp [tw]] at this
  linarith

theorem eventually_unit (u : IsUnit a.det) : ∀ᶠ b in 𝓝 a, IsUnit b.det := (Units.isOpen.preimage continuous_id.matrix_det).mem_nhds u

theorem unifAt {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {κ : ℕ} (sm : ∀ a, IsUnit a.det → ContDiffAt ℝ ∞ (fun a => Φ (tw 1 a)) a)
    (bd : ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map star = 1 →
      ‖iteratedFDeriv ℝ j (fun Y => Φ (tw s (1 + Y))) 0‖ ≤ C * entrywiseNorm s ^ (-(κ : ℝ))) :
    UnifAt (fun (s : {s : Matrix (Fin N) (Fin N) ℂ // s * s.map star = 1}) a => entrywiseNorm s.1 ^ κ • Φ (tw s.1 a)) 1 := by
  replace sm {s a : Matrix (Fin N) (Fin N) ℂ} (h : s * s.map star = 1) (u : IsUnit a.det) : ContDiffAt ℝ ∞ (fun a => Φ (tw s a)) a := by
    obtain ⟨b, e⟩ := InfP.hilbert90 h
    have ub := Matrix.isUnits_det_units b
    rw [show s = tw 1 b.1 by rw [tw, mul_one, ← e, Matrix.nonsing_inv_mul_cancel_left _ _ ub]]
    simp only [tw_tw]
    exact (sm (b.1 * a) (by rw [Matrix.det_mul]; exact ub.mul u)).comp a (LinearMap.mulLeft ℝ b.1).toContinuousLinearMap.contDiff.contDiffAt
  obtain ⟨R, ev⟩ : ∃ R, ∀ᶠ a : Matrix (Fin N) (Fin N) ℂ in 𝓝 1, IsUnit a.det ∧ max (entrywiseNorm a) (entrywiseNorm a⁻¹) ≤ R := by
    have c : Continuous (entrywiseNorm (N := N)) := by unfold entrywiseNorm; fun_prop
    exact ⟨_, (eventually_unit (by simp)).and (((c.tendsto 1).max ((c.tendsto _).comp (continuousAt_matrix_inv 1 (by simp)))).eventually_le_const (lt_add_one _))⟩
  refine .of ev (fun s a h => (sm s.2 h.1).const_smul _) fun j => ?_
  obtain ⟨C, hC⟩ := bd j
  refine ⟨(R ^ 2) ^ κ * |C| * (R * N * N) ^ j, ?_⟩
  rintro ⟨s, hs⟩ a ⟨u, le⟩
  rw [max_le_iff] at le
  have R0 := (mnorm_nonneg a).trans le.1
  have s0 := mnorm_nonneg s
  have t0 := mnorm_nonneg (tw s a)
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ, ∀ b, L b = a⁻¹ * b :=
    ⟨(LinearEquiv.ofInjectiveEndo (LinearMap.mulLeft ℝ a⁻¹) (Function.LeftInverse.injective (g := (a * ·)) fun b =>
      a.mul_nonsing_inv_cancel_left b u)).toContinuousLinearEquiv, fun _ => rfl⟩
  have nL := L.toContinuousLinearMap.opNorm_le_bound (M := R * N * N) (by positivity) fun b => (congrArg norm (hL b)).trans_le <|
    (Matrix.norm_le_iff (by positivity)).2 fun i j => (entry_le _ i j).trans ((mnorm_mul_le le.2 (Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => b.norm_entry_le_entrywise_sup_norm)).trans (by simp [mul_assoc]))
  have e := L.iteratedFDerivWithin_comp_right (fun b => Φ (tw (tw s a) b)) uniqueDiffOn_univ (x := a) trivial j
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, hL, a.nonsing_inv_mul u] at e
  conv_lhs at e => simp only [Function.comp_def, hL, tw_tw, a.mul_nonsing_inv_cancel_left _ u]
  specialize hC _ (tw_mem hs u)
  rw [iteratedFDeriv_comp_add_left (f := fun b => Φ (tw (tw s a) b)), add_zero, Real.rpow_neg t0, Real.rpow_natCast] at hC
  rw [iteratedFDeriv_const_smul_apply' ((sm hs u).of_le (mod_cast le_top)), norm_smul_of_nonneg (by positivity), e]
  refine (mul_le (pow_le_pow_left₀ s0 (le_tw u le.1 le.2) κ) ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le hC ((Fin.prod_const ..).trans_le (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) nL j))
      (q := Finset.prod_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _)))).trans ?_
  calc _ = (R ^ 2) ^ κ * C * (R * N * N) ^ j * (entrywiseNorm (tw s a) ^ κ / entrywiseNorm (tw s a) ^ κ) := by ring
    _ ≤ (R ^ 2) ^ κ * |C| * (R * N * N) ^ j * 1 := by gcongr; exacts [le_abs_self C, div_self_le_one _]
    _ = _ := mul_one _

end ArtinSoluble.X.Fr.Bd
