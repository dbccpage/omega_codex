import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.ExponentialIndependence

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem norm_zc_eq (a : ℤ_[p]) : ‖GaussFieldAbelConverse.zc p a‖ = ‖a‖ := by
  rw [show GaussFieldAbelConverse.zc p a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) from rfl, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_algebraMap,
    PadicInt.padic_norm_e_of_padicInt]

open Classical in
def padicResidueNet (h N : ℕ) : Finset (Fin h → ℤ_[p]) :=
  Finset.univ.image (fun c : Fin h → Fin (p ^ N) => fun i => (((c i : ℕ) : ℤ) : ℤ_[p]))

theorem zero_mem_padicResidueNet (h N : ℕ) : (0 : Fin h → ℤ_[p]) ∈ padicResidueNet (p := p) h N := by
  classical
  unfold padicResidueNet
  refine Finset.mem_image.mpr ⟨fun _ => (⟨0, pow_pos hp.out.pos N⟩ : Fin (p ^ N)), Finset.mem_univ _, ?_⟩
  funext i; simp

open Classical in
theorem exists_mem_padicResidueNet_near {h : ℕ} (a : Fin h → ℤ_[p]) (N : ℕ) :
    ∃ a' ∈ padicResidueNet (p := p) h N, ∀ i, ‖a i - a' i‖ ≤ ((p : ℝ)⁻¹) ^ N := by
  refine ⟨fun i => (((PadicInt.appr (a i) N : ℕ) : ℤ) : ℤ_[p]),
    by unfold padicResidueNet; exact Finset.mem_image.mpr ⟨fun i => (⟨PadicInt.appr (a i) N, PadicInt.appr_lt _ _⟩ : Fin (p ^ N)),
      Finset.mem_univ _, rfl⟩,
    fun i => ?_⟩
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ N).mpr (PadicInt.appr_spec N (a i))
  rw [zpow_neg, zpow_natCast, ← inv_pow] at this
  simpa using this

variable [CharZero CC] {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}

theorem fn_beta_le (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    (a : Fin h → ℤ_[p]) {e : ℝ} (ha : ∀ i, ‖a i‖ ≤ e) : ‖β a‖ ≤ e * ∑ i, ‖β (Pi.single i 1)‖ := by
  rw [hβ a, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, hio, norm_zc_eq]
  exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)

theorem fn_near (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {c : ℝ} (hc : 0 < c) : ∃ N, ∀ a, ∃ a' ∈ padicResidueNet (p := p) h N, ‖β (a - a')‖ < c := by
  set M := ∑ i, ‖β (Pi.single i 1)‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < c / (M + 1) by positivity) hp1
  refine ⟨N, fun a => ?_⟩
  obtain ⟨a', ha', hle⟩ := exists_mem_padicResidueNet_near a N
  refine ⟨a', ha', ?_⟩
  have := fn_beta_le hio hβ (a - a') (e := ((p : ℝ)⁻¹) ^ N) (fun i => by simpa using hle i)
  refine this.trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at hN
  nlinarith [pow_pos (inv_pos.mpr (show (0 : ℝ) < p by exact_mod_cast hp.out.pos)) N]
end
end AbsoluteGrothendieck.W71.Fn
