import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.RankThreeLemmas

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem padicIntToCp_add (a b : ℤ_[p]) : padicIntToPadicComplex p (a + b) = padicIntToPadicComplex p a + padicIntToPadicComplex p b :=
  map_add (rankOneBaseCp p).ι a b

theorem iota_neg (a : ℤ_[p]) : padicIntToPadicComplex p (-a) = -padicIntToPadicComplex p a := map_neg (rankOneBaseCp p).ι a

theorem inertia_cyclotomicChar_map_mul (σ τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (σ * τ) = inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ := by
  simp [inertiaCyclotomicCharVal, map_mul]

theorem norm_sub_one_lt_one_of_le_inv_sq {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) : ‖u - 1‖ < 1 :=
  lt_of_le_of_lt h
    (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (one_lt_prime_real₄ p)) two_ne_zero)

theorem norm_padicIntToCp_sub_one_le_inv_sq {u : ℤ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    ‖padicIntToPadicComplex p u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  rwa [← padicIntToCp_one, ← padicIntToCp_sub, norm_padicIntToCp]

theorem padicInt_norm_unit_eq_one (u : ℤ_[p]ˣ) : ‖(u : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit

open Classical in
def logCyclotomicInt (hLN : padicLogNormEq p) (σ : padicInertiaSubgroup p) : ℤ_[p] :=
  if h : ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 then (log_iota p hLN _ h).choose else 0

theorem logCyclotomicInt_spec (hLN : padicLogNormEq p) {σ : padicInertiaSubgroup p}
    (h : ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    padicIntToPadicComplex p (logCyclotomicInt p hLN σ) = padicLogPadicComplex p (padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ)) ∧
      ‖logCyclotomicInt p hLN σ‖ = ‖inertiaCyclotomicCharVal p σ - 1‖ := by
  rw [logCyclotomicInt, dif_pos h]
  exact (log_iota p hLN _ h).choose_spec

theorem padicLogComplex_cyclotomicChar_mul (hLM : padicLogMul p) {G : Subgroup (padicInertiaSubgroup p)}
    (hG : ∀ σ ∈ G, ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ G)
    (hτ : τ ∈ G) :
    padicLogPadicComplex p (padicIntToPadicComplex p (inertiaCyclotomicCharVal p (σ * τ))) =
      padicLogPadicComplex p (padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ)) + padicLogPadicComplex p (padicIntToPadicComplex p (inertiaCyclotomicCharVal p τ)) := by
  rw [inertia_cyclotomicChar_map_mul, padicIntToCp_mul]
  exact hLM _ _ (norm_sub_one_lt_one_of_le_inv_sq p (norm_padicIntToCp_sub_one_le_inv_sq p (hG σ hσ)))
    (norm_sub_one_lt_one_of_le_inv_sq p (norm_padicIntToCp_sub_one_le_inv_sq p (hG τ hτ)))

theorem logCyclotomicInt_add (hLN : padicLogNormEq p) (hLM : padicLogMul p)
    {G : Subgroup (padicInertiaSubgroup p)} (hG : ∀ σ ∈ G, ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ)⁻¹ ^ 2)
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ G) (hτ : τ ∈ G) :
    logCyclotomicInt p hLN (σ * τ) = logCyclotomicInt p hLN σ + logCyclotomicInt p hLN τ := by
  apply padicIntToCp_injective p
  rw [padicIntToCp_add, (logCyclotomicInt_spec p hLN (hG _ (G.mul_mem hσ hτ))).1,
    (logCyclotomicInt_spec p hLN (hG σ hσ)).1, (logCyclotomicInt_spec p hLN (hG τ hτ)).1]
  exact padicLogComplex_cyclotomicChar_mul p hLM hG hσ hτ

theorem logCyclotomicInt_dist (hLN : padicLogNormEq p) (hLM : padicLogMul p)
    {G : Subgroup (padicInertiaSubgroup p)} (hG : ∀ σ ∈ G, ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ)⁻¹ ^ 2)
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ G) (hτ : τ ∈ G) :
    ‖logCyclotomicInt p hLN σ - logCyclotomicInt p hLN τ‖ = ‖inertiaCyclotomicCharVal p σ - inertiaCyclotomicCharVal p τ‖ := by
  have hm : σ * τ⁻¹ ∈ G := G.mul_mem hσ (G.inv_mem hτ)
  have h1 : logCyclotomicInt p hLN σ = logCyclotomicInt p hLN (σ * τ⁻¹) + logCyclotomicInt p hLN τ := by
    conv_lhs => rw [← inv_mul_cancel_right σ τ]
    exact logCyclotomicInt_add p hLN hLM hG hm hτ
  have h2 : inertiaCyclotomicCharVal p σ - inertiaCyclotomicCharVal p τ = (inertiaCyclotomicCharVal p (σ * τ⁻¹) - 1) * inertiaCyclotomicCharVal p τ := by
    rw [sub_mul, one_mul, ← inertia_cyclotomicChar_map_mul, inv_mul_cancel_right]
  have h3 : ‖inertiaCyclotomicCharVal p τ‖ = 1 := padicInt_norm_unit_eq_one p _
  rw [h1, add_sub_cancel_right, (logCyclotomicInt_spec p hLN (hG _ hm)).2, h2, norm_mul, h3, mul_one]

theorem logCyclotomicInt_cont (hLN : padicLogNormEq p) (hLM : padicLogMul p)
    {G : Subgroup (padicInertiaSubgroup p)} (hG : ∀ σ ∈ G, ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    ContinuousOn (logCyclotomicInt p hLN) (G : Set (padicInertiaSubgroup p)) := by
  intro b hb
  have hχ : Tendsto (fun a => inertiaCyclotomicCharVal p a) (𝓝[(G : Set (padicInertiaSubgroup p))] b) (𝓝 (inertiaCyclotomicCharVal p b)) :=
    ((inertiaCyclotomicChar_cont (p := p)).tendsto b).mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_iff_norm_sub_tendsto_zero.mp hχ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (logCyclotomicInt_dist p hLN hLM hG ha hb).symm

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
