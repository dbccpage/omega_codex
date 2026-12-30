import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Parallelogram

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Family Matrix

namespace IsFlat
variable {d : ℕ} {μ : (Fin d → ℚ) → ℝ} (h : IsFlat μ)
include h

theorem le_of_add_half {x y : Fin d → ℚ} (H : ∀ k : ℕ, ∃ D, ∀ n : Fin d → ℤ,
    μ (k • y + (2⁻¹ : ℚ) • (Int.cast ∘ n)) = μ (k • x + (2⁻¹ : ℚ) • (Int.cast ∘ n)) + D) :
    μ x ≤ μ y := by
  suffices ∀ k : ℕ, 0 ≤ μ (k • y) - μ (k • x) by simpa using this 1
  have fin := finite_range_nsmul_of_periodic h.periodic
  refine nonneg_of_two_mul_le (((fin y).image2 (· - ·) (fin x)).subset
    (Set.range_subset_iff.2 fun k => Set.mem_image2_of_mem ⟨k, rfl⟩ ⟨k, rfl⟩)) fun k => ?_
  obtain ⟨D, hD⟩ := H k
  obtain ⟨n, hx⟩ := h.exists_half ((2 * k) • x)
  have hy := h.le_half ((2 * k) • y) n
  have half (z : Fin d → ℚ) : (2⁻¹ : ℚ) • (2 * k) • z = k • z := by module
  rw [smul_add, half] at hx hy
  have : μ (k • y) = μ (k • x) + D := by simpa using hD 0
  linarith [hD n]

theorem eq_zero_of_half (H : ∀ n : Fin d → ℤ, μ ((2⁻¹ : ℚ) • (Int.cast ∘ n)) = 0) : μ = 0 :=
  funext fun x => le_antisymm ((h.le_of_add_half fun k => ⟨-μ (k • x), fun n => by
    simp [h.add_of_eq_zero _ (H n), H]⟩).trans h.map_zero.le) (h.nonneg x)

end IsFlat

variable {p g : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem exists_quarter_eq_emod (n : Fin (g + g) → ℤ) : ∃ β : Quarter g, ∀ i, (β i : ℕ) = n i % 4 :=
  ⟨fun i => ⟨(n i % 4).toNat, by omega⟩, fun i => by dsimp only; omega⟩

theorem norm_coord_eq_thetaNorm (x : Fin (g + g) → ℚ) {β : Quarter g} {n : Fin (g + g) → ℤ}
    (h : ∀ i, (β i : ℕ) = n i % 4) :
    ‖ι (coord Ω (fun i => x i) β)‖ = thetaNorm ι Ω fun i => x i + n i / 4 := by
  have unit := norm_map_exp_ratCast ι ((fun i => (β i : ℕ) / 4) ⬝ᵥ riemannForm ℚ g *ᵥ x)
  have : (fun i => x i + n i / 4) = (fun i => x i + (β i : ℕ) / 4) + Int.cast ∘ fun i => n i / 4 := by
    ext i
    have : (n i : ℚ) = ((β i : ℕ) + 4 * (n i / 4) : ℤ) := congrArg _ (by have := h i; omega)
    simp [this]
    ring
  rw [this, thetaNorm_add_intCast, ← one_mul (thetaNorm ..), ← unit]
  simp [coord, dotProduct_riemannForm_mulVec, thetaNorm, Pi.add_def]

theorem norm_null_eq_thetaNorm {β : Quarter g} (m n : Fin (g + g) → ℤ)
    (h : ∀ i, (β i : ℕ) = (m i + 2 * n i) % 4) :
    ‖ι (null Ω β)‖ = thetaNorm ι Ω ((2⁻¹ : ℚ) • ((2⁻¹ : ℚ) • (Int.cast ∘ m) + Int.cast ∘ n)) := by
  refine .trans ?_ ((norm_coord_eq_thetaNorm ι (Ω := Ω) 0 h).trans (congrArg _ ?_))
  · simp [null, ← Pi.zero_def]
  · ext
    simp
    ring

theorem hasGoodReduction_iff (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) :
    HasGoodReduction ι Ω ↔ tropicalTheta ι Ω = 0 := by
  have flat := isFlat_tropicalTheta ι hp hΩ
  refine ⟨fun h => flat.eq_zero_of_half fun m => le_antisymm ?_ (flat.nonneg _), fun h β β' => ?_⟩
  · obtain ⟨n, hn⟩ := exists_thetaNorm_eq_halfMax ι Ω 0
    obtain ⟨β, hβ⟩ := exists_quarter_eq_emod m
    obtain ⟨β', hβ'⟩ := exists_quarter_eq_emod fun i => 0 + 2 * n i
    obtain ⟨δ, hδ⟩ := h β β'
    rw [norm_null_eq_thetaNorm ι 0 n hβ', norm_null_eq_thetaNorm ι m (fun i => (δ i : ℕ)) fun i => by
      have := hβ i; simp only [Pi.add_apply]; omega] at hδ
    refine sub_nonpos.2 (Real.log_le_log (halfMax_pos ι hp hΩ 0) ?_)
    exact hn.ge.trans (le_of_eq_of_le (by simp) (hδ.trans (thetaNorm_le_halfMax ..)))
  · have const (x) : halfMax ι Ω x = halfMax ι Ω 0 := by simpa [h] using halfMax_eq_mul_exp ι hp hΩ x
    obtain ⟨n, hn⟩ := exists_thetaNorm_eq_halfMax ι Ω ((2⁻¹ : ℚ) • (Int.cast ∘ fun i => (β i : ℕ)))
    obtain ⟨δ, hδ⟩ := exists_quarter_eq_emod n
    refine ⟨δ, ?_⟩
    rw [norm_null_eq_thetaNorm ι (fun i => (β' i : ℕ)) (fun _ => 0) fun i => by omega,
      norm_null_eq_thetaNorm ι (fun i => (β i : ℕ)) n fun i => by
        have := hδ i; simp only [Pi.add_apply]; omega, hn, const]
    exact (thetaNorm_le_halfMax ..).trans (const _).le

theorem exists_tropicalTheta_eq_add (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) {x y : Fin (g + g) → ℚ}
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ β, ‖ι (coord Ω (fun i => x i) β)‖ = c * ‖ι (coord Ω (fun i => y i) β)‖) :
    ∃ D, ∀ m : Fin (g + g) → ℤ, tropicalTheta ι Ω (2 • y + (2⁻¹ : ℚ) • (Int.cast ∘ m)) =
      tropicalTheta ι Ω (2 • x + (2⁻¹ : ℚ) • (Int.cast ∘ m)) + D := by
  refine ⟨Real.log c, fun m => ?_⟩
  have : halfMax ι Ω (2 • x + (2⁻¹ : ℚ) • (Int.cast ∘ m)) =
      c * halfMax ι Ω (2 • y + (2⁻¹ : ℚ) • (Int.cast ∘ m)) := by
    simp only [halfMax, halfNorms_eq_range, sSup_range, Real.mul_iSup_of_nonneg hc]
    refine iSup_congr fun n => ?_
    obtain ⟨β, hβ⟩ := exists_quarter_eq_emod fun i => m i + 2 * n i
    have (z : Fin (g + g) → ℚ) : ‖ι (coord Ω (fun i => z i) β)‖ =
        thetaNorm ι Ω ((2⁻¹ : ℚ) • (2 • z + (2⁻¹ : ℚ) • (Int.cast ∘ m) + Int.cast ∘ n)) :=
      (norm_coord_eq_thetaNorm ι z hβ).trans (congrArg _ (by ext; simp; ring))
    rw [← this, ← this, h]
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 (this ▸ (halfMax_pos ι hp hΩ _).ne')
  rw [tropicalTheta_eq_log_sub, tropicalTheta_eq_log_sub, this, Real.log_mul h₁ h₂]
  ring

theorem isIsometry_of_isTateMatrix (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) {l : ℕ} [hl : Fact l.Prime]
    (hl₂ : l ≠ 2) {σ : ℂ ≃+* ℂ} (hσ : ∀ z, ‖ι (σ z)‖ = ‖ι z‖)
    {γ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[l]} (hγ : IsTateMatrix σ Ω Ω γ) :
    IsIsometry (tropicalTheta ι Ω) γ := by
  intro a m m' hm
  have flat := isFlat_tropicalTheta ι hp hΩ
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2
    (Nat.coprime_pow_primes 4 a Nat.prime_two hl.out hl₂.symm)
  let x (m : Fin (g + g) → ℤ) (i) : ℚ := 16 * u * m i / l ^ a
  have hx (m : Fin (g + g) → ℤ) :
      tropicalTheta ι Ω (fun i => m i / l ^ a) = tropicalTheta ι Ω (x m) := by
    refine .trans (congrArg _ (funext fun i => ?_)) (flat.periodic _ fun i => v * m i)
    have : (u * 16 + v * l ^ a : ℚ) = 1 := mod_cast huv
    have := hl.out.pos
    simp only [x, Pi.add_apply, Function.comp_apply, Int.cast_mul]
    field_simp
    grind
  have H (k : ℕ) : ∃ D, ∀ n : Fin (g + g) → ℤ,
      tropicalTheta ι Ω (k • x m' + (2⁻¹ : ℚ) • (Int.cast ∘ n)) =
        tropicalTheta ι Ω (k • x m + (2⁻¹ : ℚ) • (Int.cast ∘ n)) + D := by
    obtain ⟨c, hc⟩ := hγ a (fun i => k * u * m i) (fun i => k * u * m' i) (by
      push_cast
      exact (congrArg ((k * u : ZMod (l ^ a)) • ·) hm).trans (mulVec_smul ..).symm)
    have (m : Fin (g + g) → ℤ) : k • x m = 2 • fun i => (8 * (k * u * m i) / l ^ a : ℚ) := by
      ext
      simp [x]
      ring
    rw [this, this]
    refine exists_tropicalTheta_eq_add ι hp hΩ (norm_nonneg (ι c)) fun β => ?_
    simpa [hσ, torsionPoint] using congrArg (‖ι ·‖) (congrFun hc β)
  rw [hx, hx]
  refine le_antisymm (flat.le_of_add_half fun k => ?_) (flat.le_of_add_half H)
  obtain ⟨D, hD⟩ := H k
  exact ⟨-D, fun n => by linarith [hD n]⟩

theorem invariance : Invariance := fun _ _ _ ι _ hp hΩ =>
  ⟨hasGoodReduction_iff ι hp hΩ, fun _ _ ⟨_, _, hσ, hγ⟩ => isIsometry_of_isTateMatrix ι hp hΩ hp hσ hγ⟩

end MainClauses.AnabelianReciprocity.ProP.Reduction
