import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.ConjugationCoordinates

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {V W : Subgroup F}
  (ch : V →* Multiplicative (ZMod p)) (hiff : ∀ v : V, (v : F) ∈ W ↔ ch v = 1)
include hiff

theorem nr_dec {t : F} (htV : t ∈ V) (htW : t ∉ W) {v : F} (hv : v ∈ V) :
    ∃ j : ℕ, v * (t ^ j)⁻¹ ∈ W := by
  set ct := Multiplicative.toAdd (ch ⟨t, htV⟩) with hct_def
  set cv := Multiplicative.toAdd (ch ⟨v, hv⟩) with hcv_def
  have hct : ct ≠ 0 := by
    intro h; apply htW; rw [hiff ⟨t, htV⟩]
    rw [← ofAdd_toAdd (ch ⟨t, htV⟩), ← hct_def, h, ofAdd_zero]
  refine ⟨(cv * ct⁻¹).val, ?_⟩
  rw [show v * (t ^ (cv * ct⁻¹).val)⁻¹ = ((⟨v, hv⟩ * (⟨t, htV⟩ ^ (cv * ct⁻¹).val)⁻¹ : V) : F) from rfl,
    hiff, map_mul, map_inv, map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one, ← hct_def, ← hcv_def, nsmul_eq_mul,
    ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hct]
  ring

theorem nr_norm {t : F} (ht : t ∈ V) (hWV : W ≤ V) {y : F} (hy : y ∈ W) : t * y * t⁻¹ ∈ W := by
  rw [show t * y * t⁻¹ = ((⟨t, ht⟩ * ⟨y, hWV hy⟩ * (⟨t, ht⟩)⁻¹ : V) : F) from rfl, hiff,
    map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul,
    ← hiff ⟨y, hWV hy⟩]
  exact hy

theorem pow_prime_mem_of_mem {v : F} (hv : v ∈ V) : v ^ p ∈ W := by
  rw [show v ^ p = ((⟨v, hv⟩ ^ p : V) : F) from rfl, hiff, map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

omit hiff in
theorem nr_inv_pow {l : F → ℤ_[p]} (hl : IsHom p W l) {x : F}
    (hW : ∀ k : ℕ, ∀ y ∈ W, x ^ k * y * (x ^ k)⁻¹ ∈ W) (hinv : ∀ y ∈ W, l (x * y * x⁻¹) = l y) :
    ∀ k : ℕ, ∀ y ∈ W, l (x ^ k * y * (x ^ k)⁻¹) = l y := by
  intro k
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    have h1 : x * y * x⁻¹ ∈ W := by have := hW 1 y hy; simpa using this
    rw [show x ^ (k + 1) * y * (x ^ (k + 1))⁻¹ = x ^ k * (x * y * x⁻¹) * (x ^ k)⁻¹ by
      rw [pow_succ]; group, ih _ h1, hinv y hy]

omit hiff in
theorem nr_P {l : F → ℤ_[p]} (hl : IsHom p W l) {x : F}
    (hW : ∀ k : ℕ, ∀ y ∈ W, x ^ k * y * (x ^ k)⁻¹ ∈ W) (hinv : ∀ y ∈ W, l (x * y * x⁻¹) = l y)
    {w : F} (hw : w ∈ W) (j : ℕ) : ∀ k : ℕ,
    (w * x ^ j) ^ k * (x ^ (j * k))⁻¹ ∈ W ∧ l ((w * x ^ j) ^ k * (x ^ (j * k))⁻¹) = k * l w := by
  intro k
  induction k with
  | zero => simp [isHom_map_one₂ p hl, W.one_mem]
  | succ k ih =>
    have e : (w * x ^ j) ^ (k + 1) * (x ^ (j * (k + 1)))⁻¹ =
        ((w * x ^ j) ^ k * (x ^ (j * k))⁻¹) * (x ^ (j * k) * w * (x ^ (j * k))⁻¹) := by
      rw [pow_succ, mul_add, mul_one, pow_add]; group
    have hc := hW (j * k) w hw
    rw [e]
    refine ⟨W.mul_mem ih.1 hc, ?_⟩
    rw [hl.2 _ ih.1 _ hc, ih.2, nr_inv_pow p hl hW hinv _ _ hw]
    push_cast; ring

omit hiff in
theorem invariant_hom_pow_prime {l : F → ℤ_[p]} (hl : IsHom p W l) {x : F}
    (hW : ∀ k : ℕ, ∀ y ∈ W, x ^ k * y * (x ^ k)⁻¹ ∈ W) (hinv : ∀ y ∈ W, l (x * y * x⁻¹) = l y)
    (hxp : x ^ p ∈ W) {v : F} {j : ℕ} (hv : v * (x ^ j)⁻¹ ∈ W) :
    l (v ^ p) = p * l (v * (x ^ j)⁻¹) + j * l (x ^ p) := by
  obtain ⟨h1, h2⟩ := nr_P p hl hW hinv hv j p
  rw [inv_mul_cancel_right] at h1 h2
  have e : v ^ p = (v ^ p * (x ^ (j * p))⁻¹) * (x ^ p) ^ j := by
    rw [← pow_mul, mul_comm p j]; group
  rw [e, hl.2 _ h1 _ (W.pow_mem hxp j), h2, isHom_map_pow₂ p hl hxp]

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
