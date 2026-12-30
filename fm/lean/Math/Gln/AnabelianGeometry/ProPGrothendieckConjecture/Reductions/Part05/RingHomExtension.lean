import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.S
theorem ringHomExtension_holds : OE := by
  intro E O _ h
  have a : ∀ x : E, ∃ (n : ℕ) (t : O), n ≠ 0 ∧ (t : ℂ) = n * x := fun x => by
    obtain ⟨y, y0, e⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic x))).exists_integral_multiple
    have m : (y : ℂ) * x ∈ O := (h _).2 ⟨mul_mem (intCast_mem E y) x.2, by rwa [zsmul_eq_mul] at e⟩
    refine ⟨y.natAbs, ⟨_, ?_⟩, Int.natAbs_ne_zero.2 y0, rfl⟩
    rw [← Int.cast_natCast]
    obtain u | u := Int.natAbs_eq y
    · rwa [← u]
    · rw [← neg_eq_iff_eq_neg.2 u, Int.cast_neg, neg_mul]
      exact neg_mem m
  refine ⟨a, fun R _ _ j => ?_⟩
  choose n t n0 ht using a
  have c : ∀ m : ℕ, m ≠ 0 → ∀ u v : R, m • u = m • v → u = v := fun m o u v e =>
    smul_right_injective R (Nat.cast_ne_zero.2 o : (m : ℚ) ≠ 0) (by simpa only [Nat.cast_smul_eq_nsmul] using e)
  obtain ⟨J, b⟩ : ∃ J : E → R, ∀ x, n x • J x = j (t x) :=
    ⟨fun x => (n x : ℚ)⁻¹ • j (t x), fun x => by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (n0 x))]⟩
  have k : ∀ (x : E) (m : ℕ) (s : O), (s : ℂ) = m * x → m • J x = j s := fun x m s e => c _ (n0 x) _ _ (by
    rw [smul_comm, b, ← map_nsmul, ← map_nsmul]
    exact congrArg j (Subtype.ext (by simp [e, ht, mul_left_comm])))
  have k1 : ∀ (s : O) (x : E), (s : ℂ) = x → J x = j s := fun s x e => by simpa using k x 1 s (by simpa using e)
  refine ⟨⟨⟨⟨J, (k1 1 1 rfl).trans (map_one j)⟩, fun x y => c _ (mul_ne_zero (n0 x) (n0 y)) _ _ ?_⟩, (k1 0 0 rfl).trans (map_zero j),
    fun x y => c _ (mul_ne_zero (n0 x) (n0 y)) _ _ ?_⟩, k1⟩
  · show _ • J (x * y) = _ • (J x * J y)
    rw [k _ _ (t x * t y) (by simp [ht]; ring), map_mul, ← b, ← b, smul_mul_smul_comm]
  · show _ • J (x + y) = _ • (J x + J y)
    rw [k _ _ (n y • t x + n x • t y) (by simp [ht]; ring), map_add, map_nsmul, map_nsmul, ← b, ← b, smul_add, smul_smul, smul_smul, mul_comm (n y)]
end ProPGrothendieck.GrothendieckReductions.S
