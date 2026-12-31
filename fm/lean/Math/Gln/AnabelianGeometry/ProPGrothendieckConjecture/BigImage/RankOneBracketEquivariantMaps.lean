import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.TransvectionIdentities

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix

section
variable {K m : Type} [Field K] [CharZero K] [Fintype m] [DecidableEq m] {Ω : Matrix m m K}

def CommutesWithRankOneBrackets (Ω : Matrix m m K) (f : Matrix m m K →ₗ[K] Matrix m m K) : Prop :=
  ∀ v b, f (rankOneOfForm Ω v v * b - b * rankOneOfForm Ω v v) = rankOneOfForm Ω v v * f b - f b * rankOneOfForm Ω v v

theorem commutesWithRankOneBrackets_sub {f g : Matrix m m K →ₗ[K] Matrix m m K} (hf : CommutesWithRankOneBrackets Ω f) (hg : CommutesWithRankOneBrackets Ω g) : CommutesWithRankOneBrackets Ω (f - g) :=
  fun v b => by simp only [LinearMap.sub_apply, hf v b, hg v b, Matrix.mul_sub, Matrix.sub_mul]; abel
theorem commutesWithRankOneBrackets_add {f g : Matrix m m K →ₗ[K] Matrix m m K} (hf : CommutesWithRankOneBrackets Ω f) (hg : CommutesWithRankOneBrackets Ω g) : CommutesWithRankOneBrackets Ω (f + g) :=
  fun v b => by simp only [LinearMap.add_apply, hf v b, hg v b, Matrix.mul_add, Matrix.add_mul]; abel
theorem commutesWithRankOneBrackets_smul {f : Matrix m m K →ₗ[K] Matrix m m K} (c : K) (hf : CommutesWithRankOneBrackets Ω f) : CommutesWithRankOneBrackets Ω (c • f) :=
  fun v b => by simp only [LinearMap.smul_apply, hf v b, smul_sub, Matrix.mul_smul, Matrix.smul_mul]
theorem commutesWithRankOneBrackets_id : CommutesWithRankOneBrackets Ω (LinearMap.id : Matrix m m K →ₗ[K] Matrix m m K) := fun _ _ => rfl

def formAdjointMap (Ω : Matrix m m K) : Matrix m m K →ₗ[K] Matrix m m K where
  toFun X := Ω⁻¹ * Xᵀ * Ω
  map_add' X Y := by simp [transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
def traceSmulOne : Matrix m m K →ₗ[K] Matrix m m K where
  toFun X := X.trace • (1 : Matrix m m K)
  map_add' X Y := by simp [trace_add, add_smul]
  map_smul' c X := by simp [trace_smul, smul_smul]
theorem formAdjointMap_apply (X : Matrix m m K) : formAdjointMap Ω X = Ω⁻¹ * Xᵀ * Ω := rfl
theorem traceSmulOne_apply (X : Matrix m m K) : (traceSmulOne : Matrix m m K →ₗ[K] Matrix m m K) X = X.trace • (1 : Matrix m m K) := rfl

theorem commutesWithRankOneBrackets_formAdjointMap (hΩ : Ωᵀ = -Ω) (hd : IsUnit Ω.det) : CommutesWithRankOneBrackets Ω (formAdjointMap Ω) := fun v b => by
  have hu : Ω * Ω⁻¹ = 1 := Ω.mul_nonsing_inv hd
  have key (A B : Matrix m m K) : Ω⁻¹ * (A * B) * Ω = (Ω⁻¹ * A * Ω) * (Ω⁻¹ * B * Ω) := by
    rw [show Ω⁻¹ * A * Ω * (Ω⁻¹ * B * Ω) = Ω⁻¹ * A * (Ω * Ω⁻¹) * B * Ω by simp only [Matrix.mul_assoc], hu,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  simp only [formAdjointMap_apply]
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, key, key, form_adjoint_rankOneOfForm hΩ hd v v]
  noncomm_ring
theorem commutesWithRankOneBrackets_traceSmulOne : CommutesWithRankOneBrackets Ω (traceSmulOne : Matrix m m K →ₗ[K] Matrix m m K) := fun v b => by
  simp only [traceSmulOne_apply]
  rw [trace_sub, trace_mul_comm, sub_self, zero_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, sub_self]

theorem map_rankOneOfForm_eq_zero_of_one_value (hΩ : Ωᵀ = -Ω) {Ψ : Matrix m m K →ₗ[K] Matrix m m K} (hf : CommutesWithRankOneBrackets Ω Ψ) (hz : ∀ v, Ψ (rankOneOfForm Ω v v) = 0)
    {x₀ y₀ : m → K} (h1 : alternatingFormOfMatrix Ω x₀ y₀ = 1) (h0 : Ψ (rankOneOfForm Ω x₀ y₀) = 0) (x y : m → K) : Ψ (rankOneOfForm Ω x y) = 0 := by
  have an : ∀ x y, Ψ (rankOneOfForm Ω y x) = -Ψ (rankOneOfForm Ω x y) := fun x y => by
    rw [eq_neg_iff_add_eq_zero]
    simpa only [rankOneOfForm_add_left, rankOneOfForm_add_right, map_add, hz, zero_add, add_zero, add_comm] using hz (x + y)
  have E : ∀ v x y, rankOneOfForm Ω v v * Ψ (rankOneOfForm Ω x y) - Ψ (rankOneOfForm Ω x y) * rankOneOfForm Ω v v =
      alternatingFormOfMatrix Ω v x • Ψ (rankOneOfForm Ω v y) - alternatingFormOfMatrix Ω y v • Ψ (rankOneOfForm Ω x v) := fun v x y => by
    rw [← hf v (rankOneOfForm Ω x y), rankOneOfForm_self_commutator, map_sub, map_smul, map_smul]
  have Q : ∀ x y, Ψ (rankOneOfForm Ω x y) = 0 → alternatingFormOfMatrix Ω y x ≠ 0 → ∀ v, Ψ (rankOneOfForm Ω x v) = 0 := fun x y h n v => by
    have R : ∀ u, alternatingFormOfMatrix Ω u x • Ψ (rankOneOfForm Ω u y) - alternatingFormOfMatrix Ω y u • Ψ (rankOneOfForm Ω x u) = 0 := fun u => by
      rw [← E u x y, h, Matrix.mul_zero, Matrix.zero_mul, sub_self]
    have h2 : alternatingFormOfMatrix Ω v x • Ψ (rankOneOfForm Ω v y) - (alternatingFormOfMatrix Ω y v • Ψ (rankOneOfForm Ω x v) + alternatingFormOfMatrix Ω y x • Ψ (rankOneOfForm Ω x v)) = 0 := by
      simpa only [alternatingFormOfMatrix_add_left, alternatingFormOfMatrix_add_right, rankOneOfForm_add_left, rankOneOfForm_add_right, map_add, h, hz, alternatingFormOfMatrix_self hΩ, add_zero, add_smul] using R (v + x)
    refine smul_right_injective (Matrix m m K) n ?_
    dsimp only
    rw [smul_zero]
    calc alternatingFormOfMatrix Ω y x • Ψ (rankOneOfForm Ω x v) = (alternatingFormOfMatrix Ω v x • Ψ (rankOneOfForm Ω v y) - alternatingFormOfMatrix Ω y v • Ψ (rankOneOfForm Ω x v)) -
        (alternatingFormOfMatrix Ω v x • Ψ (rankOneOfForm Ω v y) - (alternatingFormOfMatrix Ω y v • Ψ (rankOneOfForm Ω x v) + alternatingFormOfMatrix Ω y x • Ψ (rankOneOfForm Ω x v))) := by abel
      _ = 0 := by rw [R v, h2, sub_zero]
  have hx : ∀ v, Ψ (rankOneOfForm Ω x₀ v) = 0 := Q x₀ y₀ h0 (by rw [alternatingFormOfMatrix_antisymm hΩ, h1]; exact neg_ne_zero.2 one_ne_zero)
  have hy : ∀ v, Ψ (rankOneOfForm Ω y₀ v) = 0 := Q y₀ x₀ (by rw [an, h0, neg_zero]) (by rw [h1]; exact one_ne_zero)
  by_cases n : alternatingFormOfMatrix Ω y₀ x = 0
  · have e := Q (x + x₀) y₀ (by rw [an, hy, neg_zero])
      (by rw [alternatingFormOfMatrix_add_right, n, zero_add, alternatingFormOfMatrix_antisymm hΩ, h1]; exact neg_ne_zero.2 one_ne_zero) y
    rwa [rankOneOfForm_add_left, map_add, hx, add_zero] at e
  · exact Q x y₀ (by rw [an, hy, neg_zero]) n y
end
end ProPGrothendieck.BigImage₂
