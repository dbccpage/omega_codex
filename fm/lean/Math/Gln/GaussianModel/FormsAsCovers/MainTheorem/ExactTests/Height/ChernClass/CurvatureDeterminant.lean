import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.SeriesNaturality

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
open Matrix
variable {R V U ι : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U] [Fintype ι]

def IsOdd (N : Matrix ι ι R) : Prop := ∀ i j k l, N i j * N k l = -(N i l * N k j)

namespace IsOdd
variable {N N' : Matrix ι ι R} (h : IsOdd N)
include h

theorem mul (M : Matrix ι ι R) : IsOdd (M * N) := fun i j k l => by
  simp only [mul_apply, sum_mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by linear_combination M i a * M k b * h a j b l

theorem sq : N * N = -N.trace • N := by ext i j; simp [mul_apply, trace, h i _ _ j, mul_sum, mul_comm]

variable [DecidableEq ι] [Algebra ℂ R]

open Polynomial in
theorem det_mul : det (1 + N) * (1 - N.trace) = 1 := by
  have : IsAddTorsionFree R := .of_isTorsionFree ℂ R
  let f := det (1 + (.X : R[X]) • N.map C)
  have val {S : Type} [CommRing S] [Algebra R S] (x : S) : aeval x f = det (1 + x • N.map (algebraMap R S)) := by
    rw [AlgHom.map_det, map_add, map_one]; congr 2; ext; simp [mul_comm x]
  have law {S : Type} [CommRing S] [Algebra R S] (x y : S) : aeval x f * aeval y f = aeval (x + y * (1 - x * algebraMap _ _ N.trace)) f := by
    have : N.map (algebraMap R S) * N.map (algebraMap R S) = -algebraMap R S N.trace • N.map (algebraMap R S) := by
      rw [← Matrix.map_mul, h.sq]; ext : 1; simp
    rw [val, val, val, ← Matrix.det_mul]; congr 1
    simp only [add_mul, mul_add, smul_mul_smul, this, one_mul, mul_one]; module
  have slope : f.derivative.eval 0 = N.trace := derivative_det_one_add_X_smul N
  have const : aeval (C .X : R[X][X]) f = C f := (aeval_algebraMap_apply R[X][X] (.X : R[X]) f).trans (by simp)
  have e := law (C .X : R[X][X]) .X
  rw [const, ← eval_map_algebraMap, ← aeval_map_algebraMap R[X] (_ + _), ← comp_eq_aeval, eval_map_algebraMap, aeval_X_left_eq_map] at e
  replace e := congr((derivative $e).eval 0)
  simp [derivative_comp, derivative_map, eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero, slope] at e
  have zero : derivative (f * (1 - .X * C N.trace)) = 0 := by simp; linear_combination -e
  have one := eq_C_of_derivative_eq_zero zero
  rw [coeff_zero_eq_aeval_zero] at one
  simpa [-coe_aeval_eq_eval, val] using congr(aeval (1 : R) $one)

theorem det_sub (k : IsOdd N') : det (1 + N - N') * ((1 - N.trace) * (1 + N'.trace) - (N * N').trace) = 1 := by
  have a := h.det_mul
  have b := (k.mul (det (1 + N) • N - 1)).det_mul
  have e : (1 + N) * (det (1 + N) • N - 1) = -1 := by
    simp only [mul_sub, add_mul, one_mul, mul_one, Matrix.mul_smul, h.sq]; linear_combination (norm := module) a • N
  rw [show 1 + N - N' = (1 + N) * (1 + (det (1 + N) • N - 1) * N') by rw [mul_add, ← mul_assoc, e]; simp [sub_eq_add_neg], Matrix.det_mul]
  generalize det (1 + (det (1 + N) • N - 1) * N') = d at b ⊢
  simp [sub_mul] at b
  linear_combination b + d * (1 + N'.trace) * a

end IsOdd

theorem coeff_det [DecidableEq ι] {u : Matrix ι (Fin 2) R} {v : Matrix (Fin 2) ι R} (h : v * u = 1) (M : Matrix ι ι R) {j} (le : Fintype.card ι ≤ j + 1) :
    coeff j (det (1 + (X : R⟦X⟧) • ((1 - u * v) * M).map PowerSeries.C)) = 0 := by
  nontriviality R
  set Ω := (1 - u * v) * M
  have dvd : .X ^ 2 ∣ (-Ω).charpoly := by
    let U := u.map Polynomial.C; let W := v.map Polynomial.C; let x : Polynomial R := .X
    have one : W * U = 1 := by simp [U, W, ← Matrix.map_mul, h]
    have sq : U * W * (U * W) = U * W := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, one, Matrix.one_mul]
    have zero : U * W * Ω.map Polynomial.C = 0 := by simp [Matrix.mul_assoc U, W, ← Matrix.map_mul, Ω, ← Matrix.mul_assoc v, Matrix.mul_sub, h]
    have e : (-Ω).charmatrix = (1 + (x - 1) • (U * W)) * (x • 1 + (1 - x) • (U * W) + Ω.map Polynomial.C) := by
      simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, sq, zero, one_mul, mul_one, charmatrix, map_neg, RingHom.mapMatrix_apply, scalar_apply, ← smul_one_eq_diagonal]
      module
    rw [charpoly, e, det_mul, ← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul, one]
    simp [sub_smul, x]
  have e : det (1 + (X : R⟦X⟧) • Ω.map PowerSeries.C) = Polynomial.coeToPowerSeries.ringHom (-Ω).charpolyRev := by
    rw [charpolyRev, RingHom.map_det, sub_eq_add_neg, map_add, map_one]; congr 2; ext : 1; simp [mul_comm X]
  rw [e, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, ← reverse_charpoly]
  obtain lt | ge := lt_or_ge (Fintype.card ι) j
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.reverse_natDegree_le _).trans_lt (by simpa))
  rw [Polynomial.coeff_reverse, charpoly_natDegree_eq_dim, Polynomial.revAt_le ge]
  exact Polynomial.X_pow_dvd_iff.1 dvd _ (by omega)

variable (R V) in
structure Pairing where
  B : LinearMap.BilinForm R V
  swap (a b c d) : B a b * B c d = -(B a d * B c b)

namespace Pairing
variable (P : Pairing R V)

def Q : LinearMap.BilinForm R (V ⊗[R] V) := P.B.tmul P.B

@[simp] theorem Q_tmul (a b c d) : P.Q (a ⊗ₜ b) (c ⊗ₜ d) = P.B a c * P.B b d := mul_comm ..

theorem Q_left (a b ω) : P.Q (b ⊗ₜ a) ω = -P.Q (a ⊗ₜ b) ω := by
  induction ω with
  | tmul c d => simp only [Q_tmul]; linear_combination P.swap b c a d
  | _ => simp [*, add_comm]

theorem Q_right (a b ω) : P.Q ω (b ⊗ₜ a) = -P.Q ω (a ⊗ₜ b) := by
  induction ω with
  | tmul c d => simpa using P.swap c b d a
  | _ => simp [*, add_comm]

end Pairing

def dot (w : ι → R) (γ : ι → V) : V := ∑ i, w i • γ i

@[simp] theorem sub_dot (w w' : ι → R) (γ : ι → V) : dot (w - w') γ = dot w γ - dot w' γ := by simp [dot, sub_smul]
@[simp] theorem smul_dot (c : R) (w : ι → R) (γ : ι → V) : dot (c • w) γ = c • dot w γ := by simp [dot, mul_smul, Finset.smul_sum]

structure Half (α a p q : ι → R) (γ β : ι → V) (θ : V) : Prop where
  unit : α ⬝ᵥ a = 1 ∧ p ⬝ᵥ q = 1 ∧ α ⬝ᵥ p = 0
  dot : dot a γ = 0 ∧ dot q β = 0 ∧ dot α β = θ ∧ dot p γ = -θ

variable (R V ι) in
structure Model extends Pairing R V where
  (α a p q : ι → R)
  (γ β γ' β' : ι → V)
  (θ θ' : V)
  half : Half α a p q γ β θ
  half' : Half a α q p γ' β' θ'

namespace Model
variable (m : Model R V ι) (f f' : ι → R)

def inner : R := f' ⬝ᵥ f - (m.α ⬝ᵥ f) * (f' ⬝ᵥ m.a) - (m.q ⬝ᵥ f) * (f' ⬝ᵥ m.p)

def gram (c : R) : R :=
  letI x := dot f m.γ + (m.q ⬝ᵥ f) • m.θ; letI x' := dot f' m.γ' + (f' ⬝ᵥ m.p) • m.θ'
  letI y := dot f' m.β - (f' ⬝ᵥ m.a) • m.θ; letI y' := dot f m.β' - (m.α ⬝ᵥ f) • m.θ'
  (1 - (∑ i, m.B (m.β i) (m.β' i) - m.B m.θ m.θ' - c * m.B y y')) * (1 + (∑ i, m.B (m.γ i) (m.γ' i) - m.B m.θ m.θ' - c * m.B x x')) -
    m.Q (∑ i, m.γ i ⊗ₜ m.β i - c • x ⊗ₜ y) (∑ i, m.γ' i ⊗ₜ m.β' i - c • x' ⊗ₜ y')

def curvature [DecidableEq ι] (n : R) : Matrix ι ι R := (1 - (vecMulVec m.a m.α + vecMulVec m.p m.q)) *
  (n • vecMulVec f f' + of (fun i j => m.B (m.β i) (m.β' j)) - of fun i j => m.B (m.γ j) (m.γ' i))

theorem det_mul [DecidableEq ι] [Algebra ℂ R] {n j : R} (h : (1 + n * m.inner f f') * j = 1) : det (1 + m.curvature f f' n) * m.gram f f' (n * j) = 1 + n * m.inner f f' := by
  obtain ⟨e, he⟩ : ∃ e, e = f - (m.α ⬝ᵥ f) • m.a - (m.q ⬝ᵥ f) • m.p := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e, e = f' - (f' ⬝ᵥ m.a) • m.α - (f' ⬝ᵥ m.p) • m.q := ⟨_, rfl⟩
  unfold curvature
  set P := 1 - (vecMulVec m.a m.α + vecMulVec m.p m.q)
  set N := of fun i j => m.B (m.β i) (m.β' j)
  set N' := of fun i j => m.B (m.γ j) (m.γ' i)
  obtain ⟨G, hG⟩ : ∃ G, G = P - (n * j) • vecMulVec e e' := ⟨_, rfl⟩
  have left : P *ᵥ f = e := by simp [P, he, sub_mulVec, add_mulVec, vecMulVec_mulVec, sub_sub]
  have right : f' ᵥ* P = e' := by simp [P, he', vecMul_sub, vecMul_add, vecMul_vecMulVec, sub_sub]
  have size : f' ⬝ᵥ e = m.inner f f' := by simp [he, inner]
  have inv : (1 + n • vecMulVec e f') * G = P := by
    simp only [hG, mul_sub, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, right, vecMul_vecMulVec, size, vecMulVec_smul]
    linear_combination (norm := module) (-n * h) • vecMulVec e e'
  have sum {U : Type} [AddCommGroup U] [Module R U] (Φ : V →ₗ[R] V →ₗ[R] U) (u v : ι → V) : ∑ i, ∑ k, G i k • Φ (u i) (v k) =
      ∑ i, Φ (u i) (v i) - (Φ (dot m.a u) (dot m.α v) + Φ (dot m.p u) (dot m.q v)) - (n * j) • Φ (dot e u) (dot e' v) := by
    have (x y : ι → R) : ∑ i, ∑ k, vecMulVec x y i k • Φ (u i) (v k) = Φ (dot x u) (dot y v) := by
      rw [sum_comm]; simp [dot, vecMulVec_apply, Finset.smul_sum, smul_smul, mul_comm]
    simp [hG, P, sub_smul, add_smul, sum_add_distrib, mul_smul (n * j), ← Finset.smul_sum, this, one_apply]
  have x : (G * N).trace = ∑ i, ∑ k, G i k • LinearMap.flip m.B (m.β' i) (m.β k) := rfl
  have y : (G * N').trace = ∑ i, ∑ k, G i k • m.B (m.γ i) (m.γ' k) := rfl
  have z : (G * N * (G * N')).trace = m.Q (∑ i, ∑ k, G i k • TensorProduct.mk R V V (m.γ i) (m.β k)) (∑ i, ∑ k, G i k • (TensorProduct.mk R V V).flip (m.β' i) (m.γ' k)) := by
    simp only [LinearMap.map_sum₂]
    simp only [map_sum, trace, Matrix.diag, mul_apply, sum_mul_sum]
    refine sum_congr rfl fun _ _ => sum_comm.trans ?_
    congr! 3; simp [N, N']; ring
  have main := (IsOdd.mul (N := N) (fun _ _ _ _ => m.swap ..) G).det_sub (.mul (N := N') (fun _ _ _ _ => (m.swap ..).trans (by rw [mul_comm]; rfl)) G)
  rw [show (1 - (G * N).trace) * (1 + (G * N').trace) - (G * N * (G * N')).trace = m.gram f f' (n * j) by
    rw [x, y, z, sum, sum, sum, sum]
    simp only [gram, he, he', sub_dot, smul_dot, m.half.dot, m.half'.dot, smul_zero, sub_zero, smul_neg, sub_neg_eq_add, LinearMap.flip_apply, TensorProduct.mk_apply,
      map_zero, LinearMap.zero_apply, add_zero, zero_add, map_neg, LinearMap.neg_apply, neg_neg, neg_zero, smul_eq_mul]] at main
  rw [show 1 + P * (n • vecMulVec f f' + N - N') = (1 + n • vecMulVec e f') * (1 + G * N - G * N') by
    simp only [mul_sub, mul_add, ← mul_assoc, inv, mul_one, Matrix.mul_smul, mul_vecMulVec, left]; abel, Matrix.det_mul, mul_assoc, main, ← smul_vecMulVec,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  simp [size]

omit m f f' in
theorem _root_.FormsAsCovers.Summit.Height.Half.series {α a p q : ι → R} {γ β} {θ : V} (h : Half α a p q γ β θ) :
    Half (R := R⟦X⟧) (PowerSeries.C ∘ α) (PowerSeries.C ∘ a) (PowerSeries.C ∘ p) (PowerSeries.C ∘ q) (fun i => (1 : R⟦X⟧) ⊗ₜ[R] γ i) (1 ⊗ₜ β ·) (1 ⊗ₜ θ) := by
  have (w : ι → R) (γ : ι → V) : dot (PowerSeries.C ∘ w) (fun i => (1 : R⟦X⟧) ⊗ₜ[R] γ i) = 1 ⊗ₜ dot w γ := by
    simp only [dot, TensorProduct.tmul_sum, TensorProduct.tmul_smul, Function.comp, PowerSeries.C_eq_algebraMap, algebraMap_smul]
  exact ⟨by simp [← RingHom.map_dotProduct, h.unit], by simp [this, h.dot, TensorProduct.tmul_neg]⟩

def series : Model R⟦X⟧ (R⟦X⟧ ⊗[R] V) ι where
  B := (X : R⟦X⟧) • m.B.baseChange R⟦X⟧
  swap a b c d := by
    induction a with
    | add _ _ x y => simp only [map_add, LinearMap.add_apply]; linear_combination x + y
    | tmul s a => induction b with
      | add _ _ x y => simp only [map_add]; linear_combination x + y
      | tmul t b => induction c with
        | add _ _ x y => simp only [map_add, LinearMap.add_apply]; linear_combination x + y
        | tmul u c => induction d with
          | add _ _ x y => simp only [map_add]; linear_combination x + y
          | tmul v d =>
            have := congr(PowerSeries.C $(m.swap a b c d))
            simp [PowerSeries.smul_eq_C_mul] at this ⊢; linear_combination X ^ 2 * s * t * u * v * this
  α := _; a := _; p := _; q := _; γ := _; β := _; γ' := _; β' := _; θ := _; θ' := _
  half := m.half.series
  half' := m.half'.series

@[simp] theorem series_B (a b) : m.series.B (1 ⊗ₜ a) (1 ⊗ₜ b) = X * .C (m.B a b) := by simp [series, PowerSeries.smul_eq_C_mul]

theorem coeff_eq_zero [Algebra ℂ R] (n : R) {D E : R⟦X⟧} (unit : IsUnit D) {k} (le : Fintype.card ι ≤ k + 1)
    (h : ∀ j, (1 + X * .C n * m.series.inner (PowerSeries.C ∘ f) (PowerSeries.C ∘ f')) * j = 1 → D = E * j * m.series.gram (PowerSeries.C ∘ f) (PowerSeries.C ∘ f') (X * .C n * j)) : coeff k (E * D⁻¹ʳ) = 0 := by
  classical
  obtain ⟨j, e⟩ := (isUnit_series (F := 1 + X * .C n * m.series.inner (PowerSeries.C ∘ f) (PowerSeries.C ∘ f')) (by simp)).exists_right_inv
  have : det (1 + m.series.curvature (PowerSeries.C ∘ f) (PowerSeries.C ∘ f') (X * .C n)) = E * D⁻¹ʳ :=
    (Ring.eq_mul_inverse_iff_mul_eq _ _ _ unit).2 (by rw [h j e]; linear_combination E * j * m.series.det_mul _ _ e + E * e)
  rw [← this]
  convert coeff_det (u := (of ![m.a, m.p])ᵀ) (v := of ![m.α, m.q]) ?_
    (n • vecMulVec f f' + of (fun i j => m.B (m.β i) (m.β' j)) - of fun i j => m.B (m.γ j) (m.γ' i)) le using 4
  · ext : 1
    simp only [curvature, Matrix.smul_apply, map_apply, mul_apply, map_sum, Finset.smul_sum]
    congr! 1; simp [series, mul_apply, vecMulVec_apply, one_apply, PowerSeries.smul_eq_C_mul]; ring
  · ext i j; fin_cases i <;> fin_cases j
    exacts [m.half.unit.1, m.half.unit.2.2, (dotProduct_comm ..).trans m.half'.unit.2.2, m.half'.unit.2.1]

end Model
end FormsAsCovers.Summit.Height
