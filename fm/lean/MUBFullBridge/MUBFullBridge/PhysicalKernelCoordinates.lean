import MUB.QuaternionicMUB6
import MUBFullBridge.BraPerturbation
import MUBFullBridge.QuaternionicBridge
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinates of a physical candidate in the two corrected kernels

A candidate orthogonal to the equal-sign pair gives two unit complex ket
columns in the bra kernel. An injective eight-column basis of that kernel
recovers their coordinates. The 28 minors have Euclidean norm at most the
product of the two coordinate norms. The selected measurement kernel then
recovers the twelve cubic coordinates. All norms in these statements are
Euclidean norms, including the norm on unordered pairs.
-/

namespace MUBFullBridge.QuaternionicBridge

noncomputable section

open scoped ComplexConjugate
open WithLp

/-- Unordered exterior coordinates, indexed by increasing pairs exactly once. -/
abbrev MinorPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

abbrev Pair8 := MinorPair 8

abbrev KetIndex := Fin 6 ⊕ Fin 6
abbrev CVec (ι : Type*) := EuclideanSpace ℂ ι

/-- The increasing minors of two coordinate vectors. Eight input coordinates
give the 28 entries of the kernel witness. -/
def coordinateWedge {n : ℕ} (a b : CVec (Fin n)) : CVec (MinorPair n) :=
  toLp 2 fun p => a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1

/-- Sum both orientations over increasing pairs of indices, omitting a zero diagonal. -/
theorem triangle_sum {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → Fin n → M) (hdiag : ∀ i, f i i = 0) :
    (∑ p : (MinorPair n), (f p.1.1 p.1.2 + f p.1.2 p.1.1)) = ∑ i, ∑ j, f i j := by
  classical
  let s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let g (p : Fin n × Fin n) := f p.1 p.2 + f p.2 p.1
  have hs : (∑ p : (MinorPair n), g p.1) = ∑ p ∈ s, g p :=
    (Finset.sum_subtype s (fun _ => by simp [s]) g).symm
  change (∑ p : (MinorPair n), g p.1) = _
  rw [hs]
  simp only [s, Finset.sum_filter, Fintype.sum_prod_type, g]
  have hsplit (i j : Fin n) : (if i < j then f i j + f j i else 0) =
      (if i < j then f i j else 0) + (if i < j then f j i else 0) := by split <;> simp_all
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => if i < j then f j i else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr hij.le]
  · simp [hdiag]
  · simp [hji, not_lt.mpr hji.le]

/-- The two-column Cauchy–Binet identity with one term per ordered increasing
index pair. It applies both to projected bra rows and to ambient minors. -/
theorem minor_contraction {n : ℕ} (u v a b : Fin n → ℂ) :
    (∑ p : (MinorPair n), (u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1) *
      (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1)) =
      (∑ i, u i * a i) * (∑ j, v j * b j) - (∑ i, u i * b i) * (∑ j, v j * a j) := by
  let f (i j : Fin n) := u i * v j * (a i * b j - a j * b i)
  calc
    _ = ∑ p : (MinorPair n), (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp [f]
      ring
    _ = ∑ i, ∑ j, f i j := triangle_sum f (by simp [f])
    _ = _ := by
      simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring

private theorem coord_sq {ι : Type*} [Fintype ι] (x : CVec ι) :
    (‖x‖ ^ 2 : ℝ) = ∑ i, Complex.normSq (x i) := by
  simp [PiLp.norm_sq_eq_of_L2, Complex.normSq_eq_norm_sq]

private theorem coord_inner_self {ι : Type*} [Fintype ι] (a : CVec ι) :
    (∑ i, conj (a i) * a i) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  simp [coord_sq, Complex.normSq_eq_conj_mul_self]

/-- For the task of bounding the size of the unweighted minors, compare
all pairs of input vectors of the given Euclidean norms. The cost is the
Euclidean norm of the minor vector. -/
theorem coordinateWedge_norm_le {n : ℕ} (a b : CVec (Fin n)) :
    ‖coordinateWedge a b‖ ≤ ‖a‖ * ‖b‖ := by
  let d := ∑ i, conj (a i) * b i
  have hflip : (∑ i, conj (b i) * a i) = conj d := by simp [d, mul_comm]
  have h := minor_contraction (fun i => conj (a i)) (fun j => conj (b j)) a b
  have hminor (p : (MinorPair n)) : (conj (a p.1.1) * conj (b p.1.2) -
        conj (a p.1.2) * conj (b p.1.1)) *
      (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1) =
      (Complex.normSq (coordinateWedge a b p) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp [coordinateWedge]
  simp_rw [hminor] at h
  rw [coord_inner_self, coord_inner_self, hflip, show (∑ i, conj (a i) * b i) = d from rfl,
    Complex.mul_conj, ← Complex.ofReal_sum, ← coord_sq, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub] at h
  have hreal := Complex.ofReal_injective h
  nlinarith [Complex.normSq_nonneg d, norm_nonneg (coordinateWedge a b),
    mul_nonneg (norm_nonneg a) (norm_nonneg b)]

/-- Two full-rank rectangular stages suffice. The residual proof supplies
surjectivity of the row map and the positive lower stretch of its corrected
column map. Their complementary dimensions force the columns to span. -/
theorem corrected_basis_range_eq_ker {U E F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →ₗ[ℂ] F) (W : U →ₗ[ℂ] E) {s : ℝ} (hs : 0 < s)
    (hA : Function.Surjective A) (hAW : ∀ u, A (W u) = 0)
    (hW : ∀ u, s * ‖u‖ ≤ ‖W u‖)
    (hdim : Module.finrank ℂ U + Module.finrank ℂ F = Module.finrank ℂ E) :
    LinearMap.range W = LinearMap.ker A := by
  have hinj : Function.Injective W := by
    intro x y he
    by_contra hne
    have h := hW (x - y)
    rw [map_sub, he, sub_self, norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hs (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hsum := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hA, finrank_top] at hsum
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨u, rfl⟩
    exact hAW u
  · rw [LinearMap.finrank_range_of_inj hinj]
    omega

private theorem sum_norms_of_ket (v : RayVector) :
    ‖toLp 2 (ketOne v)‖ ^ 2 = rayNormSq v ∧
      ‖toLp 2 (ketTwo v)‖ ^ 2 = rayNormSq v := by
  have h (i : Fin 6) : Complex.normSq (symplecticTop (v i)) +
      Complex.normSq (symplecticBottom (v i)) = Quaternion.normSq (v i) := by
    simp [symplecticBottom, Complex.normSq_apply, Quaternion.normSq_def']
    ring
  constructor <;> rw [coord_sq, Fintype.sum_sum_type] <;>
    simp only [ketOne, ketTwo, Sum.elim_inl, Sum.elim_inr,
      Complex.normSq_neg, Complex.normSq_conj, ← Finset.sum_add_distrib, rayNormSq]
  · exact Finset.sum_congr rfl (fun i _ => h i)
  · exact Finset.sum_congr rfl (fun i _ => (add_comm _ _).trans (h i))

/-- Both symplectic columns of a normalized representative have Euclidean norm one. -/
theorem normalized_ket_norms (v : RayVector) (hv : Normalized v) :
    ‖toLp 2 (ketOne v)‖ = 1 ∧ ‖toLp 2 (ketTwo v)‖ = 1 := by
  obtain ⟨ha, hb⟩ := sum_norms_of_ket v
  change rayNormSq v = 1 at hv
  constructor <;> nlinarith [norm_nonneg (toLp 2 (ketOne v)), norm_nonneg (toLp 2 (ketTwo v))]

private def scalarDot (a b : KetIndex → ℂ) : ℂ := ∑ i, conj (a i) * b i

private theorem ket_overlaps (b v : RayVector) :
    scalarDot (ketOne b) (ketOne v) = symplecticTop (innerH b v) ∧
    scalarDot (ketOne b) (ketTwo v) = -conj (symplecticBottom (innerH b v)) ∧
    scalarDot (ketTwo b) (ketOne v) = symplecticBottom (innerH b v) ∧
    scalarDot (ketTwo b) (ketTwo v) = conj (symplecticTop (innerH b v)) := by
  obtain ⟨ha, hc⟩ := symplectic_bra b v
  rw [ha, hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp [scalarDot, Fintype.sum_sum_type, ketOne, ketTwo,
    Finset.sum_add_distrib, mul_neg, neg_mul]
  all_goals abel

private theorem bra_kets (b : RayVector) (k : KetIndex) :
    quaternionBraRows b false k = conj (ketOne b k) ∧
      quaternionBraRows b true k = conj (ketTwo b k) := by
  cases k with
  | inl i =>
    change conj (⟨(b i).re, (b i).imI⟩ : ℂ) = _ ∧ -conj (⟨(b i).imJ, (b i).imK⟩ : ℂ) = _
    constructor <;> apply Complex.ext <;> simp [ketOne, ketTwo, symplecticBottom]
  | inr i =>
    change (⟨(b i).imJ, (b i).imK⟩ : ℂ) = _ ∧ (⟨(b i).re, (b i).imI⟩ : ℂ) = _
    constructor <;> apply Complex.ext <;> simp [ketOne, ketTwo, symplecticBottom]

/-- Orthogonality to the two quaternionic constraints puts both physical ket
columns in the kernel of the actual four-row equal-sign bra. -/
theorem equalSign_orthogonal_kets (l n : Bool) (u : ℂ) (v : RayVector)
    (h : ∀ m, innerH (equalSignRay l n m u) v = 0) :
    (equalSignBraMatrix l n u).toEuclideanLin (toLp 2 (ketOne v)) = 0 ∧
    (equalSignBraMatrix l n u).toEuclideanLin (toLp 2 (ketTwo v)) = 0 := by
  have hz (m : Bool) := ket_overlaps (equalSignRay l n m u) v
  simp only [h, map_zero, neg_zero] at hz
  constructor <;> ext r
  all_goals
    rcases r with ⟨m,j⟩
    change (∑ k, equalSignBra l n u (m,j) k * _) = 0
    simp_rw [equalSignBra_from_ray]
    cases j
  · simp_rw [(bra_kets _ _).1]; exact (hz m).1
  · simp_rw [(bra_kets _ _).2]; exact (hz m).2.2.1
  · simp_rw [(bra_kets _ _).1]; exact (hz m).2.1
  · simp_rw [(bra_kets _ _).2]; exact (hz m).2.2.2

/-- Matrix of the second exterior power of the corrected eight-column map.
An ambient minor may be requested in either orientation. -/
def exteriorEntry (W : Matrix KetIndex (Fin 8) ℂ) (i j : KetIndex) (p : Pair8) : ℂ :=
  W i p.1.1 * W j p.1.2 - W i p.1.2 * W j p.1.1

/-- Pushing the recovered minors forward gives the actual ray minor. -/
theorem push_coordinateWedge (W : Matrix KetIndex (Fin 8) ℂ) (v : RayVector)
    (a b : CVec (Fin 8)) (ha : W.toEuclideanLin a = toLp 2 (ketOne v))
    (hb : W.toEuclideanLin b = toLp 2 (ketTwo v)) (i j : KetIndex) :
    (∑ p, exteriorEntry W i j p * coordinateWedge a b p) = rayMinor v i j := by
  have h := minor_contraction (W i) (W j) a b
  change _ = (W.toEuclideanLin a) i * (W.toEuclideanLin b) j -
    (W.toEuclideanLin b) i * (W.toEuclideanLin a) j at h
  simpa only [exteriorEntry, coordinateWedge, ha, hb, PiLp.toLp_apply, rayMinor, mul_comm (ketTwo v i)] using h

/-- The trace row after pullback by the second exterior power of W. -/
def projectedTraceRow (W : Matrix KetIndex (Fin 8) ℂ) (p : Pair8) : ℂ :=
  ∑ i : Fin 6, exteriorEntry W (.inl i) (.inr i) p

/-- The measurement row after pullback by the second exterior power of W. -/
def projectedMeasurementRow (W : Matrix KetIndex (Fin 8) ℂ) (b : RayVector) (p : Pair8) : ℂ :=
  ∑ i, ∑ j, conj (ketOne b i) * conj (ketTwo b j) * exteriorEntry W i j p

theorem projectedTrace_eval (W : Matrix KetIndex (Fin 8) ℂ) (v : RayVector)
    (a b : CVec (Fin 8)) (ha : W.toEuclideanLin a = toLp 2 (ketOne v))
    (hb : W.toEuclideanLin b = toLp 2 (ketTwo v)) :
    (∑ p, projectedTraceRow W p * coordinateWedge a b p) = (rayNormSq v : ℂ) := by
  simp only [projectedTraceRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [push_coordinateWedge W v a b ha hb]
  exact physical_trace v

theorem projectedMeasurement_eval (W : Matrix KetIndex (Fin 8) ℂ) (v m : RayVector)
    (a b : CVec (Fin 8)) (ha : W.toEuclideanLin a = toLp 2 (ketOne v))
    (hb : W.toEuclideanLin b = toLp 2 (ketTwo v)) :
    (∑ p, projectedMeasurementRow W m p * coordinateWedge a b p) =
      Complex.ofReal (Quaternion.normSq (innerH m v)) := by
  calc
    _ = ∑ i, ∑ j, (conj (ketOne m i) * conj (ketTwo m j)) *
        (∑ p, exteriorEntry W i j p * coordinateWedge a b p) := by
      simp only [projectedMeasurementRow, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by simp_rw [push_coordinateWedge W v a b ha hb]; exact measurement_on_ray_minors m v

/-- Pull back sixteen chosen rows of the physical centered measurement matrix.
The factor 6/‖m‖² equals six on coordinate rows and one on unscaled Fourier rows. -/
def projectedSelectedH (measure : Fin 20 → RayVector) (selected : Fin 16 → Fin 20)
    (W : Matrix KetIndex (Fin 8) ℂ) : Matrix (Fin 16) Pair8 ℂ := fun r p =>
  let m := measure (selected r)
  (6 / (rayNormSq m : ℂ)) * projectedMeasurementRow W m p - projectedTraceRow W p

/-- A physically unbiased candidate obeys all selected centered rows. -/
theorem selected_rows_on_coordinateWedge
    (measure : Fin 20 → RayVector) (selected : Fin 16 → Fin 20)
    (W : Matrix KetIndex (Fin 8) ℂ) (v : RayVector) (a b : CVec (Fin 8))
    (ha : W.toEuclideanLin a = toLp 2 (ketOne v))
    (hb : W.toEuclideanLin b = toLp 2 (ketTwo v))
    (hm : ∀ r, rayNormSq (measure (selected r)) ≠ 0)
    (hu : ∀ r, Unbiased (measure (selected r)) v) :
    (projectedSelectedH measure selected W).toEuclideanLin (coordinateWedge a b) = 0 := by
  ext r
  let m := measure (selected r)
  change (∑ p, ((6 / (rayNormSq m : ℂ)) * projectedMeasurementRow W m p -
    projectedTraceRow W p) * coordinateWedge a b p) = 0
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [projectedTrace_eval W v a b ha hb, projectedMeasurement_eval W v m a b ha hb]
  have hu' : (Quaternion.normSq (innerH m v) : ℝ) = 1 / 6 * rayNormSq m * rayNormSq v := hu r
  have hn : (rayNormSq m : ℂ) ≠ 0 := by exact_mod_cast hm r
  rw [hu']
  push_cast
  field_simp
  ring

/-- Every normalized candidate orthogonal to the equal-sign rays and unbiased
to the selected physical measurements yields a twelve-component cubic coordinate.
For this task the comparison class is all candidates with the displayed two
corrected bases; the cost is the Euclidean norm of the recovered coordinate. -/
theorem physical_kernel_coordinates
    (l n : Bool) (u : ℂ) (v : RayVector) (hv : Normalized v)
    (horth : ∀ m, innerH (equalSignRay l n m u) v = 0)
    (measure : Fin 20 → RayVector) (selected : Fin 16 → Fin 20)
    (hm : ∀ r, rayNormSq (measure (selected r)) ≠ 0)
    (hu : ∀ r, Unbiased (measure (selected r)) v)
    (W : Matrix KetIndex (Fin 8) ℂ) (V : Matrix Pair8 (Fin 12) ℂ)
    {sW sV : ℝ} (hsW : 0 < sW) (hsV : 0 < sV)
    (hA : Function.Surjective (equalSignBraMatrix l n u).toEuclideanLin)
    (hAW : ∀ x, (equalSignBraMatrix l n u).toEuclideanLin (W.toEuclideanLin x) = 0)
    (hW : ∀ x, sW * ‖x‖ ≤ ‖W.toEuclideanLin x‖)
    (hH : Function.Surjective (projectedSelectedH measure selected W).toEuclideanLin)
    (hHV : ∀ x, (projectedSelectedH measure selected W).toEuclideanLin (V.toEuclideanLin x) = 0)
    (hV : ∀ x, sV * ‖x‖ ≤ ‖V.toEuclideanLin x‖) :
    ∃ (a b : CVec (Fin 8)) (z : CVec (Fin 12)),
      W.toEuclideanLin a = toLp 2 (ketOne v) ∧ W.toEuclideanLin b = toLp 2 (ketTwo v) ∧
      V.toEuclideanLin z = coordinateWedge a b ∧ ‖z‖ ≤ 1 / (sW ^ 2 * sV) := by
  let A := (equalSignBraMatrix l n u).toEuclideanLin
  let H := (projectedSelectedH measure selected W).toEuclideanLin
  have hwRange := corrected_basis_range_eq_ker A W.toEuclideanLin hsW hA hAW hW (by simp)
  have hcard : Fintype.card Pair8 = 28 := by decide
  have hvRange := corrected_basis_range_eq_ker H V.toEuclideanLin hsV hH hHV hV (by simp [hcard])
  obtain ⟨hk₁, hk₂⟩ := equalSign_orthogonal_kets l n u v horth
  obtain ⟨hn₁, hn₂⟩ := normalized_ket_norms v hv
  have hpre (x : CVec KetIndex) (hx : A x = 0) : ∃ a, W.toEuclideanLin a = x := by
    change x ∈ LinearMap.range W.toEuclideanLin
    rw [hwRange]
    exact hx
  obtain ⟨a, ha⟩ := hpre _ hk₁
  obtain ⟨b, hb⟩ := hpre _ hk₂
  have hP : coordinateWedge a b ∈ LinearMap.range V.toEuclideanLin := by
    rw [hvRange]
    exact selected_rows_on_coordinateWedge measure selected W v a b ha hb hm hu
  obtain ⟨z, hz⟩ := hP
  refine ⟨a, b, z, ha, hb, hz, ?_⟩
  have ha' := hW a
  have hb' := hW b
  have hz' := hV z
  rw [ha, hn₁] at ha'
  rw [hb, hn₂] at hb'
  rw [hz] at hz'
  have hab := mul_le_mul ha' hb' (mul_nonneg hsW.le (norm_nonneg b)) (by norm_num)
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hsW) hsV)).2
  calc
    ‖z‖ * (sW ^ 2 * sV) = sW ^ 2 * (sV * ‖z‖) := by ring
    _ ≤ sW ^ 2 * (‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_left (hz'.trans (coordinateWedge_norm_le a b)) (sq_nonneg _)
    _ = sW * ‖a‖ * (sW * ‖b‖) := by ring
    _ ≤ 1 := by simpa using hab

/-- Real embedding of the integer-pair representation of ℤ[√3]. -/
def realQuadratic (x : Mub6.Quaternionic.R) : ℝ := x.1 + x.2 * Real.sqrt 3

/-- Quaternionic embedding of the four exact integer-pair coordinates. -/
def realQuaternion (q : Mub6.Quaternionic.H) : Quaternion ℝ :=
  ⟨realQuadratic q.re, realQuadratic q.ii, realQuadratic q.jj, realQuadratic q.kk⟩

private theorem decode_add (x y : Mub6.Quaternionic.R) :
    realQuadratic (Mub6.Quaternionic.plus x y) = realQuadratic x + realQuadratic y := by
  simp [realQuadratic, Mub6.Quaternionic.plus]; ring

private theorem decode_neg (x : Mub6.Quaternionic.R) :
    realQuadratic (Mub6.Quaternionic.neg x) = - realQuadratic x := by
  simp [realQuadratic, Mub6.Quaternionic.neg]; ring

theorem realQuadratic_times (x y : Mub6.Quaternionic.R) :
    realQuadratic (Mub6.Quaternionic.times x y) = realQuadratic x * realQuadratic y := by
  simp [realQuadratic, Mub6.Quaternionic.times]
  linear_combination -((x.2 : ℝ) * y.2) * Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))

private theorem decode_scalar (x : Int) :
    realQuaternion (Mub6.Quaternionic.scalar x) = ((x : ℝ) : Quaternion ℝ) := by
  ext <;> simp [realQuaternion, realQuadratic, Mub6.Quaternionic.scalar, Mub6.Quaternionic.r]

private theorem decode_qadd (x y : Mub6.Quaternionic.H) :
    realQuaternion (Mub6.Quaternionic.add x y) = realQuaternion x + realQuaternion y := by
  ext <;> simp [Mub6.Quaternionic.add, realQuaternion, decode_add] <;> rfl

private theorem decode_conj (x : Mub6.Quaternionic.H) :
    realQuaternion (Mub6.Quaternionic.conj x) = star (realQuaternion x) := by
  ext <;> first | rw [Quaternion.re_star] | rw [Quaternion.imI_star] | rw [Quaternion.imJ_star] | rw [Quaternion.imK_star]
  all_goals simp [Mub6.Quaternionic.conj, realQuaternion, decode_neg]

private theorem decode_qmul (x y : Mub6.Quaternionic.H) :
    realQuaternion (Mub6.Quaternionic.mul x y) = realQuaternion x * realQuaternion y := by
  ext <;> first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] | rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
  all_goals simp [Mub6.Quaternionic.mul, Mub6.Quaternionic.four, realQuaternion, decode_add,
    decode_neg, realQuadratic_times]
  all_goals ring

theorem realQuaternion_normSq (x : Mub6.Quaternionic.H) :
    realQuadratic (Mub6.Quaternionic.normSq x) = Quaternion.normSq (realQuaternion x) := by
  rw [Quaternion.normSq_def']
  simp [realQuaternion, Mub6.Quaternionic.normSq, Mub6.Quaternionic.four, decode_add,
    realQuadratic_times]
  ring

/-- Exact original Gram table evaluated in ℍ over the reals. -/
theorem original_gram (b d : Fin 4) (c e : Fin 6) :
    realQuaternion (Mub6.Quaternionic.gram Mub6.Quaternionic.entries b c d e) =
      innerH (fun k => realQuaternion (Mub6.Quaternionic.entries b c k))
             (fun k => realQuaternion (Mub6.Quaternionic.entries d e k)) := by
  let f (k : Fin 6) := Mub6.Quaternionic.mul (Mub6.Quaternionic.conj
    (Mub6.Quaternionic.entries b c k)) (Mub6.Quaternionic.entries d e k)
  have fold (xs : List (Fin 6)) (acc : Mub6.Quaternionic.H) :
      realQuaternion (xs.foldl (fun a k => Mub6.Quaternionic.add a (f k)) acc) =
        realQuaternion acc + (xs.map (fun k => realQuaternion (f k))).sum := by
    induction xs generalizing acc with
    | nil => simp
    | cons k xs ih => simp [ih, decode_qadd, add_assoc]
  change realQuaternion ((List.finRange 6).foldl _ (Mub6.Quaternionic.scalar 0)) = _
  rw [fold, decode_scalar]
  simp only [Int.cast_zero, Quaternion.coe_zero, zero_add, innerH, Fin.sum_univ_def, f,
    decode_qmul, decode_conj]

/-- Four consecutive measurement blocks, each retaining five columns. -/
def physicalBasisIndex (r : Fin 20) : Fin 4 := ⟨r.val / 5, by omega⟩

/-- Column in its original six-vector basis. -/
def physicalColumnIndex (r : Fin 20) : Fin 6 := ⟨r.val % 5, by omega⟩

/-- Extra scale used by the integer-pair source for the three Fourier bases. -/
def measurementScale (b : Fin 4) : ℝ := if b.val = 0 then 1 else 2

/-- The five centered columns from each of the four original bases, using their
exact entries in ℤ[√3]. Fourier columns there have an extra factor two, removed
to match the Rust bra of length √6. -/
def physicalMeasurement (r : Fin 20) (i : Fin 6) : Quaternion ℝ :=
  (measurementScale (physicalBasisIndex r))⁻¹ •
    realQuaternion (Mub6.Quaternionic.entries (physicalBasisIndex r) (physicalColumnIndex r) i)

private theorem scaled_product (a b : ℝ) (p q : Quaternion ℝ) :
    (a • p) * (b • q) = (a * b) • (p * q) := by
  calc
    _ = a • (p * (b • q)) := Algebra.smul_mul_assoc a p (b • q)
    _ = a • (b • (p * q)) := congrArg (a • ·) (Algebra.mul_smul_comm b p q)
    _ = _ := smul_smul a b (p * q)

/-- This fixes the two real scaling factors relating every physical overlap to
the original four-basis Gram table. -/
theorem physicalMeasurement_gram (r t : Fin 20) :
    innerH (physicalMeasurement r) (physicalMeasurement t) =
      ((measurementScale (physicalBasisIndex r))⁻¹ * (measurementScale (physicalBasisIndex t))⁻¹) •
      realQuaternion (Mub6.Quaternionic.gram Mub6.Quaternionic.entries
        (physicalBasisIndex r) (physicalColumnIndex r) (physicalBasisIndex t) (physicalColumnIndex t)) := by
  rw [original_gram]
  simp only [innerH, physicalMeasurement, Quaternion.star_smul, scaled_product, Finset.smul_sum]

/-- The four blocks have the normalization used in the centered 20-row operator. -/
theorem physicalMeasurement_normSq (r : Fin 20) :
    rayNormSq (physicalMeasurement r) = if r.val < 5 then 1 else 6 := by
  have h := congrArg (fun z : Quaternion ℝ => z.re) (physicalMeasurement_gram r r)
  rw [innerH_self, Mub6.Quaternionic.within_basis_gram, if_pos rfl, decode_scalar] at h
  have hi : (physicalBasisIndex r).val = 0 ↔ r.val < 5 := by
    change r.val / 5 = 0 ↔ r.val < 5
    omega
  by_cases h0 : r.val < 5
  · simp [measurementScale, Mub6.Quaternionic.lengthSq, hi, h0] at h ⊢
    exact h.trans rfl
  · norm_num [measurementScale, Mub6.Quaternionic.lengthSq, hi, h0, Quaternion.re_smul,
      smul_eq_mul] at h ⊢
    exact h

/-- Coordinate recovery on the actual twenty measurement rows.
The task, comparison class, and Euclidean cost are those of
`physical_kernel_coordinates`, now fixed to the four original bases. -/
theorem measured_kernel_coordinates
    (l n : Bool) (u : ℂ) (v : RayVector) (hv : Normalized v)
    (horth : ∀ m, innerH (equalSignRay l n m u) v = 0)
    (selected : Fin 16 → Fin 20)
    (hu : ∀ r, Unbiased (physicalMeasurement (selected r)) v)
    (W : Matrix KetIndex (Fin 8) ℂ) (V : Matrix Pair8 (Fin 12) ℂ)
    {sW sV : ℝ} (hsW : 0 < sW) (hsV : 0 < sV)
    (hA : Function.Surjective (equalSignBraMatrix l n u).toEuclideanLin)
    (hAW : ∀ x, (equalSignBraMatrix l n u).toEuclideanLin (W.toEuclideanLin x) = 0)
    (hW : ∀ x, sW * ‖x‖ ≤ ‖W.toEuclideanLin x‖)
    (hH : Function.Surjective (projectedSelectedH physicalMeasurement selected W).toEuclideanLin)
    (hHV : ∀ x, (projectedSelectedH physicalMeasurement selected W).toEuclideanLin
      (V.toEuclideanLin x) = 0)
    (hV : ∀ x, sV * ‖x‖ ≤ ‖V.toEuclideanLin x‖) :
    ∃ (a b : CVec (Fin 8)) (z : CVec (Fin 12)),
      W.toEuclideanLin a = toLp 2 (ketOne v) ∧ W.toEuclideanLin b = toLp 2 (ketTwo v) ∧
      V.toEuclideanLin z = coordinateWedge a b ∧ ‖z‖ ≤ 1 / (sW ^ 2 * sV) := by
  apply physical_kernel_coordinates l n u v hv horth physicalMeasurement selected _ hu W V
    hsW hsV hA hAW hW hH hHV hV
  intro r
  rw [physicalMeasurement_normSq]
  split <;> norm_num

#print axioms triangle_sum
#print axioms realQuadratic_times
#print axioms realQuaternion_normSq
#print axioms original_gram
#print axioms physicalMeasurement_gram
#print axioms physicalMeasurement_normSq
#print axioms measured_kernel_coordinates

#print axioms minor_contraction
#print axioms coordinateWedge_norm_le
#print axioms corrected_basis_range_eq_ker
#print axioms normalized_ket_norms
#print axioms equalSign_orthogonal_kets
#print axioms push_coordinateWedge
#print axioms projectedTrace_eval
#print axioms projectedMeasurement_eval
#print axioms selected_rows_on_coordinateWedge
#print axioms physical_kernel_coordinates

end
end MUBFullBridge.QuaternionicBridge
