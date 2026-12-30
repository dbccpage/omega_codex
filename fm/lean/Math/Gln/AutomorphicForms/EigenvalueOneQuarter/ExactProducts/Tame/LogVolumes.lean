import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.Defs

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K V ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {L : V → Loc K}

omit [NumberField K] in
theorem Loc.val_read (L : Loc K) (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) : val (lat L.hf (L.read w)) =
    L.f (w.rows.map L.σ) ((L.c : ℝ≥0) • w.label) - L.f (w.eqn.map L.σ) ((L.c : ℝ≥0) • w.label) := by
  rw [val_lat, fromRows_map]
  rfl

private theorem size_le (v : Matrix ρ κ (𝓞 K)) : size v ≤ v.hadamardSize :=
  Finset.sum_le_sum fun j _ => by
    obtain zero | pos := (v.rowNorm_nonneg j).eq_or_lt
    · simp [← zero]
    · exact Real.log_le_log pos (by linarith)

theorem Family.Tame.near_val {X : Family K} (tame : X.Tame) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (P : Finset (HeightOneSpectrum (𝓞 K))) {ι : Type} [Fintype ι] {C : ℝ} {r : ι → ℝ}
      {A : X.thin.place.Sub ι} {B : ∀ 𝔭, (X.convex 𝔭).place.Sub ι}, X.tup A B ∈ Near X.locs C r →
        ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (val A - val (B 𝔭)) ∈
          Set.Icc (-(C₀ * C)) (C₀ * C + ∑ i, Real.log (r i + 1)) := by
  obtain ⟨C₁, bound⟩ := tame
  refine ⟨max C₁ 1, le_max_of_le_right zero_le_one, fun P ι _ C r A B mem => ?_⟩
  let D (T : LatticeTuple X.locs ι) : ℝ := ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (val (T none) - val (T (some 𝔭)))
  have continuous : Continuous D := continuous_finsetSum _ fun 𝔭 _ => continuous_const.mul
    ((continuous_val.comp (continuous_apply none)).sub
      (continuous_val.comp (continuous_apply (some 𝔭))))
  refine closure_minimal (t := D ⁻¹' _) ?_ (isClosed_Icc.preimage continuous) mem
  rintro T ⟨w, hC, hr, eq⟩
  have nonneg {ρ : Type} [Fintype ρ] {v : Matrix ρ w.Var (𝓞 K)} (hv : v.mulVec.Surjective) :
      0 ≤ X.defect P v w.label := Finset.sum_nonneg fun 𝔭 _ =>
    mul_nonneg 𝔭.normalizedLogNorm_pos.le (sub_nonneg.2 (X.le 𝔭 hv _))
  have value : D T = X.defect P w.rows w.label - X.defect P w.eqn w.label := by
    simp only [D, Family.defect, defectOf, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun 𝔭 _ => ?_
    have h₀ : val (T none) = X.J (w.rows.mapAlgebraMap K) w.label -
        X.J (w.eqn.mapAlgebraMap K) w.label := by
      rw [eq none]
      simpa using (X.degreeAtScale 0).val_read w
    have h₁ : val (T (some 𝔭)) = X.Δ 𝔭 (w.rows.mapAlgebraMap _) w.label -
        X.Δ 𝔭 (w.eqn.mapAlgebraMap _) w.label := by
      rw [eq (some 𝔭)]
      simpa using (X.locAt 𝔭).val_read w
    rw [h₀, h₁]
    ring
  have split : w.rows.hadamardSize = w.eqn.hadamardSize + w.out.hadamardSize := by
    simp [hadamardSize, rowNorm]
  have costs : w.eqn.hadamardSize + C₁ * card w.Var ≤ max C₁ 1 * C := by
    have h₁ : C₁ * card w.Var ≤ max C₁ 1 * card w.Var :=
      mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)
    have h₂ : 1 * w.eqn.hadamardSize ≤ max C₁ 1 * w.eqn.hadamardSize :=
      mul_le_mul_of_nonneg_right (le_max_right ..) w.eqn.hadamardSize_nonneg
    have h₃ : max C₁ 1 * cost w ≤ max C₁ 1 * C :=
      mul_le_mul_of_nonneg_left hC (le_max_of_le_right zero_le_one)
    rw [cost, mul_add] at h₃
    linarith
  have rows := PositivePrimitiveFormula.surjective_rows (w := w)
  have eqn := PositivePrimitiveFormula.surjective_eqn (w := w)
  rw [Set.mem_preimage, value]
  constructor <;> linarith [nonneg rows, nonneg eqn, bound P rows w.label, bound P eqn w.label,
    size_le w.rows, size_le w.eqn, hadamardSize_le hr]

theorem Family.near_val_scale (X : Family K) {C : ℝ} {r : ι → ℝ} {A : ℕ → X.thin.place.Sub ι}
    (hA : A ∈ Near X.degreeAtScale C r) (n : ℕ) : val (A n) = (n + 1) * val (A 0) := by
  refine closure_minimal (t := {T : LatticeTuple X.degreeAtScale ι | val (T n) = (n + 1) * val (T 0)}) ?_
    (isClosed_eq (continuous_val.comp (continuous_apply n))
      (continuous_const.mul (continuous_val.comp (continuous_apply 0)))) hA
  rintro T ⟨w, -, -, eq⟩
  have value (m : ℕ) : val (T m) = (m + 1) * (X.J (w.rows.mapAlgebraMap K) w.label -
      X.J (w.eqn.mapAlgebraMap K) w.label) := by
    have pos : ((m + 1 : ℕ) : ℝ≥0) > 0 := by positivity
    have rows := X.thin.homogeneous (Matrix.mulVec_surjective_map (algebraMap (𝓞 K) K)
      (PositivePrimitiveFormula.surjective_rows (w := w))) _ pos w.label
    have eqn := X.thin.homogeneous (Matrix.mulVec_surjective_map (algebraMap (𝓞 K) K)
      (PositivePrimitiveFormula.surjective_eqn (w := w))) _ pos w.label
    rw [eq m]
    refine ((X.degreeAtScale m).val_read w).trans ((congrArg₂ (· - ·) rows eqn).trans ?_)
    simp [mul_sub]
  rw [Set.mem_setOf_eq, value n, value 0]
  simp

end ExactProducts
