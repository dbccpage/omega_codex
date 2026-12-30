import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Group

noncomputable section
namespace FormsAsCovers.Powers.Cover
open GaussianFoundations GaussianFoundations.Rules LanglandsGroupTheory.Profiles MeasureTheory Filter Topology Set
open Zeros (URep flowTestFunctions)
open LanglandsGroupTheory (IsBump)

variable {Z : GaussianFoundations.Flow}

structure IsLetter (σ : URep Z) (A : ℝ) (ψ : Z → ℝ) : Prop where
  nonneg : 0 ≤ A
  bump : IsBump ψ
  test : ψ ∈ flowTestFunctions Z
  pos {z} : ψ z ≠ 0 → 0 < Z.pos z
  lipschitz (a u b) : ψ (a * u * b) ≤ ψ (a * b) + A * (|Z.pos u| + far σ u)
  sees {u} : Z.shift u ψ ≤ ψ → Z.pos u = 0 ∧ σ.hom u = 1
  shift_eq {u} : Z.pos u = 0 → σ.hom u = 1 → Z.shift u ψ = ψ

theorem exists_letters (Z : GaussianFoundations.Flow) : ∃ A M, ∀ σ : URep Z, ∃ ψ, IsLetter σ A ψ ∧ mass ψ ≤ M := by
  let φ : ContDiffBump (2 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨A, lip⟩ := (φ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  have top : φ 2 = 1 := φ.one_of_mem_closedBall (by simp [φ])
  have near {t} (h : φ t ≠ 0) : |t - 2| < 2 := φ.support_eq.le h
  have hump : IsBump fun z : Z => φ (Z.pos z) := ⟨fun _ => φ.nonneg, φ.continuous.comp Z.continuous_pos,
    .of_support_subset_isCompact (Z.isCompact_preimage_pos φ.hasCompactSupport) fun _ h => subset_tsupport φ h⟩
  refine ⟨A + 2, mass fun z : Z => φ (Z.pos z), fun σ => ?_⟩
  obtain ⟨B, B1 : 1 ≤ B, le⟩ := exists_far_le σ
  have lo (z) : 0 ≤ far σ z / B := div_nonneg (far_nonneg ..) (by positivity)
  have hi (z) : far σ z / B ≤ 1 := (div_le_one (by positivity)).2 (le z)
  have tint (z) : 0 ≤ 1 - (far σ z / B) ^ 2 := sub_nonneg.2 (pow_le_one₀ (lo z) (hi z))
  have under (z) : φ (Z.pos z) * (1 - (far σ z / B) ^ 2) ≤ φ (Z.pos z) := mul_le_of_le_one_right φ.nonneg (by simp [sq_nonneg])
  have bump : IsBump fun z => φ (Z.pos z) * (1 - (far σ z / B) ^ 2) :=
    ⟨fun z => mul_nonneg φ.nonneg (tint z), hump.continuous.mul (by fun_prop), hump.compact.mul_right⟩
  refine ⟨_, ⟨by positivity, bump, ?_, fun h => by linarith [(abs_lt.1 (near (left_ne_zero_of_mul h))).1], fun a u b => ?_, fun {u} h => ?_,
    fun {u} p e => ?_⟩, integral_mono bump.profile.integrable hump.profile.integrable under⟩
  · convert add_mem ((flowTestFunctions Z).smul_mem (1 - 2 * Fintype.card σ.ι / B ^ 2) (flowTestFunctions.comp_pos φ.contDiff φ.hasCompactSupport))
      ((flowTestFunctions Z).smul_mem (2 / B ^ 2) (Submodule.subset_span ⟨φ, σ, 1, φ.contDiff, φ.hasCompactSupport, rfl⟩)) using 1
    ext z; simp [div_pow, far, sq_norm_sub_one]; ring
  · have x : φ (Z.pos (a * u * b)) ≤ φ (Z.pos (a * b)) + A * |Z.pos u| := by simpa [Z.pos_mul, Real.dist_eq] using lip.le_add_mul (Z.pos (a * u * b)) (Z.pos (a * b))
    have y : far σ (a * b) / B - far σ (a * u * b) / B ≤ far σ u := by
      have := far_mul_le σ (a * u⁻¹ * a⁻¹) (a * u * b)
      rw [far_comm σ _ a⁻¹, inv_mul_cancel_left, far_inv, show a * u⁻¹ * a⁻¹ * (a * u * b) = a * b by group] at this
      grw [← sub_div, this, add_sub_cancel_right]; exact div_le_self (far_nonneg ..) B1
    replace y : 1 - (far σ (a * u * b) / B) ^ 2 ≤ 1 - (far σ (a * b) / B) ^ 2 + 2 * far σ u := by
      linarith [mul_le_mul y (add_le_add (hi (a * b)) (hi (a * u * b))) (add_nonneg (lo _) (lo _)) (far_nonneg ..)]
    have := tint (a * b)
    have := far_nonneg σ u
    have := φ.nonneg (x := Z.pos (a * u * b))
    linear_combination φ (Z.pos (a * u * b)) * y + (1 - (far σ (a * b) / B) ^ 2) * x + 2 * far σ u * φ.le_one (x := Z.pos (a * u * b)) +
      (A : ℝ) * |Z.pos u| * sq_nonneg (far σ (a * b) / B) + mul_nonneg A.coe_nonneg (far_nonneg σ u) + 2 * abs_nonneg (Z.pos u)
  · have l (t) : φ t ≤ φ (t + Z.pos u) * (1 - (far σ u / B) ^ 2) := by simpa [Flow.shift, Z.pos_mul, Z.pos_real] using h (Z.real t * u)
    have all (n : ℕ) : 1 ≤ φ (2 + n * Z.pos u) := by
      induction n with
      | zero => simp [top]
      | succ n ih => rw [Nat.cast_succ, add_one_mul, ← add_assoc]; exact ih.trans ((l _).trans (mul_le_of_le_one_right φ.nonneg (by simp [sq_nonneg])))
    refine ⟨by_contra fun ne => ?_, ?_⟩
    · obtain ⟨n, big⟩ := exists_nat_gt (2 / |Z.pos u|)
      exact ((div_lt_iff₀ (abs_pos.2 ne)).1 big).not_gt (by simpa using near (one_pos.trans_le (all n)).ne')
    · simpa [top, (one_pos.trans_le B1).ne'] using (l 2).trans (mul_le_of_le_one_left (tint u) φ.le_one)
  · ext z; simp [Flow.shift, Z.pos_mul, p, far, σ.unitary, e]

end FormsAsCovers.Powers.Cover
