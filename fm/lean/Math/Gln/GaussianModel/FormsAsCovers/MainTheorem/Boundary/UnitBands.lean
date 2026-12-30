import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.GenericPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.BoundedUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.BaseMajorant
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.StrictTransforms

namespace FormsAsCovers.Summit.Boundary
open Grand Grand.Limit Real Set NumberField FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders
open scoped ContDiff SchwartzMap
open FormsAsCovers.Infinity FormsAsCovers.Infinity.Pole

attribute [local instance] HasField.neZero

variable {n : ℕ} {P : Type} [Divisors P] {ψ : ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] {c : P → Chain n} (two : n = 2)
  (k : IsChains c) (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ) (nn : 0 ≤ ψ)
include two k smooth compact nn

theorem exists_fills : ∃ H M, Hecke.Fills c univ H ∧ ∀ p, IsOrder (c p) ψ M (H p) := by
  obtain ⟨l₁, C, sup⟩ := k.exists_sup
  obtain ⟨l₂, net⟩ := Hecke.exists_finite k
  obtain ⟨l, first, second⟩ := exists_ge_ge l₁ l₂
  obtain ⟨T, loc⟩ := Pole.exists_local two
  obtain ⟨A, A0, loc⟩ := loc (l + 8) (by simp)
  obtain ⟨B, B0, sum⟩ := exists_sum_le n
  obtain ⟨D, D0, act⟩ := Test.gauge_act_le (E := ℝ) (squareFrame n) (l + 8)
  obtain ⟨M, d⟩ := exists_decays smooth compact (2 * (l + 8) + 1)
  have M0 := d.nonneg
  have empty := HasShape.sum (T := T) (l := l + 8) (I := Empty) (M := 0) (w := 0) (φ := 0) (θ := 0) (B := A * M * (B + 1)) ∅ nofun (by simp; positivity)
  let S := {φ : Exponent n | ∃ θ, HasShape T (l + 8) (A * M * (B + 1)) φ θ ∧ ∀ σ O, θ σ O ≤ ψ σ}
  have small {j} (le : j ≤ l) : ∀ φ ∈ S, φ.gauge j ≤ D * (A * M * (B + 1) + 1) := fun φ ⟨_, ⟨⟨a, b⟩, _⟩, _⟩ => by
    have := act ((squareFrame n)⁻¹ • φ.val)
    rw [smul_inv_smul] at this
    refine (φ.val.gauge_mono (le.trans (l.le_add_right 8))).trans (this.trans ?_)
    grw [Test.gauge, Nat.dvd_one.1 a, b]; simp; linarith
  obtain ⟨H, -, -, lub⟩ := sup _ (by positivity) S ⟨_, empty, fun σ _ => nn σ⟩ (small first)
  obtain ⟨C, net⟩ := net (D * (A * M * (B + 1) + 1)) (by positivity)
  obtain ⟨size, net⟩ := net S (small second)
  choose φ θ shape eq far le using loc M ψ d nn
  refine ⟨H, A * M * (B + 1), ⟨C, fun ε ε0 => ?_⟩, fun p => ⟨fun z => ?_, fun q => ?_⟩⟩
  · obtain ⟨t, net⟩ := net _ (half_pos ε0)
    refine ⟨t.map (.subtype _), Finset.forall_mem_map.2 fun φ _ => ⟨size _ φ.2, fun p _ => (lub p).1 ⟨φ, φ.2, rfl⟩⟩, fun p _ => ?_⟩
    obtain ⟨_, ⟨φ, m, rfl⟩, near, -⟩ := (lub p).exists_between_sub_self (mul_pos (half_pos ε0) (Divisors.majorant_pos p))
    obtain ⟨χ, m, l⟩ := net φ m
    exact ⟨χ, Finset.mem_map_of_mem _ m, by linarith only [near, l p]⟩
  swap
  · have pole {M φ θ} (h : HasShape T (l + 8) M φ θ) := abs_le.1 (show |(c p).val φ - depth (c p) * θ (spot (c p)) (T (c p))| ≤ M * ((c p).z + (c p).mirror.z) by
      simpa only [q.2.choose_spec.z_pos.ne', ite_false] using (h.order q.1).2 q)
    have one := HasShape.sum (I := Unit) (w := 1) (B := A * M * (B + 1)) .univ (fun _ => shape (spot (c p)) (T (c p))) (by
      simp only [Finset.univ_unique, Pi.one_apply, abs_one, one_mul, Finset.sum_singleton]; gcongr; exact le_add_of_nonneg_of_le B0 (by simp))
    simp only [Finset.univ_unique, Pi.one_apply, one_smul, one_mul, Finset.sum_singleton] at one
    have lower := (lub p).1 ⟨_, ⟨_, one, fun σ O => (le ..).trans (by split_ifs; exacts [le_rfl, nn σ])⟩, rfl⟩
    refine abs_le.2 ⟨by linarith [eq .. ▸ (pole one).1], sub_le_iff_le_add.2 ((lub p).2 (forall_mem_image.2 fun φ ⟨θ, s, le⟩ => ?_))⟩
    linarith [(pole s).2, mul_le_mul_of_nonneg_left (le (spot (c p)) (T (c p))) (depth_nonneg (c p))]
  have f := k.fixed p
  have series {M φ θ} (h : HasShape T (l + 8) M φ θ) : HasSum (fun σ => graph (c p) σ * θ σ (angle (square (c p)) σ)) ((c p).val φ) := by
    simpa only [z.1, ite_true] using (h.order f).1 z
  have S : HasSum _ (band (c p) ψ) := (summable_graph f (C := M) fun σ => (d.abs_le σ).trans (by
    gcongr; push_cast; nlinarith [abs_nonneg σ, neg_abs_le σ, l.cast_nonneg (α := ℝ)])).hasSum
  convert S
  refine le_antisymm ((lub p).2 (forall_mem_image.2 fun φ ⟨θ, s, le⟩ => hasSum_le (fun _ => mul_le_mul_of_nonneg_left (le ..) (graph_nonneg ..)) (series s) S))
    (hasSum_le_of_sum_le ((hasSum_subtype_iff_of_support_subset (s := {σ | graph (c p) σ ≠ 0}) (Function.support_mul_subset_left ..)).2 S) fun s => ?_)
  refine (lub p).1 ⟨_, ⟨_, .sum s (w := 1) (fun h => shape h (angle (square (c p)) h)) ?_, fun σ O => ?_⟩, ?_⟩ <;> simp only [Pi.one_apply, abs_one, one_mul, one_smul]
  · rw [← Finset.mul_sum]; gcongr; exact (sum _ f s).trans (by simp)
  · refine (Finset.sum_le_sum fun h _ => le ..).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (nn σ) (mod_cast Finset.card_le_one.2 fun a i b j => Subtype.ext (graph_apart f a.2 b.2 (by
      linarith [(Finset.mem_filter.1 i).2, (Finset.mem_filter.1 j).2, abs_sub_le a.1 σ b, abs_sub_comm σ a])))
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ => ((series (shape ..)).unique (hasSum_single h.1 fun σ ne => mul_eq_zero.2 (or_iff_not_imp_left.2 fun o => ?_))).trans (by rw [eq]; rfl)
  exact far _ _ _ _ (nested f o h.2) (le_of_not_gt fun l => ne (graph_apart f o h.2 (by linarith)))

theorem exists_approach {N d M₁ V} (h : FormsAsCovers.Infinity.True.Base.IsStrict c ψ N d M₁ V) (legs : ∀ p, 0 < V p → IsFinite (c p) ∨ IsQuaternion (c p)) (o : ℕ) :
    ∃ M, Exact.IsBase o c 0 M ∧ 0 ≤ M ∧ ∃ S : Set (Exponent n), S.Countable ∧
      Approach ((fun φ p => (c p).val φ) '' S) V (fun p => (c p).z + (c p).mirror.z + ((c p).zp N + (c p).zp d)) M := by
  obtain ⟨Q, _, O, ρ, c', _, -, k', -, same, off, base⟩ := Exact.exists_base k (zero_mem _) o
  obtain ⟨H, A, ⟨_, fills⟩, order⟩ := exists_fills two k' smooth compact nn
  obtain ⟨B, B0, pole⟩ := h.pole
  obtain ⟨K, large⟩ := exists_nat_ge (|A| + |M₁| + B + 1)
  choose s below near using fun j : ℕ => fills (1 / (j + 1)) (by positivity)
  have pos : 0 ≤ True.pull O ρ (majorant (P := Q)) := indicator_nonneg fun _ _ => (Divisors.majorant_pos _).le
  refine ⟨_, base _ Divisors.majorant_mem, pos, ⋃ j, ((4⁻¹ : ℝ) • ·) '' (s j : Set (Exponent n)), countable_iUnion fun j => (s j).countable_toSet.image _, fun ε ε0 => ?_⟩
  obtain ⟨j, small⟩ := exists_nat_one_div_lt ε0
  refine ⟨K, _, image_mono (subset_iUnion _ j), ((s j).finite_toSet.image _).image _, fun p l => ?_⟩
  have z := (c p).z_nonneg; have z' := (c p).mirror.z_nonneg
  have w : 0 ≤ (c p).zp N + (c p).zp d := add_nonneg (le_max_right ..) (le_max_right ..)
  replace order := (same p).1 ▸ order (ρ p)
  have close : |H (ρ p) - 4 * V p| ≤ K * ((c p).z + (c p).mirror.z + ((c p).zp N + (c p).zp d)) := by
    grw [← large]
    obtain f | q := legs p l
    · rw [(order.1 f).unique (h.hasSum f), add_sub_cancel_left, abs_of_nonneg w]
      exact (le_add_of_nonneg_left (add_nonneg z z')).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))
    have a := abs_le.1 ((order.mono (le_abs_self A)).2 q)
    have b := abs_le.1 (show |M₁ * (c p).z| ≤ |M₁| * ((c p).z + (c p).mirror.z) by rw [abs_mul, abs_of_nonneg z]; gcongr; linarith only [z'])
    grw [← w]
    exact abs_le.2 ⟨by linarith only [a.1, b.1, (pole p q).1, z, z', mul_nonneg B0 (add_nonneg z z')], by linarith only [a.2, b.2, (pole p q).2, z, z']⟩
  have W0 := (abs_nonneg _).trans close
  have linear (φ : Exponent n) : (c p).val ((4⁻¹ : ℝ) • φ) = 4⁻¹ * (c p).val φ := by simp
  simp only [forall_mem_image, exists_mem_image, linear]
  refine ⟨fun φ m => by linarith only [(same p).1 ▸ (below j φ m).2 (ρ p) trivial, (abs_le.1 close).2, W0], ?_⟩
  obtain ⟨φ, m, le⟩ := near j (ρ p) trivial
  have : H (ρ p) ≤ (c p).val φ + ε * True.pull O ρ majorant p := by
    have := Divisors.majorant_pos (ρ p)
    by_cases o : p ∈ O
    · grw [le, (same p).1, small, True.pull, indicator_of_mem o]; rfl
    have zero (φ) : (c p).val φ = 0 := (off p o).2 _
    rw [zero, zero_add]
    refine le_trans (ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (majorant (ρ p))) fun j => ?_) ((zero_mul _).trans_le (mul_nonneg ε0.le (pos p)))
    obtain ⟨φ, -, le⟩ := near j (ρ p) trivial
    rwa [(same p).1, zero, zero_add] at le
  exact ⟨φ, m, by linarith only [this, (abs_le.1 close).1, W0, mul_nonneg ε0.le (pos p)]⟩

theorem exists_pencils {N d M₁} {V : P → ℝ} (h : FormsAsCovers.Infinity.True.Base.IsStrict c ψ N d M₁ ((2 : ℝ) • V)) (legs : ∀ p, 0 < V p → IsFinite (c p) ∨ IsQuaternion (c p))
    (o : ℕ) : ∃ M, Exact.IsBase o c 0 M ∧ 0 ≤ M ∧ ∃ A : Set (Exponent n), A.Countable ∧
      ∀ ⦃Q : Type⦄ [Divisors Q] ⦃e⦄ ⦃X : Summit.Model Q e⦄ (S : Scale X) (ρ : Q → P) ⦃f v T Z W : Q → ℝ⦄ ⦃l : List (Q → ℝ)⦄ ⦃K : ℕ⦄,
        (∀ φ ∈ A, ∃ j : ℕ, letI y := (fun q => (c (ρ q)).val φ) - (j : ℝ)⁻¹ • v; X.IsAxis f y T Z ∧ y ∈ S.base) → X.Covers (Z + T) S.B → f ∈ S.base →
        (∀ υ ∈ l, υ ∈ X.charted ∧ υ ∈ S.base) → 0 ≤ T → 1 ≤ K → T ≤ K • (l.map abs).sum → (l.map abs).sum ≤ K • T →
        (∀ q, letI x := c (ρ q); |v q| ≤ W q ∧ x.z + x.mirror.z + (x.zp N + x.zp d) ≤ 2 * W q) →
        Approach {y ∈ S.base | ∃ A, S.IsSlow A f ∧ ∃ x > (0 : ℝ), (convex Q).Dominates (x • A) (y - Layers.ends l)⁺ ∧ ∀ υ ∈ l, (convex Q).Dominates (x • A) υ⁺}
          (V ∘ ρ) W (M ∘ ρ) := by
  obtain ⟨M, base, pos, A, count, near⟩ := exists_approach two k smooth compact nn h (fun p l => legs p (pos_of_mul_pos_right l zero_le_two)) o
  refine ⟨M, base, pos, _, count.image ((2⁻¹ : ℝ) • ·), fun Q _ e X S ρ f v T Z W l K axis cover mf lines T0 one lo hi le => ?_⟩
  rw [← inv_smul_smul₀ (two_ne_zero' ℝ) (V ∘ ρ)]
  refine (near.pull ρ).near (j := 1) (by simp) (fun q => (abs_nonneg _).trans (le q).1) (fun q => by dsimp; push_cast; linarith only [(le q).2]) ?_
  rintro _ ⟨_, ⟨φ, m, rfl⟩, rfl⟩
  obtain ⟨j, axis, mem⟩ := axis _ ⟨φ, m, rfl⟩
  exact ⟨_, ⟨mem, S.exists_slow axis cover mf mem lines T0 one lo hi⟩, fun q => by
    simpa using (mul_le_of_le_one_left (abs_nonneg _) (j.cast_inv_le_one (α := ℝ))).trans (le q).1⟩

end FormsAsCovers.Summit.Boundary
