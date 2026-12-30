import Gln.ForMathlib.Analysis.Normed.Transference
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Tensor.LogBounds
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.Uncrossing.ChordMultigraphsNetwork
later_mathlib

open Finset Filter Real Tensor Classes
open Fintype (card)

namespace PlaneNet

variable {O : Type} [NormedDomain O]

abbrev diagonals : Multiset (Sym2 (Fin 4)) := {s(0, 2)} + {s(1, 3)}

abbrev sides : Fin 2 → Multiset (Sym2 (Fin 4)) := ![{s(0, 1)} + {s(2, 3)}, {s(0, 3)} + {s(1, 2)}]

def thinCycles (n : ℕ) : Set (Multiset (Sym2 (Fin 4))) :=
  (∑ p, · p • sides p) '' {k : Fin 2 → ℕ | ∑ p, k p ≤ n}

theorem ghz_le_edgeIdentityTensorWire_sides : greenbergerHorneZeilinger Bool ≤ edgeIdentityTensorWire O (∑ p, sides p) := by
  let ends (i : Fin 4) := s(i, i + 1)
  have cycle : ∑ p, sides p = ∑ i, {ends i} := by decide
  rw [cycle, edgeIdentityTensorWire_sum_singleton, ghz_eq_classOf]
  refine IsSimulatedBy.classOf_le
    (.of_injective (h := fun b _ => b) (by decide) (by simp) ?_ ?_) <;>
    simp <;> decide

variable (h : ¬HasNonTreeFunctional O)
include h

open scoped Pointwise in
theorem eventually_imagesInHull_thinCycles {C : ℕ} (hC : 0 < C) : ∀ᶠ r : ℕ in atTop, ∀ n ≤ C * r,
    ImagesInHull (C * r : ℕ) (r / 2) (edgeIdentityTensorWire O (n • diagonals), 0)
      ((edgeIdentityTensorWire O ·, 0) '' thinCycles (n + r)) := by
  let cycle := Fintype.linearCombination ℕ fun p => (edgeIdentityTensorWire O (sides p), (1 : ℝ))
  let U := AddMonoidHom.mrange cycle
  have mem_U {a x} : (a, x) ∈ U ↔
      ∃ k : Fin 2 → ℕ, edgeIdentityTensorWire O (∑ p, k p • sides p) = a ∧ (∑ p, k p : ℕ) = x := by
    simp [U, cycle, Fintype.linearCombination_apply, -Multiset.singleton_add]
  have square : (edgeIdentityTensorWire O (∑ p, sides p), 2) ∈ U := mem_U.2 ⟨1, by simp⟩
  have wire_le (p) : boolEdgeWire O 0 p ≤ edgeIdentityTensorWire O (∑ p, sides p) :=
    (push_ghz_le_of_card_le _ le_rfl).trans ghz_le_edgeIdentityTensorWire_sides
  have finite : ∀ a, ∃ x, (a, x) ∈ impliedBounds U :=
    exists_mem_impliedBounds 0 fun p =>
      ⟨2, rel_of_le (q := (edgeIdentityTensorWire O (∑ p, sides p), 2)) (wire_le p) le_rfl square⟩
  have diagonals_le (F : Functional O (Fin 4)) (obeys : U ≤ F.logBounds) :
      F (edgeIdentityTensorWire O diagonals) ≤ exp 1 := by
    have pair (u v u' v') :
        F (edgeIdentityTensorWire O ({s(u, v)} + {s(u', v')})) = exp ((F.dist u v + F.dist u' v') * log 2) := by
      simp [add_mul, exp_add, -Multiset.singleton_add]
    have sides_le (p) : F (edgeIdentityTensorWire O (sides p)) ≤ exp 1 := by
      have mem : (edgeIdentityTensorWire O (sides p), 1) ∈ U := ⟨Pi.single p 1, by simp [cycle]⟩
      simpa only [Functional.mem_logBounds] using obeys mem
    have tree : F.dist 0 2 + F.dist 1 3 ≤ max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) :=
      le_of_not_gt fun lt => h ⟨F, lt⟩
    calc F (edgeIdentityTensorWire O diagonals)
      _ ≤ max (F (edgeIdentityTensorWire O ({s(0, 1)} + {s(2, 3)}))) (F (edgeIdentityTensorWire O ({s(0, 3)} + {s(1, 2)}))) := by
        simp only [pair]
        grw [tree, max_mul_of_nonneg _ _ (by positivity), exp_monotone.map_max]
      _ ≤ exp 1 := max_le (sides_le 0) (sides_le 1)
  let ε := (2 * C : ℝ)⁻¹
  have ε_pos : 0 < ε := by positivity
  have implied : (edgeIdentityTensorWire O diagonals, 1 + ε) ∈ impliedBounds U :=
    mem_impliedBounds_of_forall_lt finite fun F obeys => (diagonals_le F obeys).trans_lt (by simpa)
  have products : ProductsInHull ε {(edgeIdentityTensorWire O diagonals, 1 + ε)} U := implied.productsInHull ε_pos
  filter_upwards [(tendsto_id.const_mul_atTop' hC).eventually products] with r hull n hn
  have loss : ε * (C * r : ℕ) = r / 2 := by simp [ε, field]
  have power : ImagesInHull (C * r : ℕ) (r / 2) (edgeIdentityTensorWire O (n • diagonals), n • (1 + ε)) (n • U) := by
    simpa [← loss] using hull n hn _ (Set.nsmul_mem_nsmul rfl)
  refine power.change_bounds le_rfl ?_
  rintro ⟨a, x⟩ mem (cheap : x ≤ n • (1 + ε) + r / 2)
  obtain ⟨k, rfl, rfl⟩ := mem_U.1 (U.nsmul_subset le_rfl mem)
  have few := calc ((∑ p, k p : ℕ) : ℝ)
    _ ≤ n + ε * n + r / 2 := cheap.trans_eq (by ring)
    _ ≤ n + ε * (C * r : ℕ) + r / 2 := by gcongr
    _ = n + r := by rw [loss, add_assoc, add_halves]
  have thin : ∑ p, k p • sides p ∈ thinCycles (n + r) := ⟨k, mod_cast few, rfl⟩
  exact ⟨0, by positivity, Set.mem_image_of_mem _ thin⟩

theorem eventually_exists_thinCycles {C : ℕ} (hC : 0 < C) : ∀ᶠ r in atTop, ∀ n ≤ C * r,
    ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ}, IsNetwork (n • diagonals) U →
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _), card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
          ∀ y : (Fin 4 → A) → ℤ, ∑ x, |y x| ≤ 2 ^ (C * r) → (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := by
  filter_upwards [eventually_gt_atTop 0, eventually_imagesInHull_thinCycles h hC]
    with r pos forces n hn A _ U
  rintro ⟨test, rfl⟩
  obtain ⟨ι, _, q, R, few, mem, image, vanishes⟩ := ImagesInHull.iff_forall_eq_zero.1
    (forces n hn) id _ _ ((mem_images_edgeIdentityTensorWire (sum_endsOf _)).2 ⟨test, rfl⟩)
  choose m thin same using mem
  obtain rfl := funext same
  choose tests value_eq using fun i => (mem_images_edgeIdentityTensorWire (sum_endsOf _)).1 (image i)
  let Y (i) := acceptedCount (endsOf (m i)) (tests i)
  refine ⟨ι, inferInstance, Y, ?few, fun i => ⟨m i, thin i, tests i, rfl⟩,
    fun y short orthogonal => ?short⟩
  case few =>
    have lt : exp (r * 2⁻¹) < exp (r * log 2) := by
      gcongr
      linarith [log_two_gt_d9]
    rw [exp_nat_mul (log 2), exp_log two_pos] at lt
    exact_mod_cast few.trans_lt lt
  case short =>
    have entry (x) : ‖(y x : O)‖ ≤ |y x| := by
      grw [← zsmul_one, norm_zsmul_le, norm_one, mul_one, Int.norm_eq_abs, Int.cast_abs]
    have form : LogMassLE ((↑) ∘ y : _ → O) (C * r : ℕ) :=
      calc ∑ x, ‖(y x : O)‖ ≤ 2 ^ (C * r) := by grw [entry]; exact_mod_cast short
        _ ≤ _ := by grw [← exp_one_pow, ← add_one_le_exp, one_add_one_eq_two]
    have value (R : _ → ℤ) : (↑) ∘ y ⬝ᵥ (↑) ∘ R = ((y ⬝ᵥ R : ℤ) : O) := by simp [dotProduct]
    have kills (i) : (↑) ∘ y ⬝ᵥ R i = 0 := by simpa [orthogonal, ← value_eq] using value (Y i)
    simpa [value] using vanishes _ form fun i _ => kills i

def HasThinApproximation (n r k Q : ℕ) : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] {U : (Fin 4 → A) → ℤ},
    IsNetwork (n • diagonals) U → card (Fin 4 → A) ≤ 2 ^ k → ∀ μ : ℤ,
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _) (μ' : ι → ℤ) (X Z : _ → ℤ), card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
          (∀ x, |X x| ≤ 2 ^ (4 * k + 2 * n + 3 * r + 3)) ∧ μ • U = X + ∑ i, μ' i • Y i + Q • Z

theorem eventually_hasThinApproximation {C : ℕ} (hC : 0 < C) : ∀ᶠ r in atTop, ∀ n ≤ C * r,
    ∀ k b : ℕ, k + b ≤ C * r → HasThinApproximation n r k (2 ^ b) := by
  filter_upwards [eventually_exists_thinCycles h hC]
    with r cycles n hn k b bits A _ _ U network inputs μ
  let I := Fin 4 → A
  obtain ⟨ι, _, Y, few, thin, orthogonal⟩ := cycles n hn network
  have relations (y : I → ℤ) (hy : ∀ x, |y x| ≤ (2 ^ b : ℕ)) (zero : ∀ i, y ⬝ᵥ Y i = 0) :
      y ⬝ᵥ μ • U = 0 := by
    have short := calc ∑ x, |y x|
      _ ≤ (card I * 2 ^ b : ℕ) := by grw [hy]; simp
      _ ≤ (2 ^ (C * r) : ℕ) := by grw [inputs, ← pow_add, bits]
    rw [dotProduct_smul, orthogonal y (mod_cast short) zero, smul_zero]
  obtain ⟨μ', Z, small⟩ := exists_abs_sub_le_of_orthogonal b.two_pow_pos relations
  have value (i x) : |Y i x| ≤ 2 ^ (2 * (n + r)) := by
    obtain ⟨_, ⟨κ, le, rfl⟩, network⟩ := thin i
    exact (network.abs_le x).trans (pow_le_pow_right₀ one_le_two (by simp at le ⊢; omega))
  let X (x) := μ * U x - (∑ i, μ' i * Y i x + Z x * (2 ^ b : ℕ))
  have error (x) := calc |X x|
    _ ≤ 4 * card I ^ 4 + ∑ i, |Y i x| := small x
    _ ≤ 4 * (2 ^ k) ^ 4 + 2 ^ r * 2 ^ (2 * (n + r)) := by
      grw [value, sum_const, card_univ, nsmul_eq_mul, inputs, few]
      simp
    _ = 2 ^ (4 * k + 2) + 2 ^ (2 * n + 3 * r) := by ring
    _ ≤ 2 ^ (4 * k + 2 * n + 3 * r + 3) := by
      rw [pow_succ _ (_ + 3 * r + 2), mul_two]
      gcongr 2 ^ ?_ + 2 ^ ?_ <;> omega
  exact ⟨ι, inferInstance, Y, μ', X, Z, few, thin, error, funext fun x => by simp [X]; ring⟩

end PlaneNet
