import Gln.GaussianModel.Arakelov.Digits.DigitsInRingsCost
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finsupp.PWO

noncomputable section
namespace Arakelov
open Finset MvPolynomial Filter
variable {R I σ : Type} [CommRing R] {u : I → ℕ}

theorem HasGeneratedWeightLeCost.monomial {S : Set (MvPolynomial σ R)} (h : ∀ s, X s ∈ S) (m : σ →₀ ℕ) : HasGeneratedWeightLeCost S (monomial m 1) (2 ^ m.degree) := by
  rw [monic_monomial_eq, Finsupp.degree_apply, ← prod_pow_eq_pow_sum]
  exact .prod fun s _ => (mem (h s)).pow _

theorem Digits.monomial [Finite σ] {m : I → σ →₀ ℕ} {c : I → R} (l : Short u (m · |>.degree)) (h : Digits u c) : Digits u fun i => monomial (m i) (c i) :=
  ((h.map C).mul (cost_digits_of_hasFewDigits (Set.finite_range X) (l.pow 2) fun _ => .monomial Set.mem_range_self _)).congr fun _ => by simp [C_mul_monomial]

inductive Terms (T : Set R) : MvPolynomial σ R → ℕ → Prop
  | term {c n} (m : σ →₀ ℕ) : HasGeneratedWeightLeCost T c n → 0 < n → Terms T (monomial m c) (n * 2 ^ m.degree)
  | zero (n) : Terms T 0 n
  | add {f g m n} : Terms T f m → Terms T g n → Terms T (f + g) (m + n)

namespace Terms
variable {T : Set R} {f g : MvPolynomial σ R} {m n : ℕ}

theorem le (h : Terms T f m) (l : m ≤ n) : Terms T f n := by simpa [l] using h.add (zero (n - m))

theorem mul (h : Terms T f m) (k : Terms T g n) : Terms T (f * g) (m * n) := by
  induction h with
  | zero => simpa using zero _
  | add _ _ a b => simpa only [add_mul] using a.add b
  | term p h l => induction k with
    | zero => simpa using zero _
    | add _ _ a b => simpa only [mul_add] using a.add b
    | term q k l' => rw [monomial_mul_monomial, mul_mul_mul_comm, ← pow_add, ← map_add]; exact term _ (h.mul k) (by positivity)

theorem spec (h : Terms T f n) : (∀ m, HasGeneratedWeightLeCost T (f.coeff m) n) ∧ ∑ m ∈ f.support, 2 ^ m.degree ≤ n := by
  classical
  induction h with
  | zero => simpa using HasGeneratedWeightLeCost.zero.le (by simp)
  | add _ _ a b =>
    exact ⟨fun m => by simpa using (a.1 m).add (b.1 m), (sum_le_sum_of_subset support_add).trans ((Nat.le_add_right ..).trans (sum_union_inter.trans_le (add_le_add a.2 b.2)))⟩
  | term p h l =>
    refine ⟨fun m => ?_, (sum_le_sum_of_subset support_monomial_subset).trans (by simpa)⟩
    rw [coeff_monomial]; split
    exacts [h.le (Nat.le_mul_of_pos_right _ (by simp)), HasGeneratedWeightLeCost.zero.le (by simp)]

end Terms

theorem Digits.terms {f : I → MvPolynomial σ R} (h : Digits u f) : ∃ (T : Set R) (n : _), T.Finite ∧ HasFewDigits u n ∧ ∀ i, Terms T (f i) (n i) := by
  obtain ⟨S, n, fin, few, h⟩ := h.cost
  let T := ⋃ g ∈ S, (g.coeffs : Set R)
  have (g) (m : g ∈ S) : ∀ᶠ c in atTop, Terms T g (2 ^ (c + 1)) := by
    obtain ⟨n, h⟩ : ∃ n, Terms T g n := g.as_sum ▸ sum_induction _ (∃ n, Terms T · n) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) ⟨0, .zero _⟩
      fun p z => ⟨_, .term p (.mem (Set.mem_biUnion m (coeff_mem_coeffs _ (mem_support_iff.1 z)))) two_pos⟩
    exact (eventually_ge_atTop n).mono fun c l => h.le ((l.trans c.le_succ).trans Nat.lt_two_pow_self.le)
  obtain ⟨c, l⟩ := (fin.eventually_all.2 this).exists
  refine ⟨T, _, fin.biUnion (by simp), few.pow (c + 1), fun i => ?_⟩
  have := h i
  generalize f i = f, n i = n at this
  induction this with
  | zero => exact .zero _
  | one => simpa using Terms.term (T := T) (0 : σ →₀ ℕ) .one one_pos
  | mem m => exact l _ m
  | neg _ a => simpa using a.mul (.term 0 HasGeneratedWeightLeCost.one.neg one_pos)
  | add _ _ a b => exact (a.add b).le (pow_add_pow_le (by simp) (by simp) (by simp))
  | mul _ _ a b => exact mul_pow (M := ℕ) .. ▸ a.mul b
  | le _ l a => exact a.le (by gcongr)

namespace Digits
variable {f : I → MvPolynomial σ R} (h : Digits u f)
include h

theorem coeff (m : I → σ →₀ ℕ) : Digits u fun i => (f i).coeff (m i) := have ⟨_, _, a, b, h⟩ := h.terms; cost_digits_of_hasFewDigits a b fun i => (h i).spec.1 _

theorem support : HasFewDigits u fun i => #(f i).support :=
  have ⟨_, _, _, b, h⟩ := h.terms
  b.mono fun i => ((card_eq_sum_ones _).trans_le (sum_le_sum fun _ _ => Nat.one_le_two_pow)).trans (h i).spec.2

theorem degree : Short (I := Σ i, (f i).support) (u ·.1) (·.2.1.degree) := by
  obtain ⟨_, n, -, ⟨C, l⟩, h⟩ := h.terms
  refine ⟨C, fun p => (Nat.pow_le_pow_iff_right one_lt_two).1 ((single_le_sum (f := fun m : σ →₀ ℕ => 2 ^ m.degree) (by simp) p.2.2).trans ?_)⟩
  exact (h _).spec.2.trans ((l _).trans (by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le))

end Digits

namespace Digit
variable [Fintype σ]

def prime (j : σ) : ℕ := Nat.nth Nat.Prime (Fintype.equivFin σ j)

@[simp] theorem prime_prime (j : σ) : (prime j).Prime := Nat.prime_nth_prime _

def weight (m : σ →₀ ℕ) : ℕ := ∏ j, prime j ^ m j

theorem weight_add (p q : σ →₀ ℕ) : weight (p + q) = weight p * weight q := by simp [weight, pow_add, prod_mul_distrib]

theorem le_weight (m : σ →₀ ℕ) : 2 ^ m.degree ≤ weight m := by
  rw [Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, weight]; gcongr; exact (prime_prime _).two_le

theorem weight_pos (m : σ →₀ ℕ) : 0 < weight m := Nat.one_le_two_pow.trans (le_weight m)

theorem weight_le (m : σ →₀ ℕ) : weight m ≤ 2 ^ (univ.sup (prime (σ := σ)) * m.degree) := by
  rw [pow_mul, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, weight]; gcongr with j h
  exact (le_sup h).trans Nat.lt_two_pow_self.le

theorem weight_injective : Function.Injective (weight (σ := σ)) := fun p q e => Finsupp.ext fun j => by
  classical
  have inj : Function.Injective (prime (σ := σ)) := (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (Fin.val_injective.comp (Equiv.injective _))
  have (m : σ →₀ ℕ) : (weight m).factorization (prime j) = m j := by
    rw [weight, Nat.factorization_prod fun i _ => pow_ne_zero _ (prime_prime _).ne_zero]
    simp [Finsupp.single_apply, inj.eq_iff]
  rw [← this, e, this]

def Leads (m : σ →₀ ℕ) (f : MvPolynomial σ R) : Prop := m ∈ f.support ∧ ∀ p ∈ f.support, weight p ≤ weight m

theorem exists_leads {f : MvPolynomial σ R} (h : f ≠ 0) : ∃ m, Leads m f := exists_max_image _ _ (support_nonempty.2 h)

theorem eventually_weight {m : σ →₀ ℕ} {s : Finset _} (h : ∀ p ∈ s, p ≠ m ∧ weight p ≤ weight m) (c : _ → ℕ) :
    ∀ᶠ K in atTop, ∑ p ∈ s, c p * weight p ^ K < weight m ^ K := by
  have pos : (0 : ℝ) < weight m := mod_cast weight_pos m
  have := tendsto_finsetSum s fun p z => (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (weight p / weight m : ℝ)) (by positivity)
    ((div_lt_one pos).2 (mod_cast (h p z).2.lt_of_ne (weight_injective.ne (h p z).1)))).const_mul (c p : ℝ)
  refine (this.eventually_lt_const (u := 1) (by simp)).mono fun K l => ?_
  simp only [div_pow, ← mul_div_assoc, ← sum_div, div_lt_one (pow_pos pos K)] at l
  exact mod_cast l

theorem exists_finite_below {α β : Type} [PartialOrder β] [WellQuasiOrderedLE β] (f : α → β) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, f b ≤ f a := by
  obtain ⟨s, -, fin, e⟩ := Set.Finite.exists_subset_finite_image_eq (f := f) (s := .univ)
    (WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain (· ∈ Set.range f))) fun _ h => by simpa using h.1
  refine ⟨fin.toFinset, fun a => ?_⟩
  obtain ⟨b, l, m⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ Set.range f) _ ⟨a, rfl⟩
  obtain ⟨b, m, rfl⟩ := e.ge m
  exact ⟨b, by simpa, l⟩

end Digit
end Arakelov
