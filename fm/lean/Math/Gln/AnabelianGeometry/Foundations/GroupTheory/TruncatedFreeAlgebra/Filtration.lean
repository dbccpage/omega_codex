import Mathlib

noncomputable section

open Classical

namespace PadicSections
namespace G

variable {R : Type} [CommRing R] {X : Type}

def freeMonoidWordLength (w : FreeMonoid X) : ℕ := (FreeMonoid.toList w).length

theorem freeMonoidWordLength_mul (a b : FreeMonoid X) :
    freeMonoidWordLength (a * b) = freeMonoidWordLength a + freeMonoidWordLength b := by
  simp [freeMonoidWordLength, FreeMonoid.toList_mul]

theorem freeMonoidWordLength_one : freeMonoidWordLength (1 : FreeMonoid X) = 0 := by
  simp [freeMonoidWordLength]

theorem freeMonoidWordLength_eq_zero {w : FreeMonoid X} (h : freeMonoidWordLength w = 0) : w = 1 := by
  have : FreeMonoid.toList w = [] := List.length_eq_zero_iff.1 h
  exact FreeMonoid.toList.injective (by simpa using this)

theorem coeff_mul_eq_zero_off_lengths (A B C : ℕ → Prop) (hABC : ∀ a b, A a → B b → C (a + b))
    (f g : MonoidAlgebra R (FreeMonoid X))
    (hf : ∀ w, ¬ A (freeMonoidWordLength w) → f.coeff w = 0)
    (hg : ∀ w, ¬ B (freeMonoidWordLength w) → g.coeff w = 0) :
    ∀ w, ¬ C (freeMonoidWordLength w) → (f * g).coeff w = 0 := by
  intro w hw
  rw [MonoidAlgebra.coeff_mul]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  show (if a * b = w then f.coeff a * g.coeff b else 0) = 0
  split_ifs with h
  · by_cases ha : A (freeMonoidWordLength a)
    · by_cases hb : B (freeMonoidWordLength b)
      · exact absurd (h ▸ (freeMonoidWordLength_mul a b ▸ hABC _ _ ha hb)) hw
      · rw [hg b hb, mul_zero]
    · rw [hf a ha, zero_mul]
  · rfl

def coeffsVanishBelowLength (p : ℕ) (f : MonoidAlgebra R (FreeMonoid X)) : Prop :=
  ∀ w, freeMonoidWordLength w < p → f.coeff w = 0

theorem coeffsVanishBelowLength_mul {p q : ℕ} {f g : MonoidAlgebra R (FreeMonoid X)}
    (hf : coeffsVanishBelowLength p f) (hg : coeffsVanishBelowLength q g) : coeffsVanishBelowLength (p + q) (f * g) := by
  intro w hw
  exact coeff_mul_eq_zero_off_lengths (fun n => p ≤ n) (fun n => q ≤ n) (fun n => p + q ≤ n)
    (fun a b ha hb => by omega) f g (fun w h => hf w (by omega)) (fun w h => hg w (by omega)) w
    (by omega)

theorem coeffsVanishBelowLength_zero (f : MonoidAlgebra R (FreeMonoid X)) : coeffsVanishBelowLength 0 f :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem coeffsVanishBelowLength_mono {p q : ℕ} (h : p ≤ q) {f : MonoidAlgebra R (FreeMonoid X)}
    (hf : coeffsVanishBelowLength q f) : coeffsVanishBelowLength p f := fun w hw => hf w (by omega)

theorem coeffsVanishBelowLength_add {p : ℕ} {f g : MonoidAlgebra R (FreeMonoid X)}
    (hf : coeffsVanishBelowLength p f) (hg : coeffsVanishBelowLength p g) : coeffsVanishBelowLength p (f + g) := by
  intro w hw; rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hf w hw, hg w hw, add_zero]

theorem coeffsVanishBelowLength_neg {p : ℕ} {f : MonoidAlgebra R (FreeMonoid X)}
    (hf : coeffsVanishBelowLength p f) : coeffsVanishBelowLength p (-f) := by
  intro w hw; rw [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, hf w hw, neg_zero]

theorem coeffsVanishBelowLength_sub {p : ℕ} {f g : MonoidAlgebra R (FreeMonoid X)}
    (hf : coeffsVanishBelowLength p f) (hg : coeffsVanishBelowLength p g) : coeffsVanishBelowLength p (f - g) := by
  rw [sub_eq_add_neg]; exact coeffsVanishBelowLength_add hf (coeffsVanishBelowLength_neg hg)

theorem coeffsVanishBelowLength_pow {f : MonoidAlgebra R (FreeMonoid X)} (hf : coeffsVanishBelowLength 1 f) :
    ∀ k, coeffsVanishBelowLength k (f ^ k)
  | 0 => coeffsVanishBelowLength_zero _
  | k + 1 => by rw [pow_succ]; exact coeffsVanishBelowLength_mul (coeffsVanishBelowLength_pow hf k) hf

theorem coeff_one_mul_freeMonoidAlgebra (x y : MonoidAlgebra R (FreeMonoid X)) :
    (x * y).coeff 1 = x.coeff 1 * y.coeff 1 := by
  rw [MonoidAlgebra.coeff_mul_antidiag x y 1 {((1 : FreeMonoid X), (1 : FreeMonoid X))}]
  · simp
  · intro p
    constructor
    · intro h; rw [Finset.mem_singleton] at h; rw [h]; simp
    · intro h
      have h' := congrArg freeMonoidWordLength h
      rw [freeMonoidWordLength_mul, freeMonoidWordLength_one] at h'
      rw [Finset.mem_singleton]
      exact Prod.ext (freeMonoidWordLength_eq_zero (by omega)) (freeMonoidWordLength_eq_zero (by omega))

def lengthFiltrationRingCon (m : ℕ) : RingCon (MonoidAlgebra R (FreeMonoid X)) where
  r a b := coeffsVanishBelowLength m (a - b)
  iseqv := ⟨fun a => by intro w _; rw [sub_self]; rfl,
    fun {a b} h => by rw [← neg_sub]; exact coeffsVanishBelowLength_neg h,
    fun {a b c} h1 h2 => by
      have := coeffsVanishBelowLength_add h1 h2; rwa [sub_add_sub_cancel] at this⟩
  add' {a b c d} h1 h2 := by
    have := coeffsVanishBelowLength_add h1 h2
    rwa [← add_sub_add_comm] at this
  mul' {a b c d} h1 h2 := by
    have e : a * c - b * d = (a - b) * c + b * (c - d) := by noncomm_ring
    rw [e]
    refine coeffsVanishBelowLength_add ?_ ?_
    · simpa using coeffsVanishBelowLength_mul h1 (coeffsVanishBelowLength_zero c)
    · simpa using coeffsVanishBelowLength_mul (coeffsVanishBelowLength_zero b) h2

abbrev truncatedFreeAlgebra (R X : Type) [CommRing R] (m : ℕ) : Type :=
  (lengthFiltrationRingCon (R := R) (X := X) m).Quotient

theorem truncatedFreeAlgebra_coe_eq_iff {m : ℕ} {a b : MonoidAlgebra R (FreeMonoid X)} :
    (a : truncatedFreeAlgebra R X m) = (b : truncatedFreeAlgebra R X m) ↔ coeffsVanishBelowLength m (a - b) :=
  RingCon.eq _

theorem truncatedFreeAlgebra_exists_rep {m : ℕ} (q : truncatedFreeAlgebra R X m) :
    ∃ a : MonoidAlgebra R (FreeMonoid X), (a : truncatedFreeAlgebra R X m) = q := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep q
  exact ⟨a, (RingCon.quot_mk_eq_coe _ a).symm⟩

theorem finite_truncatedFreeAlgebra [Finite R] [Finite X] (m : ℕ) : Finite (truncatedFreeAlgebra R X m) := by
  have hS : Finite {w : FreeMonoid X // freeMonoidWordLength w < m} := by
    have h := List.finite_length_lt X m
    have : Finite {l : List X // l.length < m} := h.to_subtype
    exact Finite.of_injective (fun w : {w : FreeMonoid X // freeMonoidWordLength w < m} =>
      (⟨FreeMonoid.toList w.1, w.2⟩ : {l : List X // l.length < m}))
      (fun a b h => Subtype.ext (FreeMonoid.toList.injective (congrArg Subtype.val h)))
  refine Finite.of_injective (fun q : truncatedFreeAlgebra R X m =>
    fun w : {w : FreeMonoid X // freeMonoidWordLength w < m} =>
      (Classical.choose (truncatedFreeAlgebra_exists_rep q)).coeff w.1) ?_
  intro q1 q2 h
  rw [← Classical.choose_spec (truncatedFreeAlgebra_exists_rep q1), ← Classical.choose_spec (truncatedFreeAlgebra_exists_rep q2),
    truncatedFreeAlgebra_coe_eq_iff]
  intro w hw
  have := congrFun h ⟨w, hw⟩
  simp only at this
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, this, sub_self]

end G
end PadicSections
