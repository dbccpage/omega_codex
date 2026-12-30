import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.CircleModules
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.CoefficientActions
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.CircleQuotientDevissage
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

theorem mem_pow_iff {S : Type} [CommRing S] (x y : S) (k : ℕ) :
    y ∈ Ideal.span {x} ^ k ↔ ∃ q, y = x ^ k * q := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [← hq, mul_comm]⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq, mul_comm]⟩

theorem ιQ_X : ιQ p R (PolynomialVariableImage p R) = AnnulusBaseChangeX p R := rfl

def MemBaseAddPowIdeal (k : ℕ) (y : AnnulusBaseChange p R) : Prop := ∃ r : R, y - ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k

theorem memBaseAddPowIdeal_zero (y : AnnulusBaseChange p R) : MemBaseAddPowIdeal 0 y := ⟨0, by simp⟩

theorem memBaseAddPowIdeal_mono {j k : ℕ} (hjk : j ≤ k) {y : AnnulusBaseChange p R} (h : MemBaseAddPowIdeal k y) : MemBaseAddPowIdeal j y :=
  let ⟨r, hr⟩ := h; ⟨r, Ideal.pow_le_pow_right hjk hr⟩

theorem memBaseAddPowIdeal_of_mem_pow {k : ℕ} {y : AnnulusBaseChange p R} (h : y ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k) : MemBaseAddPowIdeal k y := ⟨0, by simpa using h⟩

theorem memBaseAddPowIdeal_base (k : ℕ) (r : R) : MemBaseAddPowIdeal k (ιQ p R r) := ⟨r, by simp⟩

theorem memBaseAddPowIdeal_add {k : ℕ} {y y' : AnnulusBaseChange p R} (h : MemBaseAddPowIdeal k y) (h' : MemBaseAddPowIdeal k y') : MemBaseAddPowIdeal k (y + y') := by
  obtain ⟨r, hr⟩ := h; obtain ⟨r', hr'⟩ := h'
  refine ⟨r + r', ?_⟩
  have e : y + y' - ιQ p R (r + r') = (y - ιQ p R r) + (y' - ιQ p R r') := by rw [map_add]; ring
  rw [e]; exact add_mem hr hr'

theorem memBaseAddPowIdeal_neg {k : ℕ} {y : AnnulusBaseChange p R} (h : MemBaseAddPowIdeal k y) : MemBaseAddPowIdeal k (-y) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨-r, ?_⟩
  have e : -y - ιQ p R (-r) = -(y - ιQ p R r) := by rw [map_neg]; ring
  rw [e]; exact neg_mem hr

theorem memBaseAddPowIdeal_sub {k : ℕ} {y y' : AnnulusBaseChange p R} (h : MemBaseAddPowIdeal k y) (h' : MemBaseAddPowIdeal k y') : MemBaseAddPowIdeal k (y - y') := by
  rw [sub_eq_add_neg]; exact memBaseAddPowIdeal_add h (memBaseAddPowIdeal_neg h')

theorem mul_ιQ {k : ℕ} {y : AnnulusBaseChange p R} (s : R) (h : MemBaseAddPowIdeal k y) : MemBaseAddPowIdeal k (ιQ p R s * y) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨s * r, ?_⟩
  have e : ιQ p R s * y - ιQ p R (s * r) = ιQ p R s * (y - ιQ p R r) := by rw [map_mul]; ring
  rw [e]; exact Ideal.mul_mem_left _ _ hr

theorem memBaseAddPowIdeal_X_mul {k : ℕ} {y : AnnulusBaseChange p R} (h : MemBaseAddPowIdeal k y) : MemBaseAddPowIdeal (k + 1) (AnnulusBaseChangeX p R * y) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨q, hq⟩ := (mem_pow_iff _ _ _).1 hr
  refine ⟨PolynomialVariableImage p R * r, (mem_pow_iff _ _ _).2 ⟨q, ?_⟩⟩
  rw [map_mul, ιQ_X, pow_succ]
  linear_combination AnnulusBaseChangeX p R * hq

theorem memBaseAddPowIdeal_X_pow_mul {k : ℕ} (a : ℕ) {y : AnnulusBaseChange p R} (h : MemBaseAddPowIdeal k y) : MemBaseAddPowIdeal (k + a) (AnnulusBaseChangeX p R ^ a * y) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    have := memBaseAddPowIdeal_X_mul ih
    rw [pow_succ, mul_comm (AnnulusBaseChangeX p R ^ a) (AnnulusBaseChangeX p R), mul_assoc]
    rwa [← add_assoc]

section Div
variable (hQt : ∀ y : AnnulusBaseChange p R, AnnulusBaseChangeX p R * y = 0 → y = 0)
  (hS : ∀ (r : R) (k : ℕ), ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k → r ∈ Ideal.span {PolynomialVariableImage p R} ^ k)

include hQt in
theorem tors_pow (k : ℕ) (y : AnnulusBaseChange p R) (h : AnnulusBaseChangeX p R ^ k * y = 0) : y = 0 := by
  induction k generalizing y with
  | zero => simpa using h
  | succ k ih =>
    apply hQt
    apply ih
    rw [← mul_assoc, ← pow_succ]; exact h

include hQt hS in
theorem div0 (k : ℕ) (y : AnnulusBaseChange p R) (r : R) (h : AnnulusBaseChangeX p R ^ k * y = ιQ p R r) : ∃ s, y = ιQ p R s := by
  have hm : ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k := by rw [← h, mem_pow_iff]; exact ⟨y, rfl⟩
  obtain ⟨s, hs⟩ := (mem_pow_iff _ _ _).1 (hS r k hm)
  refine ⟨s, sub_eq_zero.1 (tors_pow hQt k _ ?_)⟩
  rw [mul_sub, h, hs, map_mul, map_pow, ιQ_X, sub_self]

include hQt hS in
theorem memBaseAddPowIdeal_of_X_pow_mul (k m : ℕ) (y : AnnulusBaseChange p R) (h : MemBaseAddPowIdeal (k + m) (AnnulusBaseChangeX p R ^ k * y)) : MemBaseAddPowIdeal m y := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨q, hq⟩ := (mem_pow_iff _ _ _).1 hr
  have h2 : AnnulusBaseChangeX p R ^ k * (y - AnnulusBaseChangeX p R ^ m * q) = ιQ p R r := by
    rw [mul_sub, ← mul_assoc, ← pow_add]; linear_combination hq
  obtain ⟨s, hs⟩ := div0 hQt hS k _ r h2
  exact ⟨s, (mem_pow_iff _ _ _).2 ⟨q, by linear_combination hs⟩⟩

include hS in
theorem closed [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R] (hQH : IsHausdorff (Ideal.span {AnnulusBaseChangeX p R}) (AnnulusBaseChange p R))
    (y : AnnulusBaseChange p R) (h : ∀ k, MemBaseAddPowIdeal k y) : ∃ r, y = ιQ p R r := by
  choose f hf using h
  have hc : ∀ {m n : ℕ}, m ≤ n →
      f m ≡ f n [SMOD (Ideal.span {PolynomialVariableImage p R} ^ m • ⊤ : Submodule R R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    apply hS
    have e : ιQ p R (f m - f n) = (y - ιQ p R (f n)) - (y - ιQ p R (f m)) := by rw [map_sub]; ring
    rw [e]; exact sub_mem (Ideal.pow_le_pow_right hmn (hf n)) (hf m)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance hc
  refine ⟨L, sub_eq_zero.1 (IsHausdorff.haus hQH _ fun n => ?_)⟩
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  have e : y - ιQ p R L = (y - ιQ p R (f n)) + ιQ p R (f n - L) := by rw [map_sub]; ring
  rw [e]
  refine add_mem (hf n) (ArtinGaloisProofs.thm4.ιQ_mem n ?_)
  have := hL n
  rwa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at this
end Div

end
end ArtinGaloisProofs.CircleQuotientDevissage
