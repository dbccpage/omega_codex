import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.UniformizerSeparated
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

section S
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem periodRing_exists_pow_prime_eq (D : BmaxPeriodRing O sh k ϖ q R) (x : O) : ∃ y : O, y ^ l = x := by
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  obtain ⟨c, hc⟩ := T.perf.2 (x : B)
  have hcO : c ∈ O := by
    rw [T.mem]
    have hx := (T.mem x).1 x.2
    rw [← hc, map_pow, norm_pow] at hx
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : l.Prime).ne_zero).1 hx
  exact ⟨⟨c, hcO⟩, Subtype.ext (by simpa using hc)⟩

theorem periodRing_exists_pow_primePow_eq (D : BmaxPeriodRing O sh k ϖ q R) : ∀ (n : ℕ) (x : O), ∃ y : O, y ^ l ^ n = x := by
  intro n
  induction n with
  | zero => intro x; exact ⟨x, by simp⟩
  | succ n ih =>
    intro x
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := periodRing_exists_pow_prime_eq D y
    exact ⟨z, by rw [pow_succ', pow_mul, hz, hy]⟩

theorem map_pow_pow_of_map_pow {M N : Type} [Monoid M] [Monoid N] (l : ℕ) (f : M → N) (hf : ∀ x, f (x ^ l) = f x ^ l) :
    ∀ (n : ℕ) (x : M), f (x ^ l ^ n) = f x ^ l ^ n := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih => intro x; rw [pow_succ', pow_mul, ih, hf, ← pow_mul]

theorem multiplicative_lift_unique (f g : O → D.A) (hf : ∀ x, f (x ^ l) = f x ^ l) (hg : ∀ x, g (x ^ l) = g x ^ l)
    (hp : ∀ x, D.pr (f x) = D.pr (g x)) : f = g := by
  funext x
  have hl : l.Prime := Fact.out
  have key : ∀ m : ℕ, PeriodRingUniformizer D ^ m ∣ f x - g x := by
    intro m
    cases m with
    | zero => simp
    | succ n =>
      obtain ⟨y, hy⟩ := periodRing_exists_pow_primePow_eq D n x
      have h1 : PeriodRingUniformizer D ∣ f y - g y := periodRingUniformizer_dvd_of_pr_eq_zero D _ (by rw [map_sub, hp, sub_self])
      have := pow_succ_dvd_pow_primePow_sub l hl _ _ _ (periodRingUniformizer_dvd_prime D) h1 n
      rw [← hy, map_pow_pow_of_map_pow l f hf, map_pow_pow_of_map_pow l g hg]
      exact this
  exact sub_eq_zero.1 (eq_zero_of_forall_periodRingUniformizer_pow_dvd D _ key)

end S

section S2
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem ideal_pow_le_pow_of_le {S : Type} [CommRing S] (I J : Ideal S) (h : I ≤ J) : ∀ n : ℕ, I ^ n ≤ J ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

theorem norm_map_le_of_preserves_ideal (F : R →+* R) (hA : ∀ a : D.A, F a ∈ D.A)
    (hI : ∀ a : D.A, ‖sh (D.pr a)‖ ≤ ‖(ϖ : ℂ_[l])‖ → ‖sh (D.pr ⟨F a, hA a⟩)‖ ≤ ‖(ϖ : ℂ_[l])‖) :
    ∀ a : D.A, ‖F a‖ ≤ ‖(a : R)‖ := by
  have hv := norm_uniformizer_pos_and_lt_one D
  let FA : D.A →+* D.A := F.restrict D.A D.A (fun x hx => hA ⟨x, hx⟩)
  have hFA : ∀ a : D.A, (FA a : R) = F a := fun a => rfl
  let I : Ideal D.A := Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖}
  have hmap : Ideal.map FA I ≤ I := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    apply Ideal.subset_span
    exact hI b hb
  have hpow : ∀ n : ℕ, ∀ a ∈ I ^ n, FA a ∈ I ^ n := by
    intro n a ha
    have : Ideal.map FA (I ^ n) ≤ I ^ n := by
      rw [Ideal.map_pow]; exact ideal_pow_le_pow_of_le _ _ hmap n
    exact this (Ideal.mem_map_of_mem FA ha)
  intro a
  by_cases h0 : (a : R) = 0
  · rw [h0, map_zero]
  obtain ⟨i, hi⟩ := (D.nr a).2.1 h0
  have ha1 := periodRing_norm_coe_le_one D a
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · simp only [zpow_natCast] at hi
    have hm : a ∈ I ^ n := (D.idl a n).1 hi.le
    have := (D.idl (FA a) n).2 (hpow n a hm)
    rw [hFA] at this; rw [hi]; exact this
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hi
      rw [hi, ← hFA]; exact periodRing_norm_coe_le_one D (FA a)
    · exfalso
      have : 1 < ‖(ϖ : ℂ_[l])‖ ^ (-(n : ℤ)) := one_lt_zpow_of_neg₀ hv.1 hv.2 (by omega)
      linarith

end S2
end PadicSections.G.HilbertFormsHodgeTate
