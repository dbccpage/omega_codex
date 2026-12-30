import Mathlib

noncomputable section
namespace AlgebraicNumberTheory
open IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

theorem isCoprime_span_iff_exists_mul_sub_one_mem {x : 𝓞 K} {m : Ideal (𝓞 K)} :
    IsCoprime (Ideal.span {x}) m ↔ ∃ y, x * y - 1 ∈ m := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨i, hi, j, hj, e⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hi
    refine ⟨y, ?_⟩
    have e' : x * y - 1 = -j := by rw [← e]; ring
    rw [e']; exact m.neg_mem hj
  · rintro ⟨y, hy⟩
    exact ⟨x * y, Ideal.mem_span_singleton.2 ⟨y, rfl⟩, -(x * y - 1), m.neg_mem hy, by ring⟩

theorem isCoprime_span_of_sub_mem {x y : 𝓞 K} {m : Ideal (𝓞 K)} (h : x - y ∈ m)
    (hx : IsCoprime (Ideal.span {x}) m) : IsCoprime (Ideal.span {y}) m := by
  rw [isCoprime_span_iff_exists_mul_sub_one_mem] at hx ⊢
  obtain ⟨z, hz⟩ := hx
  refine ⟨z, ?_⟩
  have e : y * z - 1 = (x * z - 1) - z * (x - y) := by ring
  rw [e]; exact m.sub_mem hz (m.mul_mem_left z h)

theorem eq_top_of_isCoprime_bot {m : Ideal (𝓞 K)} (h : IsCoprime (⊥ : Ideal (𝓞 K)) m) : m = ⊤ := by
  simpa [Ideal.isCoprime_iff_sup_eq] using h

theorem isCoprime_ideal_top (J : Ideal (𝓞 K)) : IsCoprime J (⊤ : Ideal (𝓞 K)) :=
  Ideal.one_eq_top (R := 𝓞 K) ▸ isCoprime_one_right

theorem exists_span_eq_mul_isCoprime {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {n : Ideal (𝓞 K)} (hn : n ≠ ⊥) :
    ∃ (a : 𝓞 K) (J : Ideal (𝓞 K)), a ≠ 0 ∧ Ideal.span {a} = I * J ∧ IsCoprime J n := by
  by_cases ht : n = ⊤
  · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 ha)
    exact ⟨a, J, ha0, hJ, ht ▸ isCoprime_ideal_top J⟩
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq (J := I) (Ideal.mul_le_left : I * n ≤ I)
    (mul_ne_zero hI hn)
  have hle : Ideal.span {a} ≤ I := le_sup_right.trans_eq ha
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
  have hs : n ⊔ J = ⊤ := by
    rw [hJ, ← Ideal.mul_sup] at ha
    exact mul_left_cancel₀ hI (ha.trans (Ideal.mul_top I).symm)
  refine ⟨a, J, ?_, hJ, Ideal.isCoprime_iff_sup_eq.2 (by rwa [sup_comm])⟩
  rintro rfl
  rw [Ideal.span_singleton_zero] at ha
  rw [sup_bot_eq] at ha
  exact ht (mul_left_cancel₀ hI (ha.trans (Ideal.mul_top I).symm))

theorem exists_sub_mem_isCoprime {n : Ideal (𝓞 K)} {x : 𝓞 K} (hx : IsCoprime (Ideal.span {x}) n)
    {C : Ideal (𝓞 K)} (hC : C ≠ ⊥) :
    ∃ y, y ≠ 0 ∧ y - x ∈ n ∧ IsCoprime (Ideal.span {y}) C := by
  let S : Finset (Ideal (𝓞 K)) :=
    (C.finite_factors hC).toFinset.image HeightOneSpectrum.asIdeal
  have hS : ∀ P ∈ S, P.IsPrime := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hP
    exact v.isPrime
  have hmax : ∀ P ∈ S, P.IsMaximal := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hP
    exact v.isMaximal
  let A := n ⊓ (S.filter (fun P => x ∉ P)).inf id
  have hA : ¬ ((A : Set (𝓞 K)) ⊆ ⋃ P ∈ (↑(S.filter (fun P => x ∈ P)) : Set (Ideal (𝓞 K))),
      ((id P : Ideal (𝓞 K)) : Set (𝓞 K))) := by
    intro h
    obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun i hi _ _ => hS i (Finset.mem_filter.1 hi).1)).1 h
    obtain ⟨hPS, hxP⟩ := Finset.mem_filter.1 hP
    rcases (hS P hPS).inf_le.1 hle with h | h
    · exact (hS P hPS).ne_top (top_le_iff.1 ((Ideal.isCoprime_iff_sup_eq.1 hx).symm.le.trans
        (sup_le ((Ideal.span_singleton_le_iff_mem P).2 hxP) h)))
    · obtain ⟨Q, hQ, hQP⟩ := (hS P hPS).inf_le'.1 h
      obtain ⟨hQS, hxQ⟩ := Finset.mem_filter.1 hQ
      have e : Q = P := (hmax Q hQS).eq_of_le (hS P hPS).ne_top hQP
      exact hxQ (e ▸ hxP)
  obtain ⟨t, htA, ht⟩ := Set.not_subset.1 hA
  have hcop : IsCoprime (Ideal.span {x + t}) C := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra H
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ H
    have hCP : C ≤ P := le_sup_right.trans hle
    have hy : x + t ∈ P := (Ideal.span_singleton_le_iff_mem P).1 (le_sup_left.trans hle)
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, fun e => hC (le_bot_iff.1 (e ▸ hCP))⟩
    have hPS : P ∈ S := Finset.mem_image.2 ⟨v, by simpa [v] using Ideal.dvd_iff_le.2 hCP, rfl⟩
    by_cases hxP : x ∈ P
    · apply ht
      simp only [Set.mem_iUnion]
      exact ⟨P, by simp [hPS, hxP], by simpa using P.sub_mem hy hxP⟩
    · have htP : t ∈ P := Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨hPS, hxP⟩) htA.2
      exact hxP (by simpa using P.sub_mem hy htP)
  by_cases h0 : x + t = 0
  · have hn : x ∈ n := by
      have e : x = -t := eq_neg_of_add_eq_zero_left h0
      rw [e]; exact n.neg_mem htA.1
    have : n = ⊤ := eq_top_of_isCoprime_bot (by
      simpa using isCoprime_span_of_sub_mem (y := 0) (by simpa using hn) hx)
    exact ⟨1, one_ne_zero, by simp [this], by simp [Ideal.isCoprime_iff_sup_eq]⟩
  · exact ⟨x + t, h0, by simpa using htA.1, hcop⟩

theorem isCoprime_map_ringEquiv_iff (f : 𝓞 K ≃+* 𝓞 K) (I J : Ideal (𝓞 K)) :
    IsCoprime (I.map f) (J.map f) ↔ IsCoprime I J := by
  simp only [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup]
  constructor
  · intro h
    have := congrArg (Ideal.comap f) h
    rwa [Ideal.comap_map_of_bijective f f.bijective, Ideal.comap_top] at this
  · intro h
    rw [h, Ideal.map_top]

theorem absNorm_map_ringEquiv (f : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map f) = Ideal.absNorm I := by
  simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I (I.map f) f rfl).toEquiv).symm

theorem absNorm_pos_of_ne_bot {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) : 0 < Ideal.absNorm J :=
  Nat.pos_of_ne_zero fun h => hJ (Ideal.absNorm_eq_zero_iff.mp h)

def idealsOfNorm (K : Type) [Field K] [NumberField K] (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOfPred_absNorm_eq n).toFinset

@[simp] lemma mem_idealsOfNorm {n : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ idealsOfNorm K n ↔ Ideal.absNorm I = n := by
  simp [idealsOfNorm]

omit [NumberField K] in
theorem isCoprime_span_of_sub_one_mem {m : Ideal (𝓞 K)} {a : 𝓞 K} (ha : a - 1 ∈ m) :
    IsCoprime (Ideal.span {a}) m := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), neg_mem ha, by ring⟩

theorem exists_pow_classNumber_eq_span (I : Ideal (𝓞 K)) :
    ∃ g : 𝓞 K, I ^ classNumber K = Ideal.span {g} := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · refine ⟨0, ?_⟩
    rw [← Ideal.zero_eq_bot, zero_pow (classNumber_ne_zero K)]
    exact (Ideal.span_singleton_eq_bot.mpr rfl).symm
  have hI' : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ classNumber K : (Ideal (𝓞 K))⁰) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have h2 : (I ^ classNumber K).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (I := I ^ classNumber K) (pow_mem hI' _)).mp
      (by rw [← h1]; congr 1)
  exact ⟨_, (Ideal.span_singleton_generator _).symm⟩

end AlgebraicNumberTheory
