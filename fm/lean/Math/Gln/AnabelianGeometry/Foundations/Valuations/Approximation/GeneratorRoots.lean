import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_dvd_of_root_frobenius_fixed {F : Type} [Field F] (p r : ℕ) [Fact p.Prime] [CharP F p] (hr : r.Prime)
    (R : Subfield F) [Finite R] (ζ : F) (hζR : ζ ∈ R) (hζr : ζ ^ r = 1) (hζ1 : ζ ≠ 1) :
    ∃ c₀ ∈ R, c₀ ≠ 0 ∧ ∀ (β : F) (k : ℕ), β ^ r = c₀ → β ^ (p ^ k) = β → r ∣ k := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  letI := Fintype.ofFinite R
  have : CharP R p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    apply Subtype.ext
    simp
  obtain ⟨f, -, hQ⟩ := FiniteField.card R p
  set Q := Fintype.card R with hQdef
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Rˣ)
  have hord : orderOf g = Q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
  have hQ1 : 1 < Q := Fintype.one_lt_card
  refine ⟨((g : R) : F), (g : R).2, by simp, ?_⟩
  intro β k hβ hk
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hr.ne_zero] at hβ
    exact (g.ne_zero) (Subtype.ext hβ.symm)
  have hζ0 : (⟨ζ, hζR⟩ : R) ≠ 0 := fun h => by
    have : ζ = 0 := congrArg Subtype.val h
    rw [this, zero_pow hr.ne_zero] at hζr
    exact zero_ne_one hζr
  set z : Rˣ := Units.mk0 _ hζ0
  have hzr : z ^ r = 1 := Units.ext (Subtype.ext (by simpa [z] using hζr))
  have hz1 : z ≠ 1 := fun h => hζ1 (by
    have := congrArg (fun u : Rˣ => ((u : R) : F)) h
    simpa [z] using this)
  have hrQ : r ∣ Q - 1 := by
    have := orderOf_dvd_natCard z
    rw [orderOf_eq_prime hzr hz1, Nat.card_units, Nat.card_eq_fintype_card] at this
    exact this
  have hc0k : ((g : R) : F) ^ (p ^ k) = ((g : R) : F) := by
    rw [← hβ, ← pow_mul, mul_comm, pow_mul, hk]
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hgk : g ^ (p ^ k - 1) = 1 := by
    apply Units.ext
    apply Subtype.ext
    have h1 : ((g : R) : F) ^ (p ^ k - 1) * ((g : R) : F) = 1 * ((g : R) : F) := by
      rw [← pow_succ, Nat.sub_add_cancel hpk, hc0k, one_mul]
    have h2 := mul_right_cancel₀ (by simp : ((g : R) : F) ≠ 0) h1
    simpa using h2
  have hdvd : Q - 1 ∣ p ^ k - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hgk
  have hfk : (f : ℕ) ∣ k := by
    have h1 := Nat.pow_sub_one_gcd_pow_sub_one p f k
    rw [← hQ, Nat.gcd_eq_left hdvd] at h1
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h2 : p ^ (f : ℕ) = p ^ (Nat.gcd f k) := by
      have := Nat.one_le_pow (Nat.gcd f k) p (by omega)
      rw [hQ] at h1
      have := Nat.one_le_pow (f : ℕ) p (by omega)
      omega
    have h3 := Nat.pow_right_injective hp2 h2
    rw [h3]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨t, ht⟩ := hfk
  set ε := β ^ (Q - 1) with hεdef
  have hc0Q : ((g : R) : F) ^ (Q - 1) = 1 := by
    have h1 := pow_card_eq_one' (G := Rˣ) (x := g)
    rw [Nat.card_units, Nat.card_eq_fintype_card] at h1
    have h2 := congrArg (fun u : Rˣ => ((u : R) : F)) h1
    simpa using h2
  have hεr : ε ^ r = 1 := by rw [hεdef, ← pow_mul, mul_comm, pow_mul, hβ, hc0Q]
  have hall : ∀ y : F, y ^ Q = y → y ∈ R := by
    intro y hy
    have hP0 : (X ^ Q - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hQ1
    let S : Finset F := Finset.univ.map ⟨fun u : R => (u : F), Subtype.val_injective⟩
    have hroot : ∀ a : F, a ^ Q = a → a ∈ (X ^ Q - X : F[X]).roots.toFinset := fun a ha => by
      rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
      exact ha
    have hSsub : S ⊆ (X ^ Q - X : F[X]).roots.toFinset := by
      intro a ha
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 ha
      exact hroot _ (congrArg Subtype.val (FiniteField.pow_card u))
    have hcard : (X ^ Q - X : F[X]).roots.toFinset.card ≤ S.card := by
      rw [Finset.card_map, Finset.card_univ]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        (FiniteField.X_pow_card_sub_X_natDegree_eq F hQ1).le)
    have hSeq := Finset.eq_of_subset_of_card_le hSsub hcard
    have hyr := hroot y hy
    rw [← hSeq] at hyr
    obtain ⟨u, -, hu⟩ := Finset.mem_map.1 hyr
    rw [← hu]
    exact u.2
  have hβQ : β ^ Q = β * ε := by
    rw [hεdef, ← pow_succ', Nat.sub_add_cancel hQ1.le]
  have hε1 : ε ≠ 1 := by
    intro hε
    rw [hε, mul_one] at hβQ
    have hβR := hall β hβQ
    have hb0 : (⟨β, hβR⟩ : R) ≠ 0 := fun h => hβ0 (congrArg Subtype.val h)
    set b : Rˣ := Units.mk0 _ hb0
    have hgb : g = b ^ r := Units.ext (Subtype.ext (by simp [b, hβ]))
    have hb1 : b ^ (Q - 1) = 1 := by
      have h1 := pow_card_eq_one' (G := Rˣ) (x := b)
      rwa [Nat.card_units, Nat.card_eq_fintype_card] at h1
    obtain ⟨s, hs⟩ := hrQ
    have hgs : g ^ s = 1 := by rw [hgb, ← pow_mul, ← hs, hb1]
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, mul_zero] at hs; omega
      · exact h
    have h1 := Nat.le_of_dvd hs0 (hord ▸ orderOf_dvd_of_pow_eq_one hgs)
    have h2 : 2 * s ≤ r * s := Nat.mul_le_mul_right _ hr.two_le
    omega
  have hεR : ε ∈ R := by
    have hprim : IsPrimitiveRoot ζ r := by
      have := IsPrimitiveRoot.orderOf ζ
      rwa [orderOf_eq_prime hζr hζ1] at this
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hεr
    rw [← hi]
    exact R.pow_mem hζR i
  have hεQ : ε ^ Q = ε := congrArg Subtype.val (FiniteField.pow_card (⟨ε, hεR⟩ : R))
  have hiter : ∀ t : ℕ, β ^ (Q ^ t) = β * ε ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_mul, ih, mul_pow, ← pow_mul ε t Q, mul_comm t Q, pow_mul ε Q t, hεQ, hβQ]
      ring
  have hkQ : p ^ k = Q ^ t := by rw [ht, pow_mul, hQ]
  have hεt : ε ^ t = 1 := by
    have h1 := hiter t
    rw [← hkQ, hk] at h1
    exact (mul_left_cancel₀ hβ0 (h1.symm.trans (mul_one β).symm))
  have h1 := orderOf_dvd_of_pow_eq_one hεt
  rw [orderOf_eq_prime hεr hε1] at h1
  rw [ht]
  exact Dvd.dvd.mul_left h1 _

end G
end PadicSections
