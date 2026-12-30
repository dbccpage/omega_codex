import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

section

variable {F : Type} [Field F] (M : Subfield F) (b : F)

theorem minpoly_eq_X_pow_sub_C_of_pow_mem (p : ℕ) [CharP F p] (hp : p.Prime) (hb : b ^ p ∈ M) (hbM : b ∉ M) :
    minpoly M b = X ^ p - C (⟨b ^ p, hb⟩ : M) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hirr : Irreducible (X ^ p - C (⟨b ^ p, hb⟩ : M)) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun y hy => hbM ?_
    have hy' : (y : F) ^ p = b ^ p := by
      have := congrArg (fun z : M => (z : F)) hy
      simpa using this
    have : ((y : F) - b) ^ p = 0 := by rw [sub_pow_char, hy', sub_self]
    have h0 : (y : F) - b = 0 := pow_eq_zero_iff hp.ne_zero |>.1 this
    rw [sub_eq_zero] at h0
    rw [← h0]; exact y.2
  have hmon : (X ^ p - C (⟨b ^ p, hb⟩ : M)).Monic := monic_X_pow_sub_C _ hp.ne_zero
  have haev : aeval b (X ^ p - C (⟨b ^ p, hb⟩ : M)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 rfl
  exact (minpoly.eq_of_irreducible_of_monic hirr haev hmon).symm

theorem der_mu (p : ℕ) [CharP F p] (c : M) :
    derivative (X ^ p - C c : M[X]) = 0 := by
  haveI : CharP M p := (RingHom.charP_iff (M.subtype) (Subtype.val_injective) p).2 inferInstance
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
  simp [CharP.cast_eq_zero]

theorem aeval_derivative_eq_zero_of_aeval_eq_zero (p : ℕ) [CharP F p] (hp : p.Prime) (hb : b ^ p ∈ M) (hbM : b ∉ M)
    (q : M[X]) (hq : aeval b q = 0) : aeval b (derivative q) = 0 := by
  have hd : minpoly M b ∣ q := minpoly.dvd M b hq
  rw [minpoly_eq_X_pow_sub_C_of_pow_mem M b p hp hb hbM] at hd
  obtain ⟨r, rfl⟩ := hd
  rw [derivative_mul, der_mu M p, zero_mul, zero_add, map_mul]
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  rw [show b ^ p - (algebraMap M F) ⟨b ^ p, hb⟩ = 0 from sub_eq_zero.2 rfl, zero_mul]

end


section

variable {F : Type} [Field F] (M : Subfield F) (b : F)

def AdjoinRootDerivation (y : F) : F :=
  if h : ∃ f : M[X], aeval b f = y then aeval b (derivative (Classical.choose h)) else 0

theorem adjoinRootDerivation_aeval (p : ℕ) [CharP F p] (hp : p.Prime) (hb : b ^ p ∈ M) (hbM : b ∉ M)
    (f : M[X]) : AdjoinRootDerivation M b (aeval b f) = aeval b (derivative f) := by
  have h : ∃ g : M[X], aeval b g = aeval b f := ⟨f, rfl⟩
  unfold AdjoinRootDerivation
  rw [dif_pos h]
  have hq : aeval b (Classical.choose h - f) = 0 := by
    rw [map_sub, Classical.choose_spec h, sub_self]
  have := aeval_derivative_eq_zero_of_aeval_eq_zero M b p hp hb hbM _ hq
  rw [derivative_sub, map_sub, sub_eq_zero] at this
  exact this

theorem aeval_mem_of_aeval_derivative_eq_zero (p : ℕ) [CharP F p] (hp : p.Prime) (hb : b ^ p ∈ M) (hbM : b ∉ M)
    (f : M[X]) (h : aeval b (derivative f) = 0) : aeval b f ∈ M := by
  haveI : CharP M p := (RingHom.charP_iff (M.subtype) (Subtype.val_injective) p).2 inferInstance
  set μ : M[X] := X ^ p - C (⟨b ^ p, hb⟩ : M) with hμ
  have hmon : μ.Monic := monic_X_pow_sub_C _ hp.ne_zero
  have hμb : aeval b μ = 0 := by
    rw [hμ]; simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 rfl
  have hdeg : μ.natDegree = p := natDegree_X_pow_sub_C
  have hsplit := modByMonic_add_div f μ
  set r := f %ₘ μ
  set s := f /ₘ μ
  have hfr : aeval b f = aeval b r := by
    rw [← hsplit, map_add, map_mul, hμb, zero_mul, add_zero]
  have hr' : aeval b (derivative r) = 0 := by
    have e : derivative f = derivative r + μ * derivative s := by
      rw [← hsplit, derivative_add, derivative_mul, hμ, der_mu M p, zero_mul, zero_add]
    rw [e, map_add, map_mul, hμb, zero_mul, add_zero] at h
    exact h
  have hrlt : r.natDegree < p ∨ r = 0 := by
    by_cases hr0 : r = 0
    · exact Or.inr hr0
    · left
      have := natDegree_modByMonic_lt f hmon (by
        intro h1; rw [h1, natDegree_one] at hdeg; exact hp.ne_zero hdeg.symm)
      rwa [hdeg] at this
  have hd0 : derivative r = 0 := by
    by_contra hne
    have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (A := M) (x := b) hne hr')
    rw [minpoly_eq_X_pow_sub_C_of_pow_mem M b p hp hb hbM, hdeg] at h1
    rcases hrlt with hlt | h0
    · have h2 : (derivative r).natDegree < p := lt_of_le_of_lt (natDegree_derivative_le r)
        (by omega)
      omega
    · exact hne (by rw [h0, derivative_zero])
  have hexp := expand_contract p hd0 hp.ne_zero
  rcases hrlt with hlt | h0
  · have h3 : (contract p r).natDegree = 0 := by
      have := congrArg natDegree hexp
      rw [natDegree_expand] at this
      by_contra hne
      have : p ≤ (contract p r).natDegree * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hne)
      omega
    rw [hfr, ← hexp, eq_C_of_natDegree_eq_zero h3, expand_C, aeval_C]
    exact SetLike.coe_mem _
  · rw [hfr, h0, map_zero]; exact zero_mem _

end

end PadicSections.G.Mv
