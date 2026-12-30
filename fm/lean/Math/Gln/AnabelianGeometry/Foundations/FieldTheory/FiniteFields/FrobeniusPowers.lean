import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.ConstantCompositum

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSubfieldFrobenius

open Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP (HE.Cl K) p]

def Q (E : ℕ) : Subfield (HE.Cl K) where
  carrier := {c | c ^ p ^ E = c}
  zero_mem' := zero_pow (pow_ne_zero _ hp.out.ne_zero)
  one_mem' := one_pow _
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [add_pow_char_pow, ha, hb]
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [mul_pow, ha, hb]
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *
    rw [← zero_sub, sub_pow_char_pow, ha, zero_pow (pow_ne_zero _ hp.out.ne_zero), zero_sub]
  inv_mem' := fun a ha => by
    simp only [Set.mem_ofPred_eq] at *; rw [inv_pow, ha]

theorem mem_Q {E : ℕ} {c : HE.Cl K} : c ∈ Q (K := K) p E ↔ c ^ p ^ E = c := Iff.rfl

theorem pow_mul_fix {c : HE.Cl K} {m : ℕ} (h : c ^ p ^ m = c) (k : ℕ) : c ^ p ^ (m * k) = c := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem Q_le {N E : ℕ} (h : N ∣ E) : Q (K := K) p N ≤ Q (K := K) p E := by
  obtain ⟨k, rfl⟩ := h
  intro c hc
  exact pow_mul_fix p hc k

theorem natDeg {E : ℕ} (hE : 1 ≤ E) : (X ^ p ^ E - X : (HE.Cl K)[X]).natDegree = p ^ E :=
  FiniteField.X_pow_card_pow_sub_X_natDegree_eq (HE.Cl K) (by omega) hp.out.one_lt

theorem P_ne {E : ℕ} (hE : 1 ≤ E) : (X ^ p ^ E - X : (HE.Cl K)[X]) ≠ 0 := by
  intro h
  have := natDeg (K := K) p hE
  rw [h, natDegree_zero] at this
  exact (pow_ne_zero E hp.out.ne_zero) this.symm

open Classical in
theorem coe_Q {E : ℕ} (hE : 1 ≤ E) :
    (Q (K := K) p E : Set (HE.Cl K)) = ((X ^ p ^ E - X : (HE.Cl K)[X]).roots.toFinset : Set (HE.Cl K)) := by
  ext c
  simp only [SetLike.mem_coe, Finset.mem_coe, Multiset.mem_toFinset, mem_roots (P_ne p hE), IsRoot,
    eval_sub, eval_pow, eval_X, sub_eq_zero]
  exact Iff.rfl

theorem finite_Q {E : ℕ} (hE : 1 ≤ E) : Finite (Q (K := K) p E) := by
  have h : (Q (K := K) p E : Set (HE.Cl K)).Finite := by rw [coe_Q p hE]; exact Finset.finite_toSet _
  exact h.to_subtype

open Classical in
theorem card_Q {E : ℕ} (hE : 1 ≤ E) : Nat.card (Q (K := K) p E) = p ^ E := by
  have h : Nat.card (Q (K := K) p E) = Nat.card (Q (K := K) p E : Set (HE.Cl K)) := rfl
  rw [h, coe_Q p hE, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (nodup_roots (galois_poly_separable p (p ^ E)
      (dvd_pow_self p (by omega)))), IsAlgClosed.card_roots_eq_natDegree, natDeg p hE]

theorem frob_of_fix (σ : HE.Cl K →+* HE.Cl K) {N E : ℕ} (hN : 1 ≤ N) (hE : 1 ≤ E) (hNE : N ∣ E)
    (hfix : ∀ c ∈ Q (K := K) p N, σ c = c) : ∃ j : ℕ, ∀ c ∈ Q (K := K) p E, σ c = c ^ (p ^ N) ^ j := by
  letI : Algebra (Q (K := K) p N) (Q (K := K) p E) := (Subfield.inclusion (Q_le p hNE)).toAlgebra
  haveI : Finite (Q (K := K) p E) := finite_Q p hE
  haveI : Finite (Q (K := K) p N) := finite_Q p hN
  letI : Fintype (Q (K := K) p N) := Fintype.ofFinite _
  have hmap : ∀ c ∈ Q (K := K) p E, σ c ∈ Q (K := K) p E := fun c hc => by
    rw [mem_Q] at hc ⊢; rw [← map_pow, hc]
  let φ : Q (K := K) p E →ₐ[Q (K := K) p N] Q (K := K) p E :=
    { toFun := fun c => ⟨σ c, hmap c c.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun a b => Subtype.ext (map_add σ a.1 b.1)
      commutes' := fun r => Subtype.ext (hfix r r.2) }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (Q (K := K) p N) (Q (K := K) p E)).2 φ
  refine ⟨n.1, fun c hc => ?_⟩
  have h1 := congrArg (fun f : Q (K := K) p E →ₐ[Q (K := K) p N] Q (K := K) p E =>
    ((f ⟨c, hc⟩ : Q (K := K) p E) : HE.Cl K)) hn
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at h1
  have hc' : Fintype.card (Q (K := K) p N) = p ^ N := by
    rw [← Nat.card_eq_fintype_card, card_Q p hN]
  rw [hc'] at h1
  have h2 : ((φ ⟨c, hc⟩ : Q (K := K) p E) : HE.Cl K) = σ c := rfl
  rw [h2] at h1
  rw [← h1, SubmonoidClass.coe_pow]

end FiniteSubfieldFrobenius
end G
end PadicSections
