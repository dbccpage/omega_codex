import Gln.AutomorphicForms.GeneralLinear.SymmetricFunctions.Statement

open Polynomial Finset
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint

noncomputable def ElementarySymmetricGeneratingPoly (a : Multiset ℂ) : ℂ[X] := (a.map fun z => 1 + C z * X).prod

theorem coeff_FF_eq_esymm (a : Multiset ℂ) (i) : (ElementarySymmetricGeneratingPoly a).coeff i = a.esymm i := by
  induction a using Multiset.induction_on generalizing i with
  | empty => cases i <;> simp [ElementarySymmetricGeneratingPoly, Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons z a ih =>
    rw [show ElementarySymmetricGeneratingPoly (z ::ₘ a) = ElementarySymmetricGeneratingPoly a + X * (C z * ElementarySymmetricGeneratingPoly a) by simp only [ElementarySymmetricGeneratingPoly, Multiset.map_cons, Multiset.prod_cons]; ring]
    cases i <;> simp [ih, Multiset.esymm, Multiset.sum_map_mul_left]

theorem multiset_eq_of_esymm_eq₁₄ (a b : Multiset ℂ) (h : a.card = b.card) (e : ∀ i ≤ a.card, a.esymm i = b.esymm i) : a = b := by
  have h1 : (a.map fun r => X + C r).prod = (b.map fun r => X + C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, ← h]
    exact Finset.sum_congr rfl fun j hj => by rw [e j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have h2 : ∀ s : Multiset ℂ, (s.map fun r => X + C r).prod.roots = s.map Neg.neg := fun s => by
    have : (s.map fun r => (X : ℂ[X]) + C r) = (s.map Neg.neg).map fun r => X - C r := by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun r _ => by simp
    rw [this, roots_multiset_prod_X_sub_C]
  have h3 := congrArg roots h1
  rw [h2, h2] at h3
  exact Multiset.map_injective neg_injective h3

theorem key (c : ℂ) (b : Multiset ℂ) (hb : ∀ z ∈ b, z ≠ 0) :
    C b.prod * ElementarySymmetricGeneratingPoly (b.map fun z => c / z) = ((b.map fun r => X + C r).prod).comp (C c * X) := by
  induction b using Multiset.induction_on with
  | empty => simp [ElementarySymmetricGeneratingPoly]
  | cons z b ih =>
    have hz : z ≠ 0 := hb z (Multiset.mem_cons_self z b)
    have ih' := ih fun w hw => hb w (Multiset.mem_cons_of_mem hw)
    simp only [ElementarySymmetricGeneratingPoly, Multiset.map_cons, Multiset.prod_cons, mul_comp, add_comp, X_comp, C_comp, C_mul] at ih' ⊢
    rw [← ih']
    have : (C z : ℂ[X]) * C (c / z) = C c := by rw [← C_mul, mul_div_cancel₀ _ hz]
    linear_combination ((C b.prod : ℂ[X]) * (Multiset.map (fun z => 1 + C z * X) (Multiset.map (fun z => c / z) b)).prod * X) * this

theorem prod_mul_esymm_map_div (b : Multiset ℂ) (c : ℂ) (hb : b.prod ≠ 0) (i : ℕ) (hi : i ≤ b.card) :
    b.prod * (b.map fun z => c / z).esymm i = c ^ i * b.esymm (b.card - i) := by
  have h := congrArg (fun p => coeff p i) (key c b fun z hz e => hb (Multiset.prod_eq_zero (e ▸ hz)))
  simp only [coeff_C_mul, coeff_FF_eq_esymm, comp_C_mul_X_coeff, Multiset.prod_X_add_C_coeff _ hi] at h
  rw [h, mul_comm]

theorem fin (a b : Multiset ℂ) (c : ℂ) (n : ℕ) (ha : a.card = n) (hb : b.card = n) (hp : b.prod ≠ 0)
    (e : ∀ i ≤ n, a.esymm i * b.prod = c ^ i * b.esymm (n - i)) : a = b.map fun z => c / z := by
  refine multiset_eq_of_esymm_eq₁₄ _ _ (by rw [Multiset.card_map, ha, hb]) fun i hi => ?_
  rw [ha] at hi
  apply mul_right_cancel₀ hp
  rw [e i hi, mul_comm _ b.prod, prod_mul_esymm_map_div b c hp i (hb ▸ hi), hb]

def inv {n : ℕ} (I : Finset (Fin n)) : ℕ := (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card

def fl {n : ℕ} (I : Finset (Fin n)) : Finset (Fin n) := (Iᶜ).map Fin.revPerm.toEmbedding

theorem mem_revCompl {n : ℕ} (I : Finset (Fin n)) (x) : x ∈ fl I ↔ Fin.rev x ∉ I := by
  simp [fl, Finset.mem_map_equiv]

theorem revCompl_revCompl {n : ℕ} (I : Finset (Fin n)) : fl (fl I) = I := by
  ext x; simp [mem_revCompl]

theorem card_revCompl {n : ℕ} (I : Finset (Fin n)) : (fl I).card = n - I.card := by
  simp [fl, Finset.card_compl]

theorem inversions_revCompl {n : ℕ} (I : Finset (Fin n)) : inv (fl I) = inv I := by
  refine Finset.card_nbij' (fun x => (Fin.rev x.2, Fin.rev x.1)) (fun x => (Fin.rev x.2, Fin.rev x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, mem_revCompl, not_not, Fin.rev_lt_rev, Fin.rev_rev] at hx ⊢
    exact ⟨hx.1, hx.2.2, hx.2.1⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, mem_revCompl, not_not, Fin.rev_lt_rev, Fin.rev_rev] at hx ⊢
    exact ⟨hx.1, hx.2.2, hx.2.1⟩
  · intro x _; simp
  · intro x _; simp

theorem cnt_symm {n : ℕ} (Q : ℝ) (i : ℕ) (hi : i ≤ n) :
    ∑ I ∈ powersetCard i (univ : Finset (Fin n)), Q ^ inv I = ∑ I ∈ powersetCard (n - i) (univ : Finset (Fin n)), Q ^ inv I := by
  refine Finset.sum_nbij' fl fl ?_ ?_ (fun I _ => revCompl_revCompl I) (fun I _ => revCompl_revCompl I) (fun I _ => by rw [inversions_revCompl])
  · intro I hI
    rw [mem_powersetCard] at hI ⊢
    exact ⟨subset_univ _, by rw [card_revCompl, hI.2]⟩
  · intro I hI
    rw [mem_powersetCard] at hI ⊢
    exact ⟨subset_univ _, by rw [card_revCompl, hI.2]; omega⟩

end GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint
