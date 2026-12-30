import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Statements

noncomputable section

namespace PadicSections
namespace G

open HR
open Classical

def weightZetaTerm {k X : Type} [Field k] (w : X → k) (E : X →₀ ℕ) : k := E.prod fun x a => w x ^ a

theorem coeff_zetaW_eq_finsum {k X : Type} [Field k] (ph : Equiv.Perm X) (w : X → k) (m : ℕ) :
    PowerSeries.coeff m (weightedOrbitZeta ph w) =
      ∑ᶠ E ∈ {E : X →₀ ℕ | (∀ x, E (ph x) = E x) ∧ (E.sum fun _ a => a) = m}, weightZetaTerm w E := by
  simp only [weightedOrbitZeta, PowerSeries.coeff_mk]; rfl

theorem weightZetaTerm_ne {k X : Type} [Field k] (w : X → k) (E : X →₀ ℕ) (h : weightZetaTerm w E ≠ 0) :
    ∀ x ∈ E.support, w x ≠ 0 := by
  intro x hx hw
  apply h
  unfold weightZetaTerm Finsupp.prod
  exact Finset.prod_eq_zero hx (by
    show w x ^ E x = 0
    rw [hw]; exact zero_pow (Finsupp.mem_support_iff.1 hx))

theorem coeff_zetaW_eq_sum_finsuppAntidiag {k X : Type} [Field k] (ph : Equiv.Perm X) (w : X → k) (m : ℕ)
    (U : Finset X)
    (hU : ∀ E : X →₀ ℕ, (∀ x, E (ph x) = E x) → (E.sum fun _ a => a) = m → weightZetaTerm w E ≠ 0 →
      E.support ⊆ U) :
    PowerSeries.coeff m (weightedOrbitZeta ph w) =
      ∑ E ∈ (Finset.finsuppAntidiag U m).filter (fun E => ∀ x, E (ph x) = E x), weightZetaTerm w E := by
  rw [coeff_zetaW_eq_finsum]
  apply finsum_mem_eq_sum_of_inter_support_eq
  ext E
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_filter,
    Finset.mem_finsuppAntidiag']
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h2, hU E h1 h2 h3⟩, h1⟩, h3⟩
  · rintro ⟨⟨⟨h2, _⟩, h1⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem finsupp_card_support_le_sum {X : Type} (E : X →₀ ℕ) : E.support.card ≤ E.sum fun _ a => a := by
  unfold Finsupp.sum
  calc E.support.card = ∑ x ∈ E.support, 1 := by simp
    _ ≤ ∑ x ∈ E.support, E x :=
      Finset.sum_le_sum fun x hx => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hx)

theorem finsupp_apply_perm_pow_of_invariant {X : Type} (ph : Equiv.Perm X) (E : X →₀ ℕ) (hE : ∀ x, E (ph x) = E x)
    (i : ℕ) (x : X) : E ((ph ^ i) x) = E x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hE, ih]

theorem exists_perm_pow_eq_self_of_mem_support {X : Type} (ph : Equiv.Perm X) (E : X →₀ ℕ) (hE : ∀ x, E (ph x) = E x) (x : X)
    (hx : x ∈ E.support) : ∃ j, 1 ≤ j ∧ j ≤ E.support.card ∧ (ph ^ j) x = x := by
  have key : ∀ a b, a < b → b < E.support.card + 1 → (ph ^ a) x = (ph ^ b) x →
      ∃ j, 1 ≤ j ∧ j ≤ E.support.card ∧ (ph ^ j) x = x := by
    intro a b hab hb h
    refine ⟨b - a, by omega, by omega, ?_⟩
    have hb' : ph ^ b = ph ^ a * ph ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [hb', Equiv.Perm.mul_apply] at h
    exact ((ph ^ a).injective h).symm
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (E.support.card + 1)) (t := E.support) (f := fun i => (ph ^ i) x)
    (by simp) (by
      intro i _
      simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hx ⊢
      rw [finsupp_apply_perm_pow_of_invariant ph E hE]; exact hx)
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hj heq
  · exact key j i h hi heq.symm

theorem exists_finset_support_invariant_subset {X : Type} (ph : Equiv.Perm X)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) (m : ℕ) :
    ∃ U : Finset X, ∀ n ≤ m, ∀ E : X →₀ ℕ, (∀ x, E (ph x) = E x) → (E.sum fun _ a => a) = n →
      E.support ⊆ U := by
  refine ⟨(Finset.Icc 1 m).biUnion fun j => if h : 1 ≤ j then (hfin j h).toFinset else ∅, ?_⟩
  intro n hn E hE hdeg x hx
  obtain ⟨j, hj1, hj2, hjx⟩ := exists_perm_pow_eq_self_of_mem_support ph E hE x hx
  have := finsupp_card_support_le_sum E
  simp only [Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨j, ⟨hj1, by omega⟩, ?_⟩
  rw [dif_pos hj1, Set.Finite.mem_toFinset]
  exact hjx

theorem weightZeta_mul_eq_rescale {k X : Type} [Field k] (ph : Equiv.Perm X)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) (w : X → k) (a : k) :
    weightedOrbitZeta ph (fun x => a * w x) = PowerSeries.rescale a (weightedOrbitZeta ph w) := by
  ext m
  obtain ⟨U, hU⟩ := exists_finset_support_invariant_subset ph hfin m
  rw [PowerSeries.coeff_rescale, coeff_zetaW_eq_sum_finsuppAntidiag ph _ m U (fun E h1 h2 _ => hU m le_rfl E h1 h2),
    coeff_zetaW_eq_sum_finsuppAntidiag ph _ m U (fun E h1 h2 _ => hU m le_rfl E h1 h2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE => ?_
  simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag'] at hE
  unfold weightZetaTerm
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul, ← hE.1.1]
  congr 1
  unfold Finsupp.prod Finsupp.sum
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem map_weightZeta {k X : Type} [Field k] (ph : Equiv.Perm X)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite)
    (k' : Type) [Field k'] (io : k →+* k') (w : X → k) :
    PowerSeries.map io (weightedOrbitZeta ph w) = weightedOrbitZeta ph (io ∘ w) := by
  ext m
  obtain ⟨U, hU⟩ := exists_finset_support_invariant_subset ph hfin m
  rw [PowerSeries.coeff_map, coeff_zetaW_eq_sum_finsuppAntidiag ph _ m U (fun E h1 h2 _ => hU m le_rfl E h1 h2),
    coeff_zetaW_eq_sum_finsuppAntidiag ph _ m U (fun E h1 h2 _ => hU m le_rfl E h1 h2), map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [weightZetaTerm, Finsupp.prod, map_prod, map_pow]

theorem weightZeta_zero {k X : Type} [Field k] (ph : Equiv.Perm X) : weightedOrbitZeta ph (0 : X → k) = 1 := by
  ext m
  rw [coeff_zetaW_eq_sum_finsuppAntidiag ph (0 : X → k) m ∅ (fun E _ _ h => fun x hx => ((weightZetaTerm_ne _ E h x hx) rfl).elim),
    PowerSeries.coeff_one, Finset.finsuppAntidiag_empty]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos (rfl : (0:ℕ) = 0), if_pos (rfl : (0:ℕ) = 0)]
    have h0 : ∀ x : X, (0 : X →₀ ℕ) (ph x) = (0 : X →₀ ℕ) x := fun _ => rfl
    rw [Finset.filter_singleton, if_pos h0]
    simp [weightZetaTerm]
  · simp [hm]

theorem exists_eq_single_of_sum_eq_one {X : Type} (E : X →₀ ℕ) (h : (E.sum fun _ a => a) = 1) :
    ∃ x, E = Finsupp.single x 1 := by
  have hc : Multiset.card (Finsupp.toMultiset E) = 1 := by rw [Finsupp.card_toMultiset]; exact h
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 hc
  refine ⟨x, ?_⟩
  rw [← Multiset.toFinsupp_singleton]
  exact (Multiset.toFinsupp_eq_iff.2 hx.symm).symm

theorem coeff_one_weightZeta {k X : Type} [Field k] (ph : Equiv.Perm X) (w : X → k) :
    PowerSeries.coeff 1 (weightedOrbitZeta ph w) = ∑ᶠ x ∈ Function.fixedPoints ⇑ph, w x := by
  rw [coeff_zetaW_eq_finsum]
  symm
  apply finsum_mem_eq_of_bijOn (fun x => Finsupp.single x 1)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx' : ph x = x := hx
      refine ⟨fun y => ?_, by simp⟩
      have hiff : (x = ph y) ↔ (x = y) :=
        ⟨fun h => ph.injective (hx'.trans h), fun h => by subst h; exact hx'.symm⟩
      simp only [Finsupp.single_apply, hiff]
    · intro x _ y _ h
      simpa using Finsupp.single_left_injective one_ne_zero h
    · rintro E ⟨hE, hdeg⟩
      obtain ⟨x, rfl⟩ := exists_eq_single_of_sum_eq_one E hdeg
      refine ⟨x, ?_, rfl⟩
      have h := hE x
      simp only [Finsupp.single_apply] at h
      by_contra hne
      rw [if_neg (fun e => hne e.symm)] at h
      exact zero_ne_one h
  · intro x _; simp [weightZetaTerm]

end G
end PadicSections
