import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialAction.GeneratorAction
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialActionDictionary
open ArtinGalois.Fam ArtinGalois.BlockPermutationLemmas MvPolynomial

variable {b : ℕ}

theorem card_fib (m : ℕ) (u : Finset (Fin (2 * b + 1))) (c1 c2 : Bool) :
    Fintype.card {a : Fin (2 * b + 1) // (decide (a.val < m), decide (a ∈ u)) = (c1, c2)} =
      if c2 then (u.filter fun a => decide (a.val < m) = c1).card
      else (Finset.univ.filter fun a : Fin (2 * b + 1) => decide (a.val < m) = c1).card -
        (u.filter fun a => decide (a.val < m) = c1).card := by
  rw [Fintype.card_subtype]
  cases c2
  · have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun a : Fin (2 * b + 1) => decide (a.val < m) = c1) (fun a => a ∈ u)
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have e1 : (Finset.univ.filter fun a : Fin (2 * b + 1) => decide (a.val < m) = c1 ∧ a ∈ u) =
        u.filter (fun a => decide (a.val < m) = c1) := by
      ext a; simp [and_comm]
    have e2 : (Finset.univ.filter fun a : Fin (2 * b + 1) => decide (a.val < m) = c1 ∧ ¬ a ∈ u) =
        Finset.univ.filter (fun a : Fin (2 * b + 1) => (decide (a.val < m), decide (a ∈ u)) = (c1, false)) := by
      ext a; simp [Prod.ext_iff]
    rw [e1, e2] at h
    simp only [Bool.false_eq_true, if_false]
    omega
  · simp only [if_true]
    congr 1
    ext a
    simp [Prod.ext_iff, and_comm]

theorem exists_parabolicWeyl_eq_map_of_card_eq (s t : Finset (Fin (2 * b + 1)))
    (h1 : (s.filter fun a => a.val < b + 1).card = (t.filter fun a => a.val < b + 1).card)
    (h2 : (s.filter fun a => ¬ a.val < b + 1).card = (t.filter fun a => ¬ a.val < b + 1).card) :
    ∃ p ∈ BlockPermutationGroup (2 * b + 1) (b + 1), t = s.map p.toEmbedding := by
  have hs : ∀ c1 : Bool, (s.filter fun a => decide (a.val < b + 1) = c1).card =
      (t.filter fun a => decide (a.val < b + 1) = c1).card := by
    intro c1; cases c1
    · simpa using h2
    · simpa using h1
  have hc : ∀ c : Bool × Bool,
      Fintype.card {a : Fin (2 * b + 1) // (decide (a.val < b + 1), decide (a ∈ s)) = c} =
      Fintype.card {a : Fin (2 * b + 1) // (decide (a.val < b + 1), decide (a ∈ t)) = c} := by
    rintro ⟨c1, c2⟩
    rw [card_fib, card_fib, hs c1]
  obtain ⟨E, hE⟩ : ∃ E : Fin (2 * b + 1) ≃ Fin (2 * b + 1),
      ∀ a, (decide ((E a).val < b + 1), decide (E a ∈ t)) = (decide (a.val < b + 1), decide (a ∈ s)) :=
    ⟨Equiv.ofFiberEquiv (f := fun a : Fin (2 * b + 1) => (decide (a.val < b + 1), decide (a ∈ s)))
      (g := fun a : Fin (2 * b + 1) => (decide (a.val < b + 1), decide (a ∈ t)))
      (fun c => Fintype.equivOfCardEq (hc c)), fun a =>
      Equiv.ofFiberEquiv_map (f := fun a : Fin (2 * b + 1) => (decide (a.val < b + 1), decide (a ∈ s)))
        (g := fun a : Fin (2 * b + 1) => (decide (a.val < b + 1), decide (a ∈ t)))
        (fun c => Fintype.equivOfCardEq (hc c)) a⟩
  have hW : ∀ a, ((E a : ℕ) < b + 1 ↔ (a : ℕ) < b + 1) := by
    intro a
    have := congrArg Prod.fst (hE a)
    simpa using this
  refine ⟨E, hW, ?_⟩
  ext x
  rw [Finset.mem_map_equiv]
  have := congrArg Prod.snd (hE (E.symm x))
  simp only [Equiv.apply_symm_apply, decide_eq_decide] at this
  exact this

theorem filter_map_parabolicWeyl {p : Equiv.Perm (Fin (2 * b + 1))} (hp : p ∈ BlockPermutationGroup (2 * b + 1) (b + 1))
    (s : Finset (Fin (2 * b + 1))) :
    ((s.map p.toEmbedding).filter fun a => a.val < b + 1) = (s.filter fun a => a.val < b + 1).map p.toEmbedding ∧
    ((s.map p.toEmbedding).filter fun a => ¬ a.val < b + 1) =
      (s.filter fun a => ¬ a.val < b + 1).map p.toEmbedding := by
  have h : ∀ a, ((p a : ℕ) < b + 1 ↔ (a : ℕ) < b + 1) := hp
  constructor
  · rw [Finset.filter_map]
    congr 1
    exact Finset.filter_congr fun a _ => h a
  · rw [Finset.filter_map]
    congr 1
    exact Finset.filter_congr fun a _ => by simp only [Function.comp, Equiv.coe_toEmbedding]; rw [h a]

theorem card_initialSegmentFinset (k : ℕ) (hk : k ≤ 2 * b + 1) : (initialSegmentFinset b k).card = k := by
  simp only [initialSegmentFinset]
  rw [Fin.card_filter_val_lt]
  omega

end ArtinGaloisProofs.MonomialActionDictionary
