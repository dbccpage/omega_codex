import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.TransversalCoordinates
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition

section gen
variable {R : Type} [CommRing R] {N : ℕ}

def unitriangularMulEntry (γ x : Tri N → R) (p : Tri N) : R := (mT γ * mT x) p.1.1 p.1.2

def brT (γ x : Tri N → R) (p : Tri N) : R :=
  x p + ∑ l : Fin N, if h : p.1.1 < l ∧ l < p.1.2 then γ ⟨(p.1.1, l), h.1⟩ * x ⟨(l, p.1.2), h.2⟩ else 0

lemma unitriangularMulEntry_eq_add (γ x : Tri N → R) (p : Tri N) : unitriangularMulEntry γ x p = γ p + brT γ x p := by
  rw [unitriangularMulEntry, mul_entry, brT]; ring

lemma mulEntryRemainder_eq_of_eq_lower_height (γ γ' x : Tri N → R) (p : Tri N) (h : ∀ q, ht q < ht p → γ q = γ' q) : brT γ x p = brT γ' x p := by
  unfold brT; congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [h]; simp only [ht]; have a1 : p.1.1.val < l.val := hl.1; have a2 : l.val < p.1.2.val := hl.2; omega
  · rfl

lemma ht_lt (p : Tri N) : ht p < N := by simp only [ht]; have := p.1.2.isLt; omega

variable (S : Subring R) (Λ : Set R) (hΛ : ∀ a ∈ Λ, a ∈ S) (h0 : (0 : R) ∈ Λ) (D : Set R)
  (hD : ∀ s ∈ S, ∃! a, a ∈ Λ ∧ a + s ∈ D)
include hΛ h0 hD

lemma mulEntryRemainder_mem (γ x : Tri N → R) (hγ : ∀ p, γ p ∈ Λ) (hx : ∀ p, x p ∈ S) (p : Tri N) : brT γ x p ∈ S := by
  refine S.add_mem (hx p) (S.sum_mem fun l _ => ?_)
  split_ifs
  · exact S.mul_mem (hΛ _ (hγ _)) (hx _)
  · exact S.zero_mem

theorem exact_coord (x : Tri N → R) (hx : ∀ p, x p ∈ S) :
    ∃! γ : Tri N → R, (∀ p, γ p ∈ Λ) ∧ ∀ p, unitriangularMulEntry γ x p ∈ D := by
  have step : ∀ n, ∃ γ : Tri N → R, (∀ p, γ p ∈ Λ) ∧ ∀ p, ht p < n → unitriangularMulEntry γ x p ∈ D := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 0, fun _ => h0, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨γ, hγ, hγD⟩ := ih
      let a : Tri N → R := fun p => (hD _ (mulEntryRemainder_mem S Λ hΛ h0 D hD γ x hγ hx p)).exists.choose
      have ha : ∀ p, a p ∈ Λ ∧ a p + brT γ x p ∈ D := fun p =>
        (hD _ (mulEntryRemainder_mem S Λ hΛ h0 D hD γ x hγ hx p)).exists.choose_spec
      let γ' : Tri N → R := fun p => if ht p = n then a p else γ p
      have hb : ∀ p, ht p ≤ n → brT γ' x p = brT γ x p := fun p hp =>
        mulEntryRemainder_eq_of_eq_lower_height _ _ _ _ fun q hq => by simp only [γ']; rw [if_neg (by omega)]
      refine ⟨γ', fun p => ?_, fun p hp => ?_⟩
      · simp only [γ']; split_ifs; exacts [(ha p).1, hγ p]
      · rw [unitriangularMulEntry_eq_add, hb p (by omega)]
        by_cases hpn : ht p = n
        · simp only [γ', if_pos hpn]; exact (ha p).2
        · simp only [γ', if_neg hpn]; rw [← unitriangularMulEntry_eq_add]; exact hγD p (by omega)
  obtain ⟨γ, hγ, hγD⟩ := step N
  refine ⟨γ, ⟨hγ, fun p => hγD p (ht_lt p)⟩, fun γ₂ ⟨hγ₂, hγ₂D⟩ => ?_⟩
  funext p
  induction h : ht p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    have hb : brT γ₂ x p = brT γ x p := mulEntryRemainder_eq_of_eq_lower_height _ _ _ _ fun q hq => ih _ (h ▸ hq) q rfl
    have e1 := hγ₂D p; rw [unitriangularMulEntry_eq_add, hb] at e1
    have e2 := hγD p (ht_lt p); rw [unitriangularMulEntry_eq_add] at e2
    exact (hD _ (mulEntryRemainder_mem S Λ hΛ h0 D hD γ x hγ hx p)).unique ⟨hγ₂ p, e1⟩ ⟨hγ p, e2⟩
end gen
end ArtinGaloisProofs.OrbitalDecomposition
