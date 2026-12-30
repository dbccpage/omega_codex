import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CharacterFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.PolesUnderSums

open NumberField IsDedekindDomain RamanujanSelberg Complex Filter
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderPoleCount
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

lemma sum_boole {α : Type} (J : Multiset α) (P : α → Prop) :
    (J.map fun e => if P e then (1 : ℂ) else 0).sum = ((J.filter P).card : ℂ) := by
  induction J using Multiset.induction_on with
  | empty => simp
  | cons a J ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
    split_ifs <;> simp [add_comm]

lemma card_cover {α β : Type} (J : Multiset α) (G : Finset β) (R : β → α → Prop) (P : α → Prop)
    (h : ∀ e ∈ J, P e → ∃ g ∈ G, R g e) :
    (J.filter P).card ≤ ∑ g ∈ G, (J.filter (R g)).card := by
  induction J using Multiset.induction_on with
  | empty => simp
  | cons a J ih =>
    have ih' := ih fun e he hP => h e (Multiset.mem_cons_of_mem he) hP
    simp only [Multiset.filter_cons]
    have hsum : ∑ g ∈ G, ((if R g a then {a} else 0) + J.filter (R g)).card =
        ∑ g ∈ G, (if R g a then 1 else 0) + ∑ g ∈ G, (J.filter (R g)).card := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro g _
      split_ifs <;> simp [add_comm]
    rw [hsum]
    split_ifs with hPa
    · obtain ⟨g0, hg0, hR⟩ := h a (by simp) hPa
      have : 1 ≤ ∑ g ∈ G, (if R g a then 1 else 0) := by
        calc 1 = (if R g0 a then 1 else 0) := by simp [hR]
          _ ≤ _ := Finset.single_le_sum (f := fun g => if R g a then 1 else 0) (fun _ _ => Nat.zero_le _) hg0
      simp only [Multiset.card_add, Multiset.card_singleton]
      omega
    · simp only [zero_add]; omega

end GeneralLinearForms.Proofs₂.PrimeOrderPoleCount
