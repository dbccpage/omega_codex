import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.NonspecialDivisor

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V
open Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_injective_places_ne [IsAlgClosed k] (hK : IsFunField k F) {g : ℕ} (W : Fin g → HPlace k F)
    (m : ℕ) : ∃ W' : Fin m → HPlace k F, Function.Injective W' ∧ ∀ j i, W' j ≠ W i := by
  have hinf := (CBaseT_base k F hK).2.2.2.2.1
  have h1 : (Set.range W)ᶜ.Infinite := (Set.finite_range W).infinite_compl
  have := h1.to_subtype
  let e := Infinite.natEmbedding ((Set.range W)ᶜ : Set (HPlace k F))
  refine ⟨fun j => (e j.val).1, fun a b hab => ?_, fun j i h => ?_⟩
  · exact Fin.ext (e.injective (Subtype.ext hab))
  · exact (e j.val).2 ⟨i, h.symm⟩

theorem exists_simplePoleFunction [IsAlgClosed k] (hK : IsFunField k F) {g : ℕ} (hg : IsGenus k F g)
    (W : Fin g → HPlace k F) (m : ℕ) (hm : 2 * g + 1 ≤ m) (W' : Fin m → HPlace k F) :
    ∃ tb ∈ LSp (∑ j, Finsupp.single (W' j) (1 : ℤ)),
      (∀ j, tb ∉ LSp (∑ j, Finsupp.single (W' j) (1 : ℤ) - Finsupp.single (W' j) 1)) ∧
      ∀ i i', tb ∉ (LSp (∑ j, Finsupp.single (W' j) (1 : ℤ) - Finsupp.single (W i) 1 -
        Finsupp.single (W i') 1) ⊔ Submodule.span k {(1 : F)} : Submodule k F) := by
  obtain ⟨-, -, -, -, -, hall, -⟩ := CBaseT_base k F hK
  have hfd := finiteDimensional_lSp_of_isGenus hg
  set G : HDiv k F := ∑ j, Finsupp.single (W' j) (1 : ℤ) with hG
  have hdG : HDiv.deg G = m := hDiv_deg_sum_single_one_eq_card hall W'
  have hrG := riemannRoch_finrank_LSp_of_isGenus hK hg G (by omega)
  let U : Fin m ⊕ (Fin g × Fin g) → Submodule k F := fun x => match x with
    | Sum.inl j => LSp (G - Finsupp.single (W' j) 1)
    | Sum.inr p => LSp (G - Finsupp.single (W p.1) 1 - Finsupp.single (W p.2) 1) ⊔
        Submodule.span k {(1 : F)}
  have hU : ∀ x, ¬ LSp G ≤ U x := by
    rintro (j | ⟨i, i'⟩)
    · show ¬ LSp G ≤ LSp (G - Finsupp.single (W' j) 1)
      haveI := hfd (G - Finsupp.single (W' j) 1)
      have hd : HDiv.deg (G - Finsupp.single (W' j) 1) = m - 1 := by
        rw [hDiv_deg_sub, hdG, hDiv_deg_single_eq_of_deg_one hall]
      have hr := riemannRoch_finrank_LSp_of_isGenus hK hg _ (by rw [hd]; omega)
      rw [hd] at hr
      rw [hdG] at hrG
      exact submodule_not_le_of_finrank_lt (by omega)
    · show ¬ LSp G ≤ (LSp (G - Finsupp.single (W i) 1 - Finsupp.single (W i') 1) ⊔
        Submodule.span k {(1 : F)} : Submodule k F)
      haveI := hfd (G - Finsupp.single (W i) 1 - Finsupp.single (W i') 1)
      have hd : HDiv.deg (G - Finsupp.single (W i) 1 - Finsupp.single (W i') 1) = m - 2 := by
        rw [hDiv_deg_sub, hDiv_deg_sub, hdG, hDiv_deg_single_eq_of_deg_one hall,
          hDiv_deg_single_eq_of_deg_one hall]; ring
      have hr := riemannRoch_finrank_LSp_of_isGenus hK hg _ (by rw [hd]; omega)
      rw [hd] at hr
      rw [hdG] at hrG
      have hs := finrank_sup_span_one_le (LSp (G - Finsupp.single (W i) 1 - Finsupp.single (W i') 1))
      exact submodule_not_le_of_finrank_lt (by omega)
  have hinfk : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨tb, htb, hav⟩ := exists_mem_forall_not_mem_submodule (LSp G) U hU
  exact ⟨tb, htb, fun j => hav (Sum.inl j), fun i i' => hav (Sum.inr (i, i'))⟩

end G
end PadicSections
