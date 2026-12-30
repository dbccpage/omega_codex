import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.AlgebraProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_generators_separating_places (hF : IsFunField k F) (gs : Finset F) (T₀ : Finset (HPlace k F)) :
    ∃ (q : ℕ) (b : Fin q → F) (P : Finset (HPlace k F)), T₀ ⊆ P ∧
      (∀ x ∈ gs, x ∈ Algebra.adjoin k (Set.range b)) ∧
      (∀ Q : HPlace k F, Q ∉ P → ∀ s, b s ∈ Q.1) ∧
      (∀ Q ∈ P, ∃ a ∈ Algebra.adjoin k (Set.range b), a ∉ Q.1) ∧
      (∀ Q Q' : HPlace k F, Q ∉ P → Q' ∉ P → Q ≠ Q' →
        ∃ s, ValueAtPlace₂ hF Q (b s) ≠ ValueAtPlace₂ hF Q' (b s)) := by
  classical
  obtain ⟨g, hfin, hrr⟩ := exists_genus_riemannRoch_large_degree₂ hF
  obtain ⟨-, hunif, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨P, M, hT, hPne, hM, hgs⟩ := exists_large_divisor_containing_functions hF gs T₀ g
  set D₀ : HDiv k F := ∑ Q' ∈ P, Finsupp.single Q' (M : ℤ) with hD₀
  have hdeg : 2 * (g : ℤ) + 1 ≤ HDiv.deg D₀ := by
    rw [hD₀, deg_sum_single_const hF]
    have : 1 ≤ P.card := Finset.card_pos.2 hPne
    have : (M : ℤ) ≤ (M : ℤ) * P.card := le_mul_of_one_le_right (by positivity) (by exact_mod_cast this)
    omega
  have hD₀Q : ∀ Q, D₀ Q = if Q ∈ P then (M : ℤ) else 0 := fun Q => sum_single_const_apply Q
  haveI := hfin D₀
  let bb := Module.finBasis k (LSp D₀)
  let b : Fin (Module.finrank k (LSp D₀)) → F := fun s => (bb s : F)
  have hbL : ∀ s, b s ∈ LSp D₀ := fun s => (bb s).2
  have hLA : ∀ h ∈ LSp D₀, h ∈ Algebra.adjoin k (Set.range b) := by
    intro h hh
    have e : h = ∑ s, (bb.repr (⟨h, hh⟩ : LSp D₀) s) • b s := by
      have := congrArg Subtype.val (bb.sum_repr (⟨h, hh⟩ : LSp D₀))
      rw [Submodule.coe_sum] at this
      simpa [b] using this.symm
    rw [e]
    exact Subalgebra.sum_mem _ fun s _ =>
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self s)) _
  have hreg : ∀ Q : HPlace k F, Q ∉ P → ∀ h ∈ LSp D₀, h ∈ Q.1 := by
    intro Q hQ h hh
    rw [mem_riemannRochSpace_iff_inL₃] at hh
    obtain ⟨t, ht⟩ := hunif Q
    have := hh Q t ht
    rw [hD₀Q, if_neg hQ, neg_zero, zpow_zero] at this
    exact (Q.1.valuation_le_one_iff _).1 this
  refine ⟨_, b, P, hT, fun x hx => hLA x (hgs x hx), fun Q hQ s => hreg Q hQ _ (hbL s), ?_, ?_⟩
  · intro Q hQ
    obtain ⟨h, hh1, hh2⟩ := exists_mem_riemannRochSpace_notMem_sub_single₂ hF D₀ Q hfin hrr (by omega)
    obtain ⟨t, ht, hv⟩ := valuation_gt_of_notMem_riemannRochSpace_sub_single hh1 hh2
    refine ⟨h, hLA h hh1, fun hm => ?_⟩
    have h1 : Q.1.valuation h ≤ 1 := (Q.1.valuation_le_one_iff _).2 hm
    rw [hD₀Q, if_pos hQ] at hv
    have h2 : (1 : _) ≤ Q.1.valuation t ^ (-((M : ℤ) - 1)) := by
      have := zpow_le_zpow_of_le_one_of_ne_zero₂ (PadicSections.B.Voc_unif_ne_zero Q ht) ht.1.le (m := -((M : ℤ) - 1)) (m' := 0)
        (by omega)
      rwa [zpow_zero] at this
    exact absurd (lt_of_le_of_lt h2 hv) (not_lt.2 h1)
  · intro Q Q' hQ hQ' hne
    set E : HDiv k F := D₀ - Finsupp.single Q 1
    have hEd : 2 * (g : ℤ) ≤ HDiv.deg E := by
      rw [deg_sub_single_one hF]; omega
    obtain ⟨h, hh1, hh2⟩ := exists_mem_riemannRochSpace_notMem_sub_single₂ hF E Q' hfin hrr hEd
    obtain ⟨t', ht', hv⟩ := valuation_gt_of_notMem_riemannRochSpace_sub_single hh1 hh2
    have hEQ' : E Q' = 0 := by
      simp only [E, Finsupp.sub_apply, hD₀Q, if_neg hQ', Finsupp.single_apply, if_neg hne]
      simp
    rw [hEQ'] at hv
    norm_num at hv
    have le_preimage_slice_box : E ≤ D₀ := by
      intro V; simp only [E, Finsupp.sub_apply]
      have : (0 : ℤ) ≤ Finsupp.single Q 1 V := by
        rw [Finsupp.single_apply]; split_ifs <;> omega
      omega
    have hhD : h ∈ LSp D₀ := riemannRochSpace_mono₇ le_preimage_slice_box hh1
    have hmQ : h ∈ Q.1 := hreg Q hQ h hhD
    have hmQ' : h ∈ Q'.1 := hreg Q' hQ' h hhD
    have hev : ValueAtPlace₂ hF Q h = 0 := by
      apply valueAtPlace₂_eq hF Q
      rw [map_zero, sub_zero]
      rw [mem_riemannRochSpace_iff_inL₃] at hh1
      obtain ⟨t, ht⟩ := hunif Q
      have := hh1 Q t ht
      have e2 : E Q = -1 := by
        simp only [E, Finsupp.sub_apply, hD₀Q, if_neg hQ, Finsupp.single_eq_same]; simp
      rw [e2] at this
      norm_num at this
      exact lt_of_le_of_lt this ht.1
    have hev' : ValueAtPlace₂ hF Q' h ≠ 0 := by
      intro h0
      have := valueAtPlace₂_spec hF Q' hmQ'
      rw [h0, map_zero, sub_zero] at this
      exact absurd (ht'.2 h this) (not_le.2 hv)
    by_contra hall
    push Not at hall
    have hA : ∀ a ∈ Algebra.adjoin k (Set.range b), ValueAtPlace₂ hF Q a = ValueAtPlace₂ hF Q' a := by
      intro a ha
      have hQa := mem_place_of_mem_adjoin Q (Set.range b) (by rintro _ ⟨s, rfl⟩; exact hreg Q hQ _ (hbL s))
      have hQa' := mem_place_of_mem_adjoin Q' (Set.range b) (by rintro _ ⟨s, rfl⟩; exact hreg Q' hQ' _ (hbL s))
      let φ := ValueAtPlaceAlgHom hF Q _ hQa
      let φ' := ValueAtPlaceAlgHom hF Q' _ hQa'
      have key : ∀ (x : F) (hx : x ∈ Algebra.adjoin k (Set.range b)), φ ⟨x, hx⟩ = φ' ⟨x, hx⟩ := by
        intro x hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hall s
        | algebraMap c =>
          have e : (⟨algebraMap k F c, Subalgebra.algebraMap_mem _ c⟩ :
            Algebra.adjoin k (Set.range b)) = algebraMap k _ c := rfl
          rw [e, AlgHom.commutes, AlgHom.commutes]
        | add x y hx hy ihx ihy =>
          have e : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : Algebra.adjoin k (Set.range b)) =
            ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
          rw [e, map_add, map_add, ihx, ihy]
        | mul x y hx hy ihx ihy =>
          have e : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : Algebra.adjoin k (Set.range b)) =
            ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
          rw [e, map_mul, map_mul, ihx, ihy]
      exact key a ha
    exact hev' (by rw [← hA h (hLA h hhD), hev])

end G
end PadicSections

end
