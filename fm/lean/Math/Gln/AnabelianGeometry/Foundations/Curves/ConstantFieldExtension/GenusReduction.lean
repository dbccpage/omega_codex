import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.RiemannRochDimension

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

theorem constantExtension_genus_of_conorm (hD : ConormExistsSameDegree) (hI : ConstantExtensionLinearIndependent) (hS : ConormSectionsSpanned) (hCh : RiemannRochDimensionDrop) : BC0Gen := by
  intro ka K ka' K' _ _ _ _ _ _ _ _ _ m bl g hK hC hm hg
  have hF := constantExtension_card_places_above_eq_gcd ka K ka' K' m bl hK hC hm
  have hK' : IsFunField ka' K' := hC.2.1
  have hc := hC.2.2.1
  have hbl : ∀ y, (bl y).1 = y.1.comap (algebraMap K K') := hC.2.2.2.2
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
  haveI : Finite ka' := Nat.finite_of_card_ne_zero (by rw [hC.1]; exact pow_ne_zero _ (by omega))
  have hex : ∀ V : HPlace ka K, ∃ u : Kˣ, IsUnif V (u : K) := by
    intro V
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK V
    have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
    exact ⟨Units.mk0 t ht0, ht⟩
  let pi : HPlace ka K → Kˣ := fun V => (hex V).choose
  have hpi : ∀ V, IsUnif V (pi V : K) := fun V => (hex V).choose_spec
  have hu : ∀ y, IsUnif y (algebraMap K K' (pi (bl y) : K)) := fun y =>
    ((hF (bl y)).2 y rfl).2 _ (hpi _)
  have hI' := hI ka K ka' K' m bl hK hC hm
  have key : ∀ (D : HDiv ka K), FiniteDimensional ka (LSp D) → ∃ E : HDiv ka' K',
      (∀ y, E y = D (bl y)) ∧ E.deg = D.deg ∧ FiniteDimensional ka' (LSp E) ∧
        Module.finrank ka' (LSp E) = Module.finrank ka (LSp D) := by
    intro D hfd
    obtain ⟨E, hE, hdeg⟩ := hD ka K ka' K' m bl hK hC hm D
    have heq : LSp E = Submodule.span ka' (algebraMap K K' '' (LSp D : Set K)) :=
      le_antisymm (hS ka K ka' K' m bl hK hC hm D E hE)
        (span_image_riemannRochSpace_le hc bl hbl pi hpi hu D E hE)
    exact ⟨E, hE, hdeg, finrank_riemannRochSpace_conorm_eq hc hI' D E heq⟩
  refine ⟨fun D' => ?_, ?_⟩
  · let Dn : HDiv ka K := Finsupp.onFinset (D'.support.image bl)
      (fun x => ∑ y ∈ D'.support.filter (fun y => bl y = x), |D' y|) (by
        intro x hx
        obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        rw [Finset.mem_filter] at hy
        exact Finset.mem_image.2 ⟨y, hy.1, hy.2⟩)
    obtain ⟨hfd, hle⟩ := hg.1 Dn
    obtain ⟨E, hE, hdeg, hfdE, hrk⟩ := key Dn hfd
    have hDE : D' ≤ E := by
      intro y
      rw [hE]
      change D' y ≤ ∑ z ∈ D'.support.filter (fun z => bl z = bl y), |D' z|
      by_cases hy : y ∈ D'.support
      · have hmem : y ∈ D'.support.filter (fun z => bl z = bl y) := Finset.mem_filter.2 ⟨hy, rfl⟩
        calc D' y ≤ |D' y| := le_abs_self _
          _ ≤ _ := Finset.single_le_sum (f := fun z => |D' z|) (fun z _ => abs_nonneg _) hmem
      · rw [Finsupp.notMem_support_iff.1 hy]
        exact Finset.sum_nonneg fun z _ => abs_nonneg _
    obtain ⟨hfd', hrk'⟩ := hCh ka' K' hK' D' E hDE hfdE
    refine ⟨hfd', ?_⟩
    rw [hrk, hdeg] at hrk'
    linarith
  · obtain ⟨D0, hD0⟩ := hg.2
    obtain ⟨E, -, hdeg, -, hrk⟩ := key D0 (hg.1 D0).1
    exact ⟨E, by rw [hdeg, hrk, hD0]⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
