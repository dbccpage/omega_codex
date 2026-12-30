import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.CountableModel
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.CountableClosedSubfield

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionModelExists

open B UltralimitFunctionField

theorem c0 : UltralimitFunctionField.C0 := by
  intro KK F _ _ _ hKK hF Y Z hY hZ
  have := hKK
  have hF0 := hF
  obtain ⟨⟨G, hG⟩, ⟨x, hxt, hxalg⟩, hKKc⟩ := hF
  set S : Set F := (G : Set F) ∪ {x} with hSdef
  set E := IntermediateField.adjoin KK ({x} : Set F) with hE
  have hnt : ∀ V : HPlace KK F, ∃ a : F, a ∉ V.1 := by
    intro V
    by_contra h
    simp only [not_exists, not_not] at h
    exact V.2.2 (eq_top_iff.2 fun a _ => h a)
  choose aF haF using hnt
  have hSt : IntermediateField.adjoin KK S = ⊤ :=
    eq_top_iff.2 (hG ▸ IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
  have hV : ∀ V : HPlace KK F, ∃ C : Finset KK,
      aF V ∈ Subfield.closure (algebraMap KK F '' (C : Set KK) ∪ S) := fun V =>
    ConstantExtensionSmallField.fin_supp S (by rw [hSt]; trivial)
  choose CV hCV using hV
  have hcf : ∀ (g : F) (n : ℕ), ∃ C : Finset KK,
      (((minpoly E g).coeff n : E) : F) ∈
        Subfield.closure (algebraMap KK F '' (C : Set KK) ∪ ({x} : Set F)) := fun g n =>
    ConstantExtensionSmallField.fin_supp {x} ((minpoly E g).coeff n).2
  choose Cc hCc using hcf
  set C0 : Set KK := Y ∪ (⋃ V ∈ Z, (CV V : Set KK)) ∪ (⋃ g ∈ (G : Set F), ⋃ n : ℕ, (Cc g n : Set KK))
    with hC0
  have hC0c : C0.Countable := by
    refine (hY.union (hZ.biUnion fun V _ => (CV V).countable_toSet)).union ?_
    exact (G.countable_toSet).biUnion fun g _ => Set.countable_iUnion fun n => (Cc g n).countable_toSet
  obtain ⟨k, hkac, hkc, hC0k, hkalg⟩ := ConstantExtensionSmallField.ex_k1 C0 hC0c
  have towerBaseModel : IsScalarTower k KK F := inferInstance
  have hkF : ∀ c : k, algebraMap k F c = algebraMap KK F c := fun c => rfl
  set F1 := IntermediateField.adjoin k S with hF1
  have hmemC : ∀ c ∈ C0, algebraMap KK F c ∈ F1 := fun c hc =>
    F1.algebraMap_mem (⟨c, hC0k hc⟩ : k)
  have hcl : ∀ (C : Finset KK), (C : Set KK) ⊆ C0 →
      Subfield.closure (algebraMap KK F '' (C : Set KK) ∪ S) ≤ F1.toSubfield := by
    intro C hC
    rw [Subfield.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | h)
    · exact hmemC c (hC hc)
    · exact IntermediateField.subset_adjoin k S h
  have haV : ∀ V ∈ Z, aF V ∈ F1 := fun V hVZ =>
    hcl (CV V) (fun c hc => Or.inl (Or.inr (Set.mem_biUnion hVZ hc))) (hCV V)
  have hGF1 : ∀ g ∈ (G : Set F), g ∈ F1 := fun g hg =>
    IntermediateField.subset_adjoin k S (Or.inl hg)
  have hxF1 : x ∈ F1 := IntermediateField.subset_adjoin k S (Or.inr rfl)
  have hFtop : IntermediateField.adjoin k ({y : F1 | (y : F) ∈ S}) = ⊤ := by
    refine eq_top_iff.2 fun y hy0 => ?_
    clear hy0
    obtain ⟨y, hy⟩ := y
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => exact IntermediateField.subset_adjoin k _ (show (z : F) ∈ S from hz)
    | algebraMap c => exact IntermediateField.algebraMap_mem _ c
    | add a b ha hb iha ihb => exact add_mem iha ihb
    | inv a ha iha => exact inv_mem iha
    | mul a b ha hb iha ihb => exact mul_mem iha ihb
  have hS1f : ({y : F1 | (y : F) ∈ S}).Finite :=
    ((G.finite_toSet.union (Set.finite_singleton x)).preimage Subtype.val_injective.injOn)
  set x1 : F1 := ⟨x, hxF1⟩ with hx1
  set K2 := IntermediateField.adjoin k ({x1} : Set F1) with hK2
  have tK2 : IsScalarTower K2 F1 F := inferInstance
  have hGint : ∀ g ∈ (G : Set F), ∀ hg : g ∈ F1, IsIntegral K2 (⟨g, hg⟩ : F1) := by
    intro g hgG hg
    have hgE : IsIntegral E g := (hxalg.isAlgebraic g).isIntegral
    have hPm : ((minpoly E g).map (algebraMap E F)).Monic := (minpoly.monic hgE).map _
    have hlift : (minpoly E g).map (algebraMap E F) ∈ Polynomial.lifts (algebraMap K2 F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      have hc := hCc g n
      have hle : Subfield.closure (algebraMap KK F '' (Cc g n : Set KK) ∪ ({x} : Set F)) ≤
          (K2.toSubfield).map (algebraMap F1 F) := by
        rw [Subfield.closure_le]
        rintro _ (⟨c, hc, rfl⟩ | h)
        · have hck : c ∈ k := hC0k (Or.inr (Set.mem_biUnion hgG (Set.mem_iUnion.2 ⟨n, hc⟩)))
          exact ⟨algebraMap k F1 ⟨c, hck⟩, K2.algebraMap_mem _, rfl⟩
        · rw [Set.mem_singleton_iff] at h
          subst h
          exact ⟨x1, IntermediateField.mem_adjoin_simple_self k x1, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hle hc
      exact ⟨⟨w, hw⟩, hwe⟩
    obtain ⟨q, hqP, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hPm
    have hi : IsIntegral K2 (algebraMap F1 F ⟨g, hg⟩) := by
      refine ⟨q, hqm, ?_⟩
      rw [← Polynomial.eval_map, hqP, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval E g
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom K2 F1 F)
      (fun a b h => (algebraMap F1 F).injective h)).1 hi
  have hgenIntegral : ∀ y ∈ ({y : F1 | (y : F) ∈ S}), IsIntegral K2 y := by
    rintro ⟨y, hy⟩ (hyG | hyx)
    · exact hGint y hyG hy
    · rw [Set.mem_singleton_iff] at hyx
      have hyx1 : (⟨y, hy⟩ : F1) = x1 := Subtype.ext hyx
      rw [hyx1]
      exact isIntegral_algebraMap (x := (⟨x1, IntermediateField.mem_adjoin_simple_self k x1⟩ : K2))
  have hK2alg : Algebra.IsAlgebraic K2 F1 := by
    constructor
    intro y
    have hT : Algebra.IsAlgebraic K2 (IntermediateField.adjoin K2 ({y : F1 | (y : F) ∈ S})) :=
      IntermediateField.isAlgebraic_adjoin hgenIntegral
    have hle : IntermediateField.adjoin k ({y : F1 | (y : F) ∈ S}) ≤
        (IntermediateField.adjoin K2 ({y : F1 | (y : F) ∈ S})).restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin K2 _)
    rw [hFtop] at hle
    have hy : y ∈ IntermediateField.adjoin K2 ({y : F1 | (y : F) ∈ S}) := hle trivial
    exact (hT.isAlgebraic ⟨y, hy⟩).algHom (IntermediateField.adjoin K2 _).val
  have hfun : IsFunField k F1 := by
    refine ⟨IntermediateField.fg_def.2 ⟨_, hS1f, hFtop⟩, ⟨x1, ?_, hK2alg⟩, ?_⟩
    · intro h
      exact hxt ((h.algHom (IsScalarTower.toAlgHom k F1 F)).extendScalars
        (algebraMap k KK).injective)
    · intro a ha
      have h1 : IsAlgebraic KK (algebraMap F1 F a) :=
        (ha.algHom (IsScalarTower.toAlgHom k F1 F)).extendScalars (algebraMap k KK).injective
      obtain ⟨c, hc⟩ := hKKc _ h1
      have h2 : IsAlgebraic k c := by
        refine (isAlgebraic_algebraMap_iff (R := k) (algebraMap KK F).injective).1 ?_
        rw [hc]
        exact ha.algHom (IsScalarTower.toAlgHom k F1 F)
      exact ⟨⟨c, hkalg c h2⟩, Subtype.ext hc⟩
  have htopKK : IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤ := by
    refine eq_top_iff.2 (hG ▸ IntermediateField.adjoin.mono _ _ _ ?_)
    intro g hg
    exact ⟨⟨g, hGF1 g hg⟩, rfl⟩
  refine ⟨k, F1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    ⟨hkac, hKK, hfun, hF0, htopKK, ⟨x1, hxt⟩⟩, hkc, ?_, ?_⟩
  · intro y hy
    exact ⟨⟨y, hC0k (Or.inl (Or.inl hy))⟩, rfl⟩
  · intro V hVZ hoff
    exact haF V (hoff ⟨aF V, haV V hVZ⟩)

end ConstantExtensionModelExists
end G
end PadicSections
