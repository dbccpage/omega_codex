import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.RelationStatements

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem uniformizer_valuation_zpow_le_of_le (V : B.HPlace ka K) {t : K} (ht : B.IsUnif V t) {m n : ℤ} (h : m ≤ n) :
    V.1.valuation t ^ n ≤ V.1.valuation t ^ m :=
  zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1.le h

theorem repartitionSpace_mono {D D' : B.HDiv ka K} (h : D ≤ D') : PadicSections.K.RrA D ≤ PadicSections.K.RrA D' := by
  intro a ha V t ht
  exact (ha V t ht).trans (uniformizer_valuation_zpow_le_of_le V ht (neg_le_neg (h V)))

theorem exists_smul_mem_repartitionSpace (hb : FunctionFieldBasicProperties ka K) (f : K) {D : B.HDiv ka K} {a : B.HPlace ka K → K}
    (ha : a ∈ PadicSections.K.RrA D) : ∃ D' : B.HDiv ka K, f • a ∈ PadicSections.K.RrA D' := by
  by_cases hf : f = 0
  · exact ⟨0, by rw [hf, zero_smul]; exact (PadicSections.K.RrA 0).zero_mem⟩
  obtain ⟨Df, hDf⟩ := hb.2.2.2.2.1 f hf
  refine ⟨D - Df, fun V t ht => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, hDf V t ht]
  have hv := B.Voc_unif_ne_zero V ht
  calc V.1.valuation t ^ Df V * V.1.valuation (a V)
      ≤ V.1.valuation t ^ Df V * V.1.valuation t ^ (-(D V)) := mul_le_mul_right (ha V t ht) _
    _ = V.1.valuation t ^ (-((D - Df) V)) := by
      rw [← zpow_add₀ hv]; congr 1; simp; ring

theorem mem_holds : Mem := by
  intro ka K _ _ _ hb
  refine ⟨fun x => ?_, fun b => ?_, fun ξ hξ => ?_⟩
  · obtain ⟨Dx, hDx⟩ := hb.2.2.2.2.2.2.2.2 x
    refine Submodule.subset_span (Set.mem_iUnion.2 ⟨-Dx, fun V t ht => ?_⟩)
    show V.1.valuation (((x : B.HPlace ka K → Kˣ) V : K)) ≤ V.1.valuation t ^ (-((-Dx) V))
    rw [hDx V t ht, Finsupp.neg_apply, neg_neg]
  · by_cases h0 : b = 0
    · rw [h0]
      exact (PadicSections.K.RepartitionSpace ka K).zero_mem
    · obtain ⟨Db, hDb⟩ := hb.2.2.2.2.1 b h0
      refine Submodule.subset_span (Set.mem_iUnion.2 ⟨-Db, fun V t ht => ?_⟩)
      show V.1.valuation b ≤ V.1.valuation t ^ (-((-Db) V))
      rw [hDb V t ht, Finsupp.neg_apply, neg_neg]
  · induction hξ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD⟩ := Set.mem_iUnion.1 hx
      exact ⟨D, hD⟩
    | zero => exact ⟨0, (PadicSections.K.RrA 0).zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨D1, h1⟩ := hx
      obtain ⟨D2, h2⟩ := hy
      exact ⟨D1 ⊔ D2, (PadicSections.K.RrA (D1 ⊔ D2)).add_mem (repartitionSpace_mono le_sup_left h1)
        (repartitionSpace_mono le_sup_right h2)⟩
    | smul f x _ hx =>
      obtain ⟨D, hD⟩ := hx
      exact exists_smul_mem_repartitionSpace hb f hD

end FunctionFieldLFunctionRoots
end G
end PadicSections
