import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem tGen_deg_one : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k →
    IsFunField k F → (∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V) →
    ∀ W : HPlace k F, W.deg = 1 := by
  intro k F _ _ _ hk hF _ W
  have := hk
  exact (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1 W

theorem tGen_ord : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k →
    IsFunField k F → (∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V) →
    ∀ (W : HPlace k F) (f : F) (m : ℤ), f ≠ 0 →
    (HasOrderAtValuationSubring W.1 f m ↔ ∀ t : F, IsUnif W t → W.1.valuation f = W.1.valuation t ^ m) := by
  intro k F _ _ _ hk hF _ W f m _
  have := hk
  constructor
  · rintro ⟨t0, h0, h0m, hf⟩ t ⟨ht, htm⟩
    have he : W.1.valuation t = W.1.valuation t0 := le_antisymm (h0m t ht) (htm t0 h0)
    rw [he, hf]
  · intro h
    obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k F hF).2.1 W
    exact ⟨t, ht.1, ht.2, h t ht⟩

theorem tGen_surj : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k →
    IsFunField k F → (∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V) →
    ∀ D : ValuationDivisor₂ F, D ⊤ = 0 → ∃ E : HDiv k F, tDiv k E = D := by
  intro k F _ _ _ _ _ hV D hD
  have hinj : Function.Injective (fun W : HPlace k F => W.1) := fun _ _ h => Subtype.ext h
  refine ⟨Finsupp.comapDomain (fun W : HPlace k F => W.1) D hinj.injOn, ?_⟩
  unfold tDiv
  rw [Finsupp.mapDomain.addMonoidHom_apply]
  apply Finsupp.mapDomain_comapDomain _ hinj
  intro V hVs
  have hne : V ≠ ⊤ := by
    rintro rfl
    exact (Finsupp.mem_support_iff.1 hVs) hD
  exact ⟨⟨V, hV V, hne⟩, rfl⟩

theorem tGen_deg : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k →
    IsFunField k F → (∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V) →
    ∀ D : HDiv k F, valuationSubringDivisorDegree (tDiv k D) = D.deg := by
  intro k F _ _ _ hk hF hV D
  unfold tDiv valuationSubringDivisorDegree HDiv.deg
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.sum_mapDomain_index (fun _ => rfl)
    (fun _ _ _ => rfl)]
  refine Finsupp.sum_congr fun W _ => ?_
  rw [tGen_deg_one k F hk hF hV W]
  simp

end G
end PadicSections

end
