import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem tDiv_apply_place (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
    (D : HDiv k F) (W : HPlace k F) : tDiv k D W.1 = D W := by
  show Finsupp.mapDomain (fun W : HPlace k F => W.1) D W.1 = D W
  exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => Subtype.ext h) D W

theorem tDiv_apply_top (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
    (D : HDiv k F) : tDiv k D ⊤ = 0 := by
  show Finsupp.mapDomain (fun W : HPlace k F => W.1) D ⊤ = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨W, hW⟩
  exact W.2.2 hW

theorem isPrincipalValuationDivisor_iff_mem_prin : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k →
    IsFunField k F → (∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V) →
    (∀ (W : HPlace k F) (f : F) (m : ℤ), f ≠ 0 →
      (HasOrderAtValuationSubring W.1 f m ↔ ∀ t : F, IsUnif W t → W.1.valuation f = W.1.valuation t ^ m)) →
    ∀ D : HDiv k F, IsPrincipalValuationDivisor₂ (tDiv k D) ↔ D ∈ Prin k F := by
  intro k F _ _ _ _ _ hk hord D
  constructor
  · rintro ⟨-, f, hf, hV⟩
    refine ⟨f, hf, fun W t ht => ?_⟩
    have h1 := hV W.1 W.2.2
    rw [tDiv_apply_place] at h1
    exact (hord W f (D W) hf).1 h1 t ht
  · rintro ⟨f, hf, hD⟩
    refine ⟨tDiv_apply_top k D, f, hf, fun V hV => ?_⟩
    have h := tDiv_apply_place k D (tPl k V (hk V) hV)
    change tDiv k D V = _ at h
    rw [h]
    exact (hord (tPl k V (hk V) hV) f _ hf).2 (hD _)

end G
end PadicSections
