import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GaussRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ReducedTowerOverConstants
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GoodReductionAlmostAll

open B TowerReductionStatements

def GaussGoodReductionExists : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
  ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField u) Fb)
    (R : GoodReductionWithPlaces (HE.Cl K) u L Fb (Set.range S)), R.Gr.genus = g ∧ GaussL u t R.Gr.A ∧
    ∀ V : ValuationSubring L, GaussL u t V → V = R.Gr.A

def TowerOverGoodReduction : Prop :=
  ∀ (l n g : ℕ), l.Prime →
  ∀ (E F A : Type) [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A] (O : ValuationSubring E)
    (S : Fin n → HPlace E F), IsClosedEquicharRankOneValuedField E O → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    HR.IsHyperbolicCurveData E F A g S →
  ∀ (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (R : GoodReductionWithPlaces E O F Fb (Set.range S)),
    R.Gr.genus = g →
  ∃ W : ValuationSubring (twT E F A l (Set.range S)),
    W.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A ∧
    (∀ W' : ValuationSubring (twT E F A l (Set.range S)),
      W'.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A → W' = W) ∧
    HasReducedTowerAt l n g E F A S O W

def ClosureValuationRingsMeet : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ →
    IsClosedEquicharRankOneValuedField (HE.Cl K) u ∧ ((l : IsLocalRing.ResidueField u) ≠ 0)

theorem goodReduction_almost_all_of_base_tower (hB : GaussGoodReductionExists) (hT : TowerOverGoodReduction) (hC : ClosureValuationRingsMeet) : GaussRingUniqueExtension₂ := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK L A _ _ _ _ S hC' t ht
  obtain ⟨S₀, hS₀, hb⟩ := hB p l n g hp hl hpl hn ka K hK L A S hC' t ht
  refine ⟨S₀, hS₀, fun u hu hbu => ?_⟩
  obtain ⟨Fb, i1, i2, R, hg, hGa, hUq⟩ := hb u hu hbu
  obtain ⟨hCS, hl0⟩ := hC p l hp hl hpl ka K hK u hu
  obtain ⟨W, hWc, hWu, hTail⟩ := hT l n g hl (HE.Cl K) L A u S hCS hl0 hC' Fb R hg
  have hGT : ∀ W', GaussT l _ u t W' → W' = W := fun W' hW' =>
    hWu W' (hUq _ hW')
  have hW : GaussT l _ u t W := by
    show GaussL u t (W.comap _)
    rw [hWc]; exact hGa
  have hov : TowerValuationLiesOver u W := fun c => hW.1 c
  have hst : IsGaloisStableTowerValuation W := by
    intro σ y
    have e : W.comap σ.toRingEquiv.toRingHom = W := by
      apply hWu
      rw [← hWc]
      ext x
      simp only [ValuationSubring.mem_comap]
      change σ _ ∈ W ↔ _
      rw [AlgEquiv.commutes]
    have h3 : σ y ∈ W ↔ y ∈ W.comap σ.toRingEquiv.toRingHom := by
      rw [ValuationSubring.mem_comap]; rfl
    rw [h3, e]
  obtain ⟨L', A', j1, j2, j3, j4, S', r, be, hR⟩ :=
    ReducedTowerOverConstants.resTr_holds p l n g hp hl hpl hn ka K hK L A S hC' u hu W hov hst hTail
  exact ⟨W, hW, hGT, L', A', j1, j2, j3, j4, S', r, be, hR⟩

def GaussRingUniqueDefectless : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
  ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField u) Fb)
    (G : V.GoodRed (HE.Cl K) u L Fb), G.NoDefect ∧ G.genus = g ∧ GaussL u t G.A ∧
    ∀ V : ValuationSubring L, GaussL u t V → V = G.A

def GoodReductionOfMarkedCurve : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₁ : Set (ValuationSubring K), S₁.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₁ →
  ∀ (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField u) Fb] (G : V.GoodRed (HE.Cl K) u L Fb),
    G.NoDefect → G.genus = g → GaussL u t G.A →
    ∃ R : GoodReductionWithPlaces (HE.Cl K) u L Fb (Set.range S), R.Gr = G

theorem base_of (h12 : GaussRingUniqueDefectless) (h3 : GoodReductionOfMarkedCurve) : GaussGoodReductionExists := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK L A _ _ _ _ S hC t ht
  obtain ⟨S₀, hS₀, h0⟩ := h12 p l n g hp hl hpl hn ka K hK L A S hC t ht
  obtain ⟨S₁, hS₁, h1⟩ := h3 p l n g hp hl hpl hn ka K hK L A S hC t ht
  refine ⟨S₀ ∪ S₁, hS₀.union hS₁, fun u hu hb => ?_⟩
  obtain ⟨Fb, i1, i2, G, hnd, hg, hGa, hU⟩ := h0 u hu (fun h => hb (Or.inl h))
  obtain ⟨R, hR⟩ := h1 u hu (fun h => hb (Or.inr h)) Fb G hnd hg hGa
  subst hR
  exact ⟨Fb, i1, i2, R, hg, hGa, hU⟩

theorem goodReduction_almost_all_of_gauss_unique (h0 : ClosureValuationRingsMeet) (h12 : GaussRingUniqueDefectless) (h3 : GoodReductionOfMarkedCurve) (h4 : TowerOverGoodReduction) : GaussRingUniqueExtension₂ :=
  goodReduction_almost_all_of_base_tower (base_of h12 h3) h4 h0

end GoodReductionAlmostAll
end G
end PadicSections
