import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GaussRingStatements
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionConstruction
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.InertiaLifting

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingUniqueExtension₃

open B TowerReductionStatements

def GaussRingHasUniqueExtension : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (F : Type) [Field F] [Algebra (HE.Cl K) F], B.IsFunField (HE.Cl K) F →
  ∀ t : F, Transcendental (HE.Cl K) t → Algebra.IsSeparable (IntermediateField.adjoin (HE.Cl K) {t}) F →
  ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
  ∀ V V' : ValuationSubring F, GrdGauss u t V → GrdGauss u t V' → V = V'

def FrattiniLayerValuationCriterion : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l n g : ℕ)
    (S : Fin n → HPlace k L), l.Prime → HasCurveCyclicQuotientCounts k L A l g S →
  ∃ N : IntermediateField L (twT k L A l (Set.range S)), FiniteDimensional L N ∧
    ∀ W : ValuationSubring (twT k L A l (Set.range S)),
      (∀ σ : towerGaloisGroup₂ k L A l (Set.range S),
        (W.comap σ.toRingEquiv.toRingHom).comap N.val.toRingHom = W.comap N.val.toRingHom) →
      IsGaloisStableTowerValuation W

def FiniteLayerIsFunctionField₂ : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A], B.IsFunField (HE.Cl K) L →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t → ∀ (l : ℕ) (S : Set (HPlace (HE.Cl K) L))
    (N : IntermediateField L (twT (HE.Cl K) L A l S)), FiniteDimensional L N →
    letI : Algebra (HE.Cl K) N := ((algebraMap L N).comp (algebraMap (HE.Cl K) L)).toAlgebra
    B.IsFunField (HE.Cl K) N ∧ Transcendental (HE.Cl K) (algebraMap L N t) ∧
      Algebra.IsSeparable (IntermediateField.adjoin (HE.Cl K) {algebraMap L N t}) N

end GaussRingUniqueExtension₃
end G
end PadicSections

namespace PadicSections
namespace G
namespace GaussRingUniqueExtension₃

open B TowerReductionStatements Polynomial

theorem val_one_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < V.valuation x := (Valuation.pos_iff _).2 hx
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ hpos]
    exact ⟨fun h => ⟨hx, h.le, h.ge⟩, fun h => le_antisymm h.2.1 h.2.2⟩

theorem val_one_comap {F E : Type} [Field F] [Field E] (g : F →+* E) (W : ValuationSubring E) (x : F) :
    (W.comap g).valuation x = 1 ↔ W.valuation (g x) = 1 := by
  rw [val_one_iff, val_one_iff, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    map_ne_zero_iff g g.injective]

theorem gaussL_grd {K L : Type} [Field K] [Field L] [Algebra (HE.Cl K) L] {u : ValuationSubring (HE.Cl K)}
    {t : L} {V : ValuationSubring L} (h : GaussL u t V) : GrdGauss u t V :=
  ⟨by ext c; exact h.1 c, fun P h1 h2 => by rw [aeval_def]; exact h.2 P h1 h2⟩

theorem grd_gaussL {K L : Type} [Field K] [Field L] [Algebra (HE.Cl K) L] {u : ValuationSubring (HE.Cl K)}
    {t : L} {V : ValuationSubring L} (h : GrdGauss u t V) : GaussL u t V :=
  ⟨fun c => by rw [← h.1]; rfl, fun P h1 h2 => by rw [← aeval_def]; exact h.2 P h1 h2⟩

end GaussRingUniqueExtension₃
end G
end PadicSections

namespace PadicSections
namespace G
namespace GaussRingUniqueExtension₃

open B TowerReductionStatements Polynomial

theorem gauss_layer {K L A : Type} [Field K] [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    {l : ℕ} {S : Set (HPlace (HE.Cl K) L)} (N : IntermediateField L (twT (HE.Cl K) L A l S))
    {u : ValuationSubring (HE.Cl K)} {t : L} {W : ValuationSubring (twT (HE.Cl K) L A l S)}
    (h : GaussL u t (W.comap (algebraMap L (twT (HE.Cl K) L A l S)))) :
    letI : Algebra (HE.Cl K) N := ((algebraMap L N).comp (algebraMap (HE.Cl K) L)).toAlgebra
    GrdGauss u (algebraMap L N t) (W.comap N.val.toRingHom) := by
  letI : Algebra (HE.Cl K) N := ((algebraMap L N).comp (algebraMap (HE.Cl K) L)).toAlgebra
  refine ⟨?_, fun P h1 h2 => ?_⟩
  · ext c
    exact h.1 c
  · have e : aeval (algebraMap L N t) P = algebraMap L N (P.eval₂ (algebraMap (HE.Cl K) L) t) := by
      rw [aeval_def, Polynomial.hom_eval₂]; rfl
    rw [e, val_one_comap]
    have := h.2 P h1 h2
    rw [val_one_comap] at this
    exact this

theorem gaussT_conj {K L A : Type} [Field K] [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    {l : ℕ} {S : Set (HPlace (HE.Cl K) L)} {u : ValuationSubring (HE.Cl K)} {t : L}
    {W : ValuationSubring (twT (HE.Cl K) L A l S)} (σ : towerGaloisGroup₂ (HE.Cl K) L A l S)
    (h : GaussL u t (W.comap (algebraMap L (twT (HE.Cl K) L A l S)))) :
    GaussL u t ((W.comap σ.toRingEquiv.toRingHom).comap (algebraMap L (twT (HE.Cl K) L A l S))) := by
  have e : (W.comap σ.toRingEquiv.toRingHom).comap (algebraMap L (twT (HE.Cl K) L A l S)) =
      W.comap (algebraMap L (twT (HE.Cl K) L A l S)) := by
    ext x
    simp only [ValuationSubring.mem_comap]
    change σ _ ∈ W ↔ _
    rw [AlgEquiv.commutes]
  rw [e]; exact h

theorem gaussSt_of (hO : GaussRingHasUniqueExtension) (hF : FrattiniLayerValuationCriterion) (hL : FiniteLayerIsFunctionField₂) (hG : GoodReductionOverClosure.GroupHypothesisOverClosure) :
    GoodReductionOverClosure.GaussRingStableOnTower := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK L A _ _ _ _ S hC t ht
  obtain ⟨N, hN, hfr⟩ := hF (HE.Cl K) L A l n g S hl (hG p l n g hp hl hpl hn ka K hK L A S hC)
  letI : Algebra (HE.Cl K) N := ((algebraMap L N).comp (algebraMap (HE.Cl K) L)).toAlgebra
  obtain ⟨hFF, hTr, hSep⟩ := hL p hp ka K hK L A hC.1 t ht l (Set.range S) N hN
  obtain ⟨S₀, hS₀, hone⟩ := hO p hp ka K hK N hFF (algebraMap L N t) hTr hSep
  refine ⟨S₀, hS₀, fun u hu hb => ⟨?_, fun W hW => hfr W fun σ => ?_⟩⟩
  · obtain ⟨V, hV⟩ := GrdGaussExCore_exists u t ht.1
    obtain ⟨W, hW⟩ := InertiaElementLift.exists_over (F' := twT (HE.Cl K) L A l (Set.range S)) V
    refine ⟨W, ?_⟩
    show GaussL u t (W.comap _)
    rw [hW]; exact grd_gaussL hV
  · exact hone u hu hb _ _ (gauss_layer N (gaussT_conj σ hW)) (gauss_layer N hW)

end GaussRingUniqueExtension₃
end G
end PadicSections
