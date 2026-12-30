import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.BirationalForm
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRings.ReductionStatement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRings.SemilinearReduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Lemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.FixedCuspReduction

noncomputable section

namespace PadicSections
namespace G
namespace PointFromGoodReduction

open B HR SecGH TowerReductionStatements SecGc

def IntOver {F : Type} [Field F] (R : Set F) (z : F) : Prop :=
  ∃ P : Polynomial F, P.Monic ∧ (∀ i, P.coeff i ∈ Subring.closure R) ∧ P.eval z = 0

def IntegralElementsLift {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (p l : ℕ) (S : Fin 0 → HPlace (HE.Cl K) L) (t : L) (u : ValuationSubring (HE.Cl K))
    (W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)))
    {L' A' : Type} [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
    (S' : Fin 0 → HPlace (HR.kF (K := K) p) L')
    (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S')) : Prop :=
  ∀ (ht : algebraMap L (twT (HE.Cl K) L A l (Set.range S)) t ∈ W) (z : twT (HR.kF (K := K) p) L' A' l (Set.range S')),
    IntOver (Set.range (fun c : HR.kF (K := K) p =>
        algebraMap L' (twT (HR.kF (K := K) p) L' A' l (Set.range S')) (algebraMap _ L' c)) ∪ {r ⟨_, ht⟩}) z →
    ∃ b : W, IntOver (ioT L A l S '' (u : Set (HE.Cl K)) ∪
        {algebraMap L (twT (HE.Cl K) L A l (Set.range S)) t}) (b : twT (HE.Cl K) L A l (Set.range S)) ∧ r b = z

def GaussRingLiftStatement : Prop :=
  ∀ (p l g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin 0 → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₄ : Set (ValuationSubring K), S₄.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₄ →
  ∀ W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), GaussT l _ u t W →
    (∀ W' : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), GaussT l _ u t W' → W' = W) →
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
    (S' : Fin 0 → HPlace (HR.kF (K := K) p) L')
    (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S')),
    IsGoodTowerReduction p l g S W S' r be → IntegralElementsLift p l S t u W S' r ∧ IntegralElementsLift p l S t⁻¹ u W S' r

def AuxiliaryStatement₃ : Prop :=
  ∀ (p l g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin 0 → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₃ : Set (ValuationSubring K), S₃.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₃ →
  ∀ W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), GaussT l _ u t W →
    (∀ W' : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), GaussT l _ u t W' → W' = W) →
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
    (S' : Fin 0 → HPlace (HR.kF (K := K) p) L')
    (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S')),
    IsGoodTowerReduction p l g S W S' r be → IntegralElementsLift p l S t u W S' r → IntegralElementsLift p l S t⁻¹ u W S' r →
  ∀ (g₁ : HE.GK K) (σL : L ≃+* L), (∀ c : HE.Cl K, σL (algebraMap _ L c) = algebraMap _ L (g₁ c)) →
    σL t = t → (∀ a : HE.Cl K, g₁ a ∈ u ↔ a ∈ u) →
  ∀ gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S),
    (∀ y : L, gh (algebraMap L _ y) = algebraMap L _ (σL y)) →
  ∀ phb : twT (HR.kF (K := K) p) L' A' l (Set.range S') ≃+* twT (HR.kF (K := K) p) L' A' l (Set.range S'),
    (∀ (a : W) (h : gh a ∈ W), r ⟨gh a, h⟩ = phb (r a)) →
  ∀ V : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), V.comap (ioT L A l S) = u →
    (∀ y ∈ V, ∃ c : kF (K := K) p, V.valuation (y - ioT L A l S (c : HE.Cl K)) < 1) →
    (∀ y, gh y ∈ V ↔ y ∈ V) →
  ∃ Wr : towerPlace (HR.kF (K := K) p) L' A' l (Set.range S'), FixesTowerPlace phb Wr

theorem exists_sepT_of_action {p g : ℕ} (hp : p.Prime) (ka : Type) {K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    {S : Fin 0 → HPlace (HE.Cl K) L} (hC : IsHyperbolicCurveData (HE.Cl K) L A g S) {mA : HE.GK K → L ≃+* L}
    (hA : CurveWithGaloisAction.IsCompatibleGaloisAction S mA) : ∃ t : L, IsSeparatingTranscendental₂ (K := K) t ∧ ∀ g₁, mA g₁ t = t := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (HE.Cl K) L).injective p
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have hL : B.IsFunField (HE.Cl K) L := hC.1
  obtain ⟨x0, hx0, -⟩ := exists_separating_transcendental₂ hL
  exact FixedSeparatingElement₂.descend p hL mA (FiniteOrbitFixedElement.exists_fixed mA hA.1 hA.2.2.1 hL.2.2 x0 hx0)

theorem noncuspidal_of_cuspFree {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Fin 0 → HPlace k L) (W : towerPlace k L A l (Set.range S)) : IsNoncuspidalTowerPlace l S W := by
  rintro ⟨V, ⟨i, -⟩, -⟩
  exact i.elim0

theorem ne_top_of {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}
    (h : HE.below u ≠ HE.below (⊤ : ValuationSubring (HE.Cl K))) : u ≠ ⊤ := by
  rintro rfl; exact h rfl

theorem pointConditionOfLocal_of_specialisation (hAA0 : GaussRingReduction.GaussRingUniqueExtension₂) (hLi : GaussRingLiftStatement) (hSp : AuxiliaryStatement₃) : PointConditionOfLocal := by
  intro p l g hp hl hpl ka K _ _ _ _ _ hK L A _ _ _ _ S hC mA hA s hs PL hLoc
  obtain ⟨t, htS, htf⟩ := exists_sepT_of_action hp ka hC hA
  obtain ⟨S₀, hS₀, hAA⟩ := hAA0 p l 0 g hp hl hpl ka K hK L A S
    hC t htS
  obtain ⟨S₃, hS₃, hSp'⟩ := hSp p l g hp hl hpl ka K hK L A S hC t htS
  obtain ⟨S₄, hS₄, hLi'⟩ := hLi p l g hp hl hpl ka K hK L A S hC t htS
  refine ⟨S₀ ∪ S₃ ∪ S₄ ∪ {HE.below (⊤ : ValuationSubring (HE.Cl K))},
    ((hS₀.union hS₃).union hS₄).union (Set.finite_singleton _), ?_⟩
  rintro u ⟨huPL, hub⟩
  have hu : u ≠ ⊤ := ne_top_of (fun h => hub (Or.inr h))
  have hu0 : HE.below u ∉ S₀ := fun h => hub (Or.inl (Or.inl (Or.inl h)))
  have hu3 : HE.below u ∉ S₃ := fun h => hub (Or.inl (Or.inl (Or.inr h)))
  have hu4 : HE.below u ∉ S₄ := fun h => hub (Or.inl (Or.inr h))
  obtain ⟨d, hd, g₀, hFr, V, hVu, hVres, hVs⟩ := hLoc u huPL
  obtain ⟨W, hG, huniq, L', A', _, _, _, _, S', r, be, hR⟩ := hAA u hu hu0
  obtain ⟨-, phb, hcomp, hkeep, hconj, hfr, -⟩ := SemilinearGaussReduction.semilinear_automorphism_reduction p l 0 g hp hl hpl ka K hK L A
    S hC t u W hu hG huniq L' A' S' r be hR g₀ (mA g₀) (hA.2.1 g₀) (fun i => i.elim0) (htf g₀) hFr.2.1
    (s g₀) (hs.2.1 g₀)
  obtain ⟨Wr, hWr⟩ := hSp' u hu hu3 W hG huniq L' A' S' r be hR
    (hLi' u hu hu4 W hG huniq L' A' S' r be hR).1
    (hLi' u hu hu4 W hG huniq L' A' S' r be hR).2 g₀ (mA g₀) (hA.2.1 g₀) (htf g₀)
    hFr.2.1 (s g₀) (hs.2.1 g₀) phb hcomp V hVu hVres hVs
  refine ⟨d, hd, g₀, hFr, L', A', inferInstance, inferInstance, inferInstance, inferInstance, S', hR.1,
    be.symm, fun i => i.elim0, phb, hfr d hFr (PlaceFrobeniusOrbits.orbit_fin hA.1 hA.2.2.1 g₀), hkeep, ?_, Wr,
    noncuspidal_of_cuspFree l S' Wr, hWr⟩
  intro τ τ' hτ x
  let σ'' := FixedCuspReduction.conjTowerAut (mA g₀) (s g₀) (hs.2.1 g₀) (be.symm τ)
  have h1 : twIsConj (s g₀) (be.symm τ) σ'' := fun y => rfl
  have h2 := hconj _ _ h1
  have h3 : be σ'' = τ' := by
    ext y
    rw [h2 y, hτ y, be.apply_symm_apply]
  have h4 : be.symm τ' = σ'' := by rw [← h3]; exact be.symm_apply_apply σ''
  rw [h4]
  show s g₀ ((be.symm τ) ((s g₀).symm (s g₀ x))) = _
  rw [RingEquiv.symm_apply_apply]

end PointFromGoodReduction
end G
end PadicSections
