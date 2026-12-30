import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.Reduction
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace RefinedSolutionUniqueness

open B TowerReductionStatements ReductionAlongGoodPlaces ReductionCoefficientVectors FrattiniFrame

def CfG (k : Type) [Field k] {L' A' : Type} [Field L'] [Field A'] [Algebra k L'] [Algebra L' A'] {n : ℕ}
    (S' : Fin n → HPlace k L') {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (F : Subgroup E) (l m e j B : ℕ) [Fintype (F ⧸ frattiniSeries₂ F l m)]
    (rh : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer k L' A' l m (Set.range S') ≃ₐ[k] MarkedCurveModel.frattiniLayer k L' A' l m (Set.range S'))) :
    MvPolynomial (Option (MarkedCurveModel.frameNormalFormIndex B (F ⧸ frattiniSeries₂ F l m))) k :=
  MarkedCurveModel.frameChowForm (MarkedCurveModel.layerCusps k L' A' l m (Set.range S')) (MarkedCurveModel.layerTorsionSupport k L' A' l m (Set.range S') j) e rh B

def FinsuppCoefficientVectorExistence : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F), MarkedCurveModel.IsMarkedCurve p l g S F c al →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∀ (m e j B : ℕ), 1 ≤ m → ∀ [Fintype (F ⧸ frattiniSeries₂ F l m)],
  ∃ (y : (Option (MarkedCurveModel.frameNormalFormIndex B (F ⧸ frattiniSeries₂ F l m)) →₀ ℕ) →₀ HE.Cl K) (S₁ : Set (ValuationSubring K)),
    S₁.Finite ∧ ReducesToFrameCoefficients p F l g S al t m e j B y S₁

def GoodPlaceCardBound : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F), MarkedCurveModel.IsMarkedCurve p l g S F c al →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t → ∀ (m j : ℕ),
  ∃ (B₀ : ℕ) (S₁ : Set (ValuationSubring K)), S₁.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₁ →
  ∀ (W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)))
    (Lu Au : Type) [Field Lu] [Field Au] [Algebra (HR.kF (K := K) p) Lu] [Algebra Lu Au]
    (Su : Fin n → HPlace (HR.kF (K := K) p) Lu) (r : W →+* twT (HR.kF (K := K) p) Lu Au l (Set.range Su))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) Lu Au l (Set.range Su)),
    RedAt p l g S t u W Su r be → (MarkedCurveModel.layerTorsionSupport (HR.kF (K := K) p) Lu Au l m (Set.range Su) j).card ≤ B₀

def MarkedCurveOfGoodReduction : Prop :=
  GaussRingUniqueExtension₂ →
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker)
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L),
  CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L A S al mA → MarkedCurveModel.IsMarkedCurve p l g S π.ker c al

def TowerIsoCoefficientTransport : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (F : Subgroup E),
  ∀ (Lu Au : Type) [Field Lu] [Field Au] [Algebra k Lu] [Algebra Lu Au] (Su : Fin n → HPlace k Lu)
    (alu : towerGaloisGroup₂ k Lu Au l (Set.range Su) ≃ₜ* F),
  ∀ (Lv Av : Type) [Field Lv] [Field Av] [Algebra k Lv] [Algebra Lv Av] (Sv : Fin n → HPlace k Lv)
    (alv : towerGaloisGroup₂ k Lv Av l (Set.range Sv) ≃ₜ* F),
  ∀ (th : twT k Lu Au l (Set.range Su) ≃+* twT k Lv Av l (Set.range Sv)) (si : k ≃+* k),
    (∀ x : k, th (algebraMap Lu _ (algebraMap k Lu x)) = algebraMap Lv _ (algebraMap k Lv (si x))) →
    (∀ y : Lu, ∃ y' : Lv, th (algebraMap Lu _ y) = algebraMap Lv _ y') →
    (∀ y' : Lv, ∃ y : Lu, th (algebraMap Lu _ y) = algebraMap Lv _ y') →
    (∀ (i : Fin n) (Wp : towerPlace k Lu Au l (Set.range Su)), twOverSet k Lu {Su i} _ Wp.1 →
      twOverSet k Lv {Sv i} _ (Wp.1.comap th.symm.toRingHom)) →
    (∀ (σ : towerGaloisGroup₂ k Lu Au l (Set.range Su)) (σ' : towerGaloisGroup₂ k Lv Av l (Set.range Sv)),
      (∀ x, σ' x = th (σ (th.symm x))) → alv σ' = alu σ) →
  ∀ (m e j B : ℕ), 1 ≤ m → ∀ [Fintype (F ⧸ frattiniSeries₂ F l m)]
    (rh : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer k Lu Au l m (Set.range Su) ≃ₐ[k] MarkedCurveModel.frattiniLayer k Lu Au l m (Set.range Su)))
    (rh₂ : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer k Lv Av l m (Set.range Sv) ≃ₐ[k] MarkedCurveModel.frattiniLayer k Lv Av l m (Set.range Sv))),
    MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini alu m) rh → MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini alv m) rh₂ →
    ∀ d, (CfG k Sv F l m e j B rh₂).coeff d = si ((CfG k Su F l m e j B rh).coeff d)

def LimitCoefficientEqReduction : Prop := ForAllGoodPlaceSequences fun p l n g ka K _ _ _ _ _ L A _ _ _ _ S t U R =>
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F), MarkedCurveModel.IsMarkedCurve p l g S F c al →
  ∀ (io : HE.Cl K →+* ConstantUltrapower p K U) (Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A'),
    IsClosureReductionHom R io → IsTowerReductionHom R Rm →
  ∀ (Sf As : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf] [Field As] [Algebra Sf As]
    (iota : Sf →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R.L') (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf)
    (J : As →+* UltralimitFunctionField.UP U R.A') (θ : L →+* Sf) (jA : A →+* As)
    (rh : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)),
    LimAt R io Rm Sf As iota pl J θ jA → LimMark R F c al Sf As iota pl J θ jA rh →
  ∀ (m e j B : ℕ), 1 ≤ m → ∀ [Fintype (F ⧸ frattiniSeries₂ F l m)]
    (y : (Option (MarkedCurveModel.frameNormalFormIndex B (F ⧸ frattiniSeries₂ F l m)) →₀ ℕ) → HE.Cl K) (S₁ : Set (ValuationSubring K)),
    S₁.Finite → ReducesToFrameCoefficients p F l g S al t m e j B y S₁ →
  ∀ ρs : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer (ConstantUltrapower p K U) Sf As l m (Set.range (Sst R Sf pl)) ≃ₐ[ConstantUltrapower p K U]
      MarkedCurveModel.frattiniLayer (ConstantUltrapower p K U) Sf As l m (Set.range (Sst R Sf pl))),
    MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini (rh.trans al) m) ρs →
    (MarkedCurveModel.layerTorsionSupport (ConstantUltrapower p K U) Sf As l m (Set.range (Sst R Sf pl)) j).card ≤ B →
    ∀ d, (CfG (ConstantUltrapower p K U) (Sst R Sf pl) F l m e j B ρs).coeff d = io (y d)

def FrameCoefficientsRelatedPos (p l g : ℕ) {n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (F : Subgroup E)
    {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L) (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (t : L)
    {L₂ A₂ : Type} [Field L₂] [Field A₂] [Algebra (HE.Cl K) L₂] [Algebra L₂ A₂]
    (S₂ : Fin n → HPlace (HE.Cl K) L₂) (al₂ : towerGaloisGroup₂ (HE.Cl K) L₂ A₂ l (Set.range S₂) ≃ₜ* F) (t₂ : L₂)
    (T₀ : Set (ValuationSubring K)) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ T₀ →
  ∀ (W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)))
    (Lu Au : Type) [Field Lu] [Field Au] [Algebra (HR.kF (K := K) p) Lu] [Algebra Lu Au]
    (Su : Fin n → HPlace (HR.kF (K := K) p) Lu) (r : W →+* twT (HR.kF (K := K) p) Lu Au l (Set.range Su))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) Lu Au l (Set.range Su)),
    RedAt p l g S t u W Su r be →
  ∀ (W₂ : ValuationSubring (twT (HE.Cl K) L₂ A₂ l (Set.range S₂)))
    (Lv Av : Type) [Field Lv] [Field Av] [Algebra (HR.kF (K := K) p) Lv] [Algebra Lv Av]
    (Sv : Fin n → HPlace (HR.kF (K := K) p) Lv) (r₂ : W₂ →+* twT (HR.kF (K := K) p) Lv Av l (Set.range Sv))
    (be₂ : towerGaloisGroup₂ (HE.Cl K) L₂ A₂ l (Set.range S₂) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) Lv Av l (Set.range Sv)),
    RedAt p l g S₂ t₂ u W₂ Sv r₂ be₂ →
  ∃ si : HR.kF (K := K) p ≃+* HR.kF (K := K) p,
  ∀ (m e j B : ℕ), 1 ≤ m → ∀ [Fintype (F ⧸ frattiniSeries₂ F l m)]
    (rh : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lu Au l m (Set.range Su) ≃ₐ[HR.kF (K := K) p]
      MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lu Au l m (Set.range Su)))
    (rh₂ : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lv Av l m (Set.range Sv) ≃ₐ[HR.kF (K := K) p]
      MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lv Av l m (Set.range Sv))),
    MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini (be.symm.trans al) m) rh → MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini (be₂.symm.trans al₂) m) rh₂ →
    (MarkedCurveModel.layerTorsionSupport (HR.kF (K := K) p) Lu Au l m (Set.range Su) j).card ≤ B →
    (MarkedCurveModel.layerTorsionSupport (HR.kF (K := K) p) Lv Av l m (Set.range Sv) j).card ≤ B →
    ∀ d, (FrameCoefficientAt p F l Sv m e j B rh₂).coeff d = si ((FrameCoefficientAt p F l Su m e j B rh).coeff d)

def PlaceSequenceExistence : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ S₀ : Set (ValuationSubring K), S₀.Finite →
  ∃ u : ℕ → ValuationSubring (HE.Cl K), (∀ i, u i ≠ ⊤ ∧ HE.below (u i) ∉ S₀) ∧
    Pairwise fun i j => HE.below (u i) ≠ HE.below (u j)

def LimitIsoFromReductions : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A'] (S' : Fin n → HPlace (HE.Cl K) L')
    (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* F),
  MarkedCurveModel.IsMarkedCurve p l g S F c al → MarkedCurveModel.IsMarkedCurve p l g S' F c al' →
  ∀ (t : L) (t' : L'), IsSeparatingTranscendental₂ (K := K) t → IsSeparatingTranscendental₂ (K := K) t' →
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
  ∀ (R : RedSeq (A := A) p l g S t) (R' : RedSeq (A := A') p l g S' t'), (∀ i, R'.u i = R.u i) →
  ∀ (io : HE.Cl K →+* ConstantUltrapower p K U) (Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A')
    (Rm' : twT (HE.Cl K) L' A' l (Set.range S') →+* UltralimitFunctionField.UP U R'.A'),
    IsClosureReductionHom R io → IsClosureReductionHom R' io → IsTowerReductionHom R Rm → IsTowerReductionHom R' Rm' →
  ∀ (Sf As : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf] [Field As] [Algebra Sf As]
    (iota : Sf →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R.L') (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf)
    (J : As →+* UltralimitFunctionField.UP U R.A') (θ : L →+* Sf) (jA : A →+* As)
    (rh : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)),
    LimAt R io Rm Sf As iota pl J θ jA → LimMark R F c al Sf As iota pl J θ jA rh →
  ∀ (Sf' As' : Type) [Field Sf'] [Algebra (ConstantUltrapower p K U) Sf'] [Field As'] [Algebra Sf' As']
    (iota' : Sf' →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R'.L')
    (pl' : (∀ i, HPlace (HR.kF (K := K) p) (R'.L' i)) → HPlace (ConstantUltrapower p K U) Sf')
    (J' : As' →+* UltralimitFunctionField.UP U R'.A') (θ' : L' →+* Sf') (jA' : A' →+* As')
    (rh' : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf' As' l (Set.range (Sst R' Sf' pl')) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
    LimAt R' io Rm' Sf' As' iota' pl' J' θ' jA' → LimMark R' F c al' Sf' As' iota' pl' J' θ' jA' rh' →
  ∀ (ths : ∀ i, twT (HR.kF (K := K) p) (R.L' i) (R.A' i) l (Set.range (R.S' i)) ≃+*
      twT (HR.kF (K := K) p) (R'.L' i) (R'.A' i) l (Set.range (R'.S' i)))
    (sis : ℕ → (HR.kF (K := K) p ≃+* HR.kF (K := K) p)),
    (∀ i (x : HR.kF (K := K) p), ths i (algebraMap (R.L' i) _ (algebraMap _ (R.L' i) x)) =
      algebraMap (R'.L' i) _ (algebraMap _ (R'.L' i) (sis i x))) →
    (∀ i (y : R.L' i), ∃ y' : R'.L' i, ths i (algebraMap (R.L' i) _ y) = algebraMap (R'.L' i) _ y') →
    (∀ i (y' : R'.L' i), ∃ y : R.L' i, ths i (algebraMap (R.L' i) _ y) = algebraMap (R'.L' i) _ y') →
    (∀ i (c' : Fin n) (Wp : towerPlace (HR.kF (K := K) p) (R.L' i) (R.A' i) l (Set.range (R.S' i))),
      twOverSet (HR.kF (K := K) p) (R.L' i) {R.S' i c'} _ Wp.1 →
      twOverSet (HR.kF (K := K) p) (R'.L' i) {R'.S' i c'} _ (Wp.1.comap (ths i).symm.toRingHom)) →
    (∀ i (σ : towerGaloisGroup₂ (HR.kF (K := K) p) (R.L' i) (R.A' i) l (Set.range (R.S' i)))
      (σ' : towerGaloisGroup₂ (HR.kF (K := K) p) (R'.L' i) (R'.A' i) l (Set.range (R'.S' i))),
      (∀ x, σ' x = ths i (σ ((ths i).symm x))) → al' ((R'.be i).symm σ') = al ((R.be i).symm σ)) →
  ∃ (et : ConstantUltrapower p K U ≃+* ConstantUltrapower p K U) (Th : As ≃+* As'),
    (∀ cs : ℕ → HR.kF (K := K) p, et (UltralimitFunctionField.mk U cs) = UltralimitFunctionField.mk U (fun i => sis i (cs i))) ∧
    (∀ x : ConstantUltrapower p K U, Th (algebraMap Sf As (algebraMap _ Sf x)) = algebraMap Sf' As' (algebraMap _ Sf' (et x))) ∧
    (∀ x : As, x ∈ Set.range (algebraMap Sf As) ↔ Th x ∈ Set.range (algebraMap Sf' As')) ∧
    (∀ c', FamilyLimitIsomorphism.CarriesPlace₄ Th (Sst R Sf pl c') (Sst R' Sf' pl' c')) ∧
    ∀ (σ : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)))
      (σ' : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf' As' l (Set.range (Sst R' Sf' pl'))),
      (∀ (y : twT (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)))
        (y' : twT (ConstantUltrapower p K U) Sf' As' l (Set.range (Sst R' Sf' pl'))),
        (y' : As') = Th (y : As) → ((σ' y' : twT _ _ _ l _) : As') = Th ((σ y : twT _ _ _ l _) : As)) →
      al' (rh' σ') = al (rh σ)

def LimitAutomorphismOnCoefficients : Prop := ForAllGoodPlaceSequences fun p l n g ka K _ _ _ _ _ L A _ _ _ _ S t U R =>
  ∀ (io : HE.Cl K →+* ConstantUltrapower p K U), IsClosureReductionHom R io →
  ∀ (sis : ℕ → (HR.kF (K := K) p ≃+* HR.kF (K := K) p)) (et : ConstantUltrapower p K U ≃+* ConstantUltrapower p K U),
    (∀ cs : ℕ → HR.kF (K := K) p, et (UltralimitFunctionField.mk U cs) = UltralimitFunctionField.mk U (fun i => sis i (cs i))) →
  ∀ x x' : HE.Cl K, (∀ᶠ i in (U : Filter ℕ), x ∈ R.u i ∧ x' ∈ R.u i ∧ ∃ c' : HR.kF (K := K) p,
      (R.u i).valuation (x - c') < 1 ∧ (R.u i).valuation (x' - (sis i c' : HE.Cl K)) < 1) →
    et (io x) = io x'

def ModelOverConstantsOfVector : Prop := ForAllGoodPlaceSequences fun p l n g ka K _ _ _ _ _ L A _ _ _ _ S t U R =>
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F), MarkedCurveModel.IsMarkedCurve p l g S F c al →
  ∀ (io : HE.Cl K →+* ConstantUltrapower p K U) (Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A'),
    IsClosureReductionHom R io → IsTowerReductionHom R Rm →
  ∀ (Sf As : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf] [Field As] [Algebra Sf As]
    (iota : Sf →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R.L') (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf)
    (J : As →+* UltralimitFunctionField.UP U R.A') (θ : L →+* Sf) (jA : A →+* As)
    (rh : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)),
    LimAt R io Rm Sf As iota pl J θ jA → LimMark R F c al Sf As iota pl J θ jA rh →
  ∀ (m e j B gN : ℕ), 1 ≤ m → ∀ [Fintype (F ⧸ frattiniSeries₂ F l m)]
    (ρs : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer (ConstantUltrapower p K U) Sf As l m (Set.range (Sst R Sf pl)) ≃ₐ[ConstantUltrapower p K U]
      MarkedCurveModel.frattiniLayer (ConstantUltrapower p K U) Sf As l m (Set.range (Sst R Sf pl)))),
    MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini (rh.trans al) m) ρs → MarkedCurveModel.IsGoodFrattiniLevel l g m e j gN (Sst R Sf pl) F c ρs →
    (MarkedCurveModel.layerTorsionSupport (ConstantUltrapower p K U) Sf As l m (Set.range (Sst R Sf pl)) j).card ≤ B →
  ∀ y : (Option (MarkedCurveModel.frameNormalFormIndex B (F ⧸ frattiniSeries₂ F l m)) →₀ ℕ) → HE.Cl K,
    (∀ d, (CfG (ConstantUltrapower p K U) (Sst R Sf pl) F l m e j B ρs).coeff d = io (y d)) →
    (∀ d, y d ∈ HR.kF (K := K) p) → CurveSolutionUniqueness.HasModel p L S

def VectorsRelatedByFrobeniusPower : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (ι : Type) (y y' : ι → HE.Cl K) (i₀ : ι), y i₀ ∉ HR.kF (K := K) p →
    (∀ s : Finset ι, ∃ T₀ : Set (ValuationSubring K), T₀.Finite ∧
      ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ T₀ →
      ∃ si : HR.kF (K := K) p ≃+* HR.kF (K := K) p, ∀ i ∈ s, y i ∈ u ∧ y' i ∈ u ∧
        ∃ c : HR.kF (K := K) p, u.valuation (y i - c) < 1 ∧ u.valuation (y' i - (si c : HE.Cl K)) < 1) →
  ∃ e : ℕ, (∀ i, y' i = y i ^ (p ^ e)) ∨ (∀ i, y i = y' i ^ (p ^ e))

def AutomorphismLiftsToTower : Prop :=
  ∀ (p l n g : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F)
    (S : Fin n → HPlace k L) (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F), MarkedCurveModel.IsMarkedCurve p l g S F c al →
  ∀ si : k ≃+* k,
    (∀ (m e j B gN : ℕ), 1 ≤ m → ∀ [Fintype (F ⧸ frattiniSeries₂ F l m)]
      (rh : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer k L A l m (Set.range S) ≃ₐ[k] MarkedCurveModel.frattiniLayer k L A l m (Set.range S))),
      MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini al m) rh → MarkedCurveModel.IsGoodFrattiniLevel l g m e j gN S F c rh →
      (MarkedCurveModel.layerTorsionSupport k L A l m (Set.range S) j).card ≤ B →
      ∀ d, si ((CfG k S F l m e j B rh).coeff d) = (CfG k S F l m e j B rh).coeff d) →
  ∃ gh : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S),
    (∀ x : k, gh (algebraMap L _ (algebraMap k L x)) = algebraMap L _ (algebraMap k L (si x))) ∧
    (∀ y : L, ∃ y' : L, gh (algebraMap L _ y) = algebraMap L _ y') ∧
    (∀ y' : L, ∃ y : L, gh (algebraMap L _ y) = algebraMap L _ y') ∧ HR.KeepsS l S gh ∧
    ∃ f : F, ∀ σ σ' : towerGaloisGroup₂ k L A l (Set.range S), twIsConj gh σ σ' → al σ' = f * al σ * f⁻¹

def LimitIsoDescendsToTowers : Prop := LimitIsoExtension →
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A'] (S' : Fin n → HPlace (HE.Cl K) L')
    (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* F),
  HR.IsHyperbolicCurveData (HE.Cl K) L A g S → HR.IsHyperbolicCurveData (HE.Cl K) L' A' g S' →
  MarkedCurveModel.IsMarkedCurve p l g S F c al → MarkedCurveModel.IsMarkedCurve p l g S' F c al' →
  ∀ (t : L) (t' : L'), IsSeparatingTranscendental₂ (K := K) t → IsSeparatingTranscendental₂ (K := K) t' →
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
  ∀ (R : RedSeq (A := A) p l g S t) (R' : RedSeq (A := A') p l g S' t'), (∀ i, R'.u i = R.u i) →
  ∀ (io : HE.Cl K →+* ConstantUltrapower p K U) (Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A')
    (Rm' : twT (HE.Cl K) L' A' l (Set.range S') →+* UltralimitFunctionField.UP U R'.A'),
    IsClosureReductionHom R io → IsClosureReductionHom R' io → IsTowerReductionHom R Rm → IsTowerReductionHom R' Rm' →
  ∀ (Sf As : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf] [Field As] [Algebra Sf As]
    (iota : Sf →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R.L') (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf)
    (J : As →+* UltralimitFunctionField.UP U R.A') (θ : L →+* Sf) (jA : A →+* As)
    (rh : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)),
    LimAt R io Rm Sf As iota pl J θ jA → LimMark R F c al Sf As iota pl J θ jA rh →
  ∀ (Sf' As' : Type) [Field Sf'] [Algebra (ConstantUltrapower p K U) Sf'] [Field As'] [Algebra Sf' As']
    (iota' : Sf' →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R'.L')
    (pl' : (∀ i, HPlace (HR.kF (K := K) p) (R'.L' i)) → HPlace (ConstantUltrapower p K U) Sf')
    (J' : As' →+* UltralimitFunctionField.UP U R'.A') (θ' : L' →+* Sf') (jA' : A' →+* As')
    (rh' : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf' As' l (Set.range (Sst R' Sf' pl')) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
    LimAt R' io Rm' Sf' As' iota' pl' J' θ' jA' → LimMark R' F c al' Sf' As' iota' pl' J' θ' jA' rh' →
  ∀ (e : ℕ) (ψ : ConstantUltrapower p K U ≃+* ConstantUltrapower p K U) (Ts : As ≃+* As'),
    ((∀ x, ψ (io x) = io (x ^ (p ^ e))) ∨ (∀ x, ψ (io (x ^ (p ^ e))) = io x)) →
    (∀ x : ConstantUltrapower p K U, Ts (algebraMap Sf As (algebraMap _ Sf x)) = algebraMap Sf' As' (algebraMap _ Sf' (ψ x))) →
    (∀ x : As, x ∈ Set.range (algebraMap Sf As) ↔ Ts x ∈ Set.range (algebraMap Sf' As')) →
    (∀ c', FamilyLimitIsomorphism.CarriesPlace₄ Ts (Sst R Sf pl c') (Sst R' Sf' pl' c')) →
    (∃ f : F, ∀ (σ : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)))
      (σ' : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf' As' l (Set.range (Sst R' Sf' pl'))),
      (∀ (y : twT (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)))
        (y' : twT (ConstantUltrapower p K U) Sf' As' l (Set.range (Sst R' Sf' pl'))),
        (y' : As') = Ts (y : As) → ((σ' y' : twT _ _ _ l _) : As') = Ts ((σ y : twT _ _ _ l _) : As)) →
      al' (rh' σ') = f * al (rh σ) * f⁻¹) →
  ∃ (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L' A' l (Set.range S'))
    (thL : L ≃+* L'),
    ((∀ x : HE.Cl K, thL (algebraMap _ L x) = algebraMap _ L' (x ^ (p ^ e))) ∨
      (∀ x : HE.Cl K, thL (algebraMap _ L (x ^ (p ^ e))) = algebraMap _ L' x)) ∧
    (∀ y : L, th (algebraMap L _ y) = algebraMap L' _ (thL y)) ∧
    (∀ i, (S' i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    ∃ f : F, ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (σ' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
      (∀ x, σ' x = th (σ (th.symm x))) → al' σ' = f * al σ * f⁻¹

def TowerIsoCommutesWithActions : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HE.Cl K) L') (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* π.ker)
    (mA' : HE.GK K → L' ≃+* L'),
  CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L A S al mA → CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L' A' S' al' mA' →
  MarkedCurveModel.IsMarkedCurve p l g S π.ker c al → MarkedCurveModel.IsMarkedCurve p l g S' π.ker c al' →
  ∀ (e : ℕ) (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L' A' l (Set.range S'))
    (thL : L ≃+* L'),
    ((∀ x : HE.Cl K, thL (algebraMap _ L x) = algebraMap _ L' (x ^ (p ^ e))) ∨
      (∀ x : HE.Cl K, thL (algebraMap _ L (x ^ (p ^ e))) = algebraMap _ L' x)) →
    (∀ y : L, th (algebraMap L _ y) = algebraMap L' _ (thL y)) →
    (∀ i, (S' i).1 = (S i).1.comap thL.symm.toRingHom) →
    (∃ f : π.ker, ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (σ' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
      (∀ x, σ' x = th (σ (th.symm x))) → al' σ' = f * al σ * f⁻¹) →
  ∀ (g₁ : HE.GK K) (y : L), thL (mA g₁ y) = mA' g₁ (thL y)

def MarkedCurveTowerIso : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HE.Cl K) L') (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* π.ker)
    (mA' : HE.GK K → L' ≃+* L'),
  CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L A S al mA → CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L' A' S' al' mA' → ¬ CurveSolutionUniqueness.HasModel p L S →
  MarkedCurveModel.IsMarkedCurve p l g S π.ker c al → MarkedCurveModel.IsMarkedCurve p l g S' π.ker c al' →
  ∀ (t : L) (t' : L'), IsSeparatingTranscendental₂ (K := K) t → (∀ g₁, mA g₁ t = t) → IsSeparatingTranscendental₂ (K := K) t' → (∀ g₁, mA' g₁ t' = t') →
  ∃ (e : ℕ) (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L' A' l (Set.range S'))
    (thL : L ≃+* L'),
    ((∀ x : HE.Cl K, thL (algebraMap _ L x) = algebraMap _ L' (x ^ (p ^ e))) ∨
      (∀ x : HE.Cl K, thL (algebraMap _ L (x ^ (p ^ e))) = algebraMap _ L' x)) ∧
    (∀ y : L, th (algebraMap L _ y) = algebraMap L' _ (thL y)) ∧
    (∀ i, (S' i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    (∃ f : π.ker, ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (σ' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
      (∀ x, σ' x = th (σ (th.symm x))) → ((al' σ' : π.ker) : E) = f * (al σ : E) * f⁻¹) ∧
    ∀ (g₁ : HE.GK K) (y : L), thL (mA g₁ y) = mA' g₁ (thL y)

def UniquenessWithoutGroupHypotheses : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HE.Cl K) L') (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* π.ker)
    (mA' : HE.GK K → L' ≃+* L'),
  CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L A S al mA → CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L' A' S' al' mA' → ¬ CurveSolutionUniqueness.HasModel p L S →
  ∃ (e : ℕ) (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L' A' l (Set.range S'))
    (thL : L ≃+* L'),
    ((∀ x : HE.Cl K, thL (algebraMap _ L x) = algebraMap _ L' (x ^ (p ^ e))) ∨
      (∀ x : HE.Cl K, thL (algebraMap _ L (x ^ (p ^ e))) = algebraMap _ L' x)) ∧
    (∀ y : L, th (algebraMap L _ y) = algebraMap L' _ (thL y)) ∧
    (∀ i, (S' i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    (∃ f : π.ker, ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (σ' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
      (∀ x, σ' x = th (σ (th.symm x))) → ((al' σ' : π.ker) : E) = f * (al σ : E) * f⁻¹) ∧
    ∀ (g₁ : HE.GK K) (y : L), thL (mA g₁ y) = mA' g₁ (thL y)

theorem uniquenessWithoutGroupHypotheses_of (h4 : MarkedCurveTowerIso) (hM : MarkedCurveOfGoodReduction) (hAA : GaussRingUniqueExtension₂) (hF : FixedSeparatingElement) : UniquenessWithoutGroupHypotheses := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ π c L A _ _ _ _ S al mA L' A' _ _ _ _ S' al' mA' hs hs' hnm
  obtain ⟨t, ht, hft⟩ := hF p n g hp hn ka K hK L A S hs.1 mA hs.2.2.1
  obtain ⟨t', ht', hft'⟩ := hF p n g hp hn ka K hK L' A' S' hs'.1 mA' hs'.2.2.1
  exact h4 p l n g hp hl hpl hn ka K hK E π c L A S al mA L' A' S' al' mA' hs hs' hnm
    (hM hAA p l n g hp hl hpl hn ka K hK E π c L A S al mA hs)
    (hM hAA p l n g hp hl hpl hn ka K hK E π c L' A' S' al' mA' hs') t t' ht hft ht' hft'

theorem solutionsDifferByFrobenius_of_withoutGroupHypotheses (h : UniquenessWithoutGroupHypotheses) : CurveSolutionUniqueness.SolutionsDifferByFrobenius := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π _ _ c _ _ _ _ _ _ _ L A _ _ _ _ S al mA
    L' A' _ _ _ _ S' al' mA' hs hs' hnm
  exact h p l n g hp hl hpl hn ka K hK E π c L A S al mA L' A' S' al' mA' hs hs' hnm

end RefinedSolutionUniqueness
end G
end PadicSections
