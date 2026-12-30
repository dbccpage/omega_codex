import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.MarkedCurve
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ReductionCoefficientVectors

open B TowerReductionStatements ReductionAlongGoodPlaces FrattiniFrame

section Cf

variable {K : Type} [Field K] (p : ℕ) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (F : Subgroup E) (l : ℕ) {n : ℕ}

def FrameCoefficientAt {Lu Au : Type} [Field Lu] [Field Au] [Algebra (HR.kF (K := K) p) Lu] [Algebra Lu Au]
    (Su : Fin n → HPlace (HR.kF (K := K) p) Lu) (m e j B : ℕ) [Fintype (F ⧸ frattiniSeries₂ F l m)]
    (rh : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lu Au l m (Set.range Su) ≃ₐ[HR.kF (K := K) p]
      MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lu Au l m (Set.range Su))) :
    MvPolynomial (Option (MarkedCurveModel.frameNormalFormIndex B (F ⧸ frattiniSeries₂ F l m))) (HR.kF (K := K) p) :=
  MarkedCurveModel.frameChowForm (MarkedCurveModel.layerCusps (HR.kF (K := K) p) Lu Au l m (Set.range Su))
    (MarkedCurveModel.layerTorsionSupport (HR.kF (K := K) p) Lu Au l m (Set.range Su) j) e rh B

def ReducesToFrameCoefficients (g : ℕ) {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L) (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (t : L)
    (m e j B : ℕ) [Fintype (F ⧸ frattiniSeries₂ F l m)]
    (y : (Option (MarkedCurveModel.frameNormalFormIndex B (F ⧸ frattiniSeries₂ F l m)) →₀ ℕ) → HE.Cl K) (S₁ : Set (ValuationSubring K)) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₁ →
  ∀ (W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)))
    (Lu Au : Type) [Field Lu] [Field Au] [Algebra (HR.kF (K := K) p) Lu] [Algebra Lu Au]
    (Su : Fin n → HPlace (HR.kF (K := K) p) Lu) (r : W →+* twT (HR.kF (K := K) p) Lu Au l (Set.range Su))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) Lu Au l (Set.range Su)),
    RedAt p l g S t u W Su r be →
  ∀ rh : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lu Au l m (Set.range Su) ≃ₐ[HR.kF (K := K) p]
      MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lu Au l m (Set.range Su)),
    MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini (be.symm.trans al) m) rh →
    (MarkedCurveModel.layerTorsionSupport (HR.kF (K := K) p) Lu Au l m (Set.range Su) j).card ≤ B →
    ∀ d, y d ∈ u ∧ u.valuation (y d - (((FrameCoefficientAt p F l Su m e j B rh).coeff d : HR.kF (K := K) p) : HE.Cl K)) < 1

end Cf

def FrameCoefficientsRelated (p l g : ℕ) {n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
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
  ∀ (m e j B : ℕ) [Fintype (F ⧸ frattiniSeries₂ F l m)]
    (rh : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lu Au l m (Set.range Su) ≃ₐ[HR.kF (K := K) p]
      MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lu Au l m (Set.range Su)))
    (rh₂ : (F ⧸ frattiniSeries₂ F l m) →* (MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lv Av l m (Set.range Sv) ≃ₐ[HR.kF (K := K) p]
      MarkedCurveModel.frattiniLayer (HR.kF (K := K) p) Lv Av l m (Set.range Sv))),
    MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini (be.symm.trans al) m) rh → MarkedCurveModel.IsInducedLayerAction (MarkedCurveModel.markingModFrattini (be₂.symm.trans al₂) m) rh₂ →
    (MarkedCurveModel.layerTorsionSupport (HR.kF (K := K) p) Lu Au l m (Set.range Su) j).card ≤ B →
    (MarkedCurveModel.layerTorsionSupport (HR.kF (K := K) p) Lv Av l m (Set.range Sv) j).card ≤ B →
    ∀ d, (FrameCoefficientAt p F l Sv m e j B rh₂).coeff d = si ((FrameCoefficientAt p F l Su m e j B rh).coeff d)

def CoefficientVectorExistence : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F), MarkedCurveModel.IsMarkedCurve p l g S F c al →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∀ (m e j B : ℕ) [Fintype (F ⧸ frattiniSeries₂ F l m)],
  ∃ (y : (Option (MarkedCurveModel.frameNormalFormIndex B (F ⧸ frattiniSeries₂ F l m)) →₀ ℕ) → HE.Cl K) (S₁ : Set (ValuationSubring K)),
    S₁.Finite ∧ ReducesToFrameCoefficients p F l g S al t m e j B y S₁

def SolutionCoefficientsRelated : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L),
  ∀ (L₂ A₂ : Type) [Field L₂] [Field A₂] [Algebra (HE.Cl K) L₂] [Algebra L₂ A₂]
    (S₂ : Fin n → HPlace (HE.Cl K) L₂) (al₂ : towerGaloisGroup₂ (HE.Cl K) L₂ A₂ l (Set.range S₂) ≃ₜ* π.ker)
    (mA₂ : HE.GK K → L₂ ≃+* L₂),
  CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L A S al mA → CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L₂ A₂ S₂ al₂ mA₂ →
  ∀ (t : L) (t₂ : L₂), IsSeparatingTranscendental₂ (K := K) t → (∀ g₁, mA g₁ t = t) → IsSeparatingTranscendental₂ (K := K) t₂ → (∀ g₁, mA₂ g₁ t₂ = t₂) →
  ∃ T₀ : Set (ValuationSubring K), T₀.Finite ∧ FrameCoefficientsRelated p l g π.ker S al t S₂ al₂ t₂ T₀

def TowerIsoOverFrobeniusPower : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → HR.InertiaInnerOutside π S₀ →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → HR.IsDensePlaceSet p PL →
    HR.FrG p l n g π c PL →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HE.Cl K) L') (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* π.ker)
    (mA' : HE.GK K → L' ≃+* L'),
  CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L A S al mA → CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L' A' S' al' mA' → ¬ CurveSolutionUniqueness.HasModel p L S →
  ∀ (t : L) (t' : L'), IsSeparatingTranscendental₂ (K := K) t → (∀ g₁, mA g₁ t = t) → IsSeparatingTranscendental₂ (K := K) t' → (∀ g₁, mA' g₁ t' = t') →
  (∀ (m e j B : ℕ) [Fintype (π.ker ⧸ frattiniSeries₂ π.ker l m)], ∃ (y y' : (Option (MarkedCurveModel.frameNormalFormIndex B (π.ker ⧸ frattiniSeries₂ π.ker l m)) →₀ ℕ) → HE.Cl K)
    (S₁ : Set (ValuationSubring K)), S₁.Finite ∧ ReducesToFrameCoefficients p π.ker l g S al t m e j B y S₁ ∧
      ReducesToFrameCoefficients p π.ker l g S' al' t' m e j B y' S₁) →
  (∃ T₀ : Set (ValuationSubring K), T₀.Finite ∧ FrameCoefficientsRelated p l g π.ker S al t S' al' t' T₀) →
  ∃ (e : ℕ) (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L' A' l (Set.range S'))
    (thL : L ≃+* L'),
    ((∀ x : HE.Cl K, thL (algebraMap _ L x) = algebraMap _ L' (x ^ (p ^ e))) ∨
      (∀ x : HE.Cl K, thL (algebraMap _ L (x ^ (p ^ e))) = algebraMap _ L' x)) ∧
    (∀ y : L, th (algebraMap L _ y) = algebraMap L' _ (thL y)) ∧
    (∀ i, (S' i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    (∃ f : π.ker, ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (σ' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
      (∀ x, σ' x = th (σ (th.symm x))) → ((al' σ' : π.ker) : E) = f * (al σ : E) * f⁻¹) ∧
    ∀ (g₁ : HE.GK K) (y : L), thL (mA g₁ y) = mA' g₁ (thL y)

section Lim

variable {p l g : ℕ} {n : ℕ} {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L]
  [Algebra L A] {S : Fin n → HPlace (HE.Cl K) L} {t : L} {U : Ultrafilter ℕ}

abbrev ConstantUltrapower (p : ℕ) (K : Type) [Field K] (U : Ultrafilter ℕ) : Type := UltralimitFunctionField.UP U (fun _ : ℕ => HR.kF (K := K) p)

def IsClosureReductionHom (R : RedSeq (A := A) p l g S t) (io : HE.Cl K →+* ConstantUltrapower p K U) : Prop :=
  (∀ c : HR.kF (K := K) p, io c = UltralimitFunctionField.mk U (fun _ => c)) ∧
    ∀ (x : HE.Cl K) (cs : ℕ → HR.kF (K := K) p),
      (∀ᶠ i in (U : Filter ℕ), ∃ h : algebraMap L _ (algebraMap (HE.Cl K) L x) ∈ R.W i,
        R.r i ⟨_, h⟩ = algebraMap (R.L' i) _ (algebraMap _ (R.L' i) (cs i))) → io x = UltralimitFunctionField.mk U cs

def IsTowerReductionHom (R : RedSeq (A := A) p l g S t) (Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A') : Prop :=
  ∀ (y : twT (HE.Cl K) L A l (Set.range S)) (ys : ∀ i, R.A' i),
    (∀ᶠ i in (U : Filter ℕ), ∃ h : y ∈ R.W i, ((R.r i ⟨y, h⟩ : twT _ _ _ l _) : R.A' i) = ys i) →
    Rm y = UltralimitFunctionField.mk U ys

def Sst (R : RedSeq (A := A) p l g S t) (Sf : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf]
    (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf) : Fin n → HPlace (ConstantUltrapower p K U) Sf :=
  fun c => pl (fun i => R.S' i c)

def LimAt (R : RedSeq (A := A) p l g S t) (io : HE.Cl K →+* ConstantUltrapower p K U)
    (Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A')
    (Sf As : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf] [Field As] [Algebra Sf As]
    (iota : Sf →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R.L') (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf)
    (J : As →+* UltralimitFunctionField.UP U R.A') (θ : L →+* Sf) (jA : A →+* As) : Prop :=
  Set.range iota = UltralimitFunctionField.BoundedDegreeClasses (k := fun _ : ℕ => HR.kF (K := K) p) (L := R.L') U ∧
  (∀ P (x : Sf), x ∈ (pl P).1 ↔ iota x ∈ UltralimitFunctionField.limitPlaceSet (U := U) P) ∧ Function.Surjective pl ∧
  (∀ P Q, pl P = pl Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i) ∧ IsAlgClosed As ∧ Algebra.IsAlgebraic Sf As ∧
  UltralimitFunctionField.IsEmb Sf iota As J ∧
  (∀ x : L, algebraMap (UltralimitFunctionField.UP U R.L') (UltralimitFunctionField.UP U R.A') (iota (θ x)) = Rm (algebraMap L _ x)) ∧
  (∀ c : HE.Cl K, θ (algebraMap (HE.Cl K) L c) = algebraMap (ConstantUltrapower p K U) Sf (io c)) ∧
  IsAlgClosed (ConstantUltrapower p K U) ∧ B.IsFunField (ConstantUltrapower p K U) Sf ∧
  IntermediateField.adjoin (ConstantUltrapower p K U) (Set.range θ) = ⊤ ∧ Transcendental (ConstantUltrapower p K U) (θ t) ∧
  (∀ x : L, jA (algebraMap L A x) = algebraMap Sf As (θ x)) ∧
  ∀ y : twT (HE.Cl K) L A l (Set.range S), J (jA (y : A)) = Rm y

def LimMark (R : RedSeq (A := A) p l g S t) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (F : Subgroup E) (c : Fin n → F) (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F)
    (Sf As : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf] [Field As] [Algebra Sf As]
    (iota : Sf →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R.L') (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf)
    (J : As →+* UltralimitFunctionField.UP U R.A') (θ : L →+* Sf) (jA : A →+* As)
    (rh : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) : Prop :=
  (∀ (σ : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl))) (y : twT (HE.Cl K) L A l (Set.range S))
      (z : twT (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl))), (z : As) = jA (y : A) →
      ((σ z : twT _ _ _ l _) : As) = jA ((rh σ y : twT _ _ _ l _) : A)) ∧
  (∀ c', (Sst R Sf pl c').1.comap θ = (S c').1) ∧
  MarkedCurveModel.IsMarkedCurve p l g (Sst R Sf pl) F c (rh.trans al) ∧
  ∀ m : ℕ, UltralimitFunctionField.IsLimNu (m := m) (fun c' i => R.S' i c') (fun i => MarkedCurveModel.markingModFrattini ((R.be i).symm.trans al) m) Sf iota pl
    As J (MarkedCurveModel.markingModFrattini (rh.trans al) m)

end Lim

def LimitIsomorphismStatement : Prop := ForAllGoodPlaceSequences fun p l n g ka K _ _ _ _ _ L A _ _ _ _ S t U R =>
  ∀ (io : HE.Cl K →+* ConstantUltrapower p K U) (Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A'),
    IsClosureReductionHom R io → IsTowerReductionHom R Rm →
    ∃ (Sf As : Type) (_ : Field Sf) (_ : Algebra (ConstantUltrapower p K U) Sf) (_ : Field As) (_ : Algebra Sf As)
      (iota : Sf →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R.L') (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf)
      (J : As →+* UltralimitFunctionField.UP U R.A') (θ : L →+* Sf) (jA : A →+* As), LimAt R io Rm Sf As iota pl J θ jA

def LimitCarriesMarking : Prop := ForAllGoodPlaceSequences fun p l n g ka K _ _ _ _ _ L A _ _ _ _ S t U R =>
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F), MarkedCurveModel.IsMarkedCurve p l g S F c al →
  ∀ (io : HE.Cl K →+* ConstantUltrapower p K U) (Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A'),
    IsClosureReductionHom R io → IsTowerReductionHom R Rm →
  ∀ (Sf As : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf] [Field As] [Algebra Sf As]
    (iota : Sf →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R.L') (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf)
    (J : As →+* UltralimitFunctionField.UP U R.A') (θ : L →+* Sf) (jA : A →+* As), LimAt R io Rm Sf As iota pl J θ jA →
  ∃ rh : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S),
    LimMark R F c al Sf As iota pl J θ jA rh

def LimitIsoExtension : Prop := ForAllGoodPlaceSequences fun p l n g ka K _ _ _ _ _ L A _ _ _ _ S t U R =>
  ∀ R₂ : RedSeq (A := A) p l g S t,
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin n → F)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F), MarkedCurveModel.IsMarkedCurve p l g S F c al →
  ∀ (io io₂ : HE.Cl K →+* ConstantUltrapower p K U) (Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A')
    (Rm₂ : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R₂.A'),
    IsClosureReductionHom R io → IsClosureReductionHom R₂ io₂ → IsTowerReductionHom R Rm → IsTowerReductionHom R₂ Rm₂ →
  ∀ (Sf As : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf] [Field As] [Algebra Sf As]
    (iota : Sf →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R.L') (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf)
    (J : As →+* UltralimitFunctionField.UP U R.A') (θ : L →+* Sf) (jA : A →+* As)
    (rh : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)),
    LimAt R io Rm Sf As iota pl J θ jA → LimMark R F c al Sf As iota pl J θ jA rh →
  ∀ (Sf₂ As₂ : Type) [Field Sf₂] [Algebra (ConstantUltrapower p K U) Sf₂] [Field As₂] [Algebra Sf₂ As₂]
    (iota₂ : Sf₂ →ₐ[ConstantUltrapower p K U] UltralimitFunctionField.UP U R₂.L')
    (pl₂ : (∀ i, HPlace (HR.kF (K := K) p) (R₂.L' i)) → HPlace (ConstantUltrapower p K U) Sf₂)
    (J₂ : As₂ →+* UltralimitFunctionField.UP U R₂.A') (θ₂ : L →+* Sf₂) (jA₂ : A →+* As₂)
    (rh₂ : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf₂ As₂ l (Set.range (Sst R₂ Sf₂ pl₂)) ≃ₜ* towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)),
    LimAt R₂ io₂ Rm₂ Sf₂ As₂ iota₂ pl₂ J₂ θ₂ jA₂ → LimMark R₂ F c al Sf₂ As₂ iota₂ pl₂ J₂ θ₂ jA₂ rh₂ →
  ∀ ta : ConstantUltrapower p K U ≃+* ConstantUltrapower p K U, (∀ x, ta (io x) = io₂ x) →
  ∃ (thL : Sf ≃+* Sf₂) (th : As ≃+* As₂),
    (∀ x : ConstantUltrapower p K U, thL (algebraMap _ Sf x) = algebraMap _ Sf₂ (ta x)) ∧
    (∀ x : Sf, th (algebraMap Sf As x) = algebraMap Sf₂ As₂ (thL x)) ∧
    (∀ x : A, th (jA x) = jA₂ x) ∧
    (∀ c' (x : Sf), x ∈ (Sst R Sf pl c').1 ↔ thL x ∈ (Sst R₂ Sf₂ pl₂ c').1) ∧
    ∀ (σ : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)))
      (σ₂ : towerGaloisGroup₂ (ConstantUltrapower p K U) Sf₂ As₂ l (Set.range (Sst R₂ Sf₂ pl₂))),
      (∀ (y : twT (ConstantUltrapower p K U) Sf As l (Set.range (Sst R Sf pl)))
        (y₂ : twT (ConstantUltrapower p K U) Sf₂ As₂ l (Set.range (Sst R₂ Sf₂ pl₂))),
        (y₂ : As₂) = th (y : As) → ((σ₂ y₂ : twT _ _ _ l _) : As₂) = th ((σ y : twT _ _ _ l _) : As)) →
      rh₂ σ₂ = rh σ

def AuxiliaryStatementEight : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → HR.InertiaInnerOutside π S₀ →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → HR.IsDensePlaceSet p PL →
    HR.FrG p l n g π c PL →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L),
  CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L A S al mA → MarkedCurveModel.IsMarkedCurve p l g S π.ker c al

end ReductionCoefficientVectors
end G
end PadicSections
