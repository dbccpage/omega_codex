import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ReductionAlongGoodPlaces

open B TowerReductionStatements

def RedAt (p l g : ℕ) {n : ℕ} {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L]
    [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L) (t : L) (u : ValuationSubring (HE.Cl K))
    (W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)))
    {L' A' : Type} [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HR.kF (K := K) p) L')
    (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S')) : Prop :=
  GaussT l _ u t W ∧ IsGoodTowerReduction p l g S W S' r be

def IsomorphicReducedMarkedTowers : Prop :=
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
  ∃ S₁ : Set (ValuationSubring K), S₁.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₁ →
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
  ∃ (th : twT (HR.kF (K := K) p) Lu Au l (Set.range Su) ≃+* twT (HR.kF (K := K) p) Lv Av l (Set.range Sv))
    (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p),
    (∀ x : HR.kF (K := K) p, th (algebraMap Lu _ (algebraMap _ Lu x)) = algebraMap Lv _ (algebraMap _ Lv (si x))) ∧
    (∀ y : Lu, ∃ y' : Lv, th (algebraMap Lu _ y) = algebraMap Lv _ y') ∧
    (∀ y' : Lv, ∃ y : Lu, th (algebraMap Lu _ y) = algebraMap Lv _ y') ∧
    (∀ (i : Fin n) (Wp : towerPlace (HR.kF (K := K) p) Lu Au l (Set.range Su)),
      twOverSet (HR.kF (K := K) p) Lu {Su i} _ Wp.1 →
      twOverSet (HR.kF (K := K) p) Lv {Sv i} _ (Wp.1.comap th.symm.toRingHom)) ∧
    ∀ (σ : towerGaloisGroup₂ (HR.kF (K := K) p) Lu Au l (Set.range Su)) (σ' : towerGaloisGroup₂ (HR.kF (K := K) p) Lv Av l (Set.range Sv)),
      (∀ x, σ' x = th (σ (th.symm x))) → al₂ (be₂.symm σ') = al (be.symm σ)

structure RedSeq (p l g : ℕ) {n : ℕ} {K : Type} [Field K] {L A : Type} [Field L] [Field A]
    [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L) (t : L) : Type 1 where
  u : ℕ → ValuationSubring (HE.Cl K)
  u_ne : ∀ i, u i ≠ ⊤
  dist : Pairwise fun i j => HE.below (u i) ≠ HE.below (u j)
  W : ∀ i, ValuationSubring (twT (HE.Cl K) L A l (Set.range S))
  L' : ℕ → Type
  A' : ℕ → Type
  [fL : ∀ i, Field (L' i)]
  [fA : ∀ i, Field (A' i)]
  [aL : ∀ i, Algebra (HR.kF (K := K) p) (L' i)]
  [aA : ∀ i, Algebra (L' i) (A' i)]
  S' : ∀ i, Fin n → HPlace (HR.kF (K := K) p) (L' i)
  r : ∀ i, W i →+* twT (HR.kF (K := K) p) (L' i) (A' i) l (Set.range (S' i))
  be : ∀ i, towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) (L' i) (A' i) l (Set.range (S' i))
  ok : ∀ i, RedAt p l g S t (u i) (W i) (S' i) (r i) (be i)

attribute [instance] RedSeq.fL RedSeq.fA RedSeq.aL RedSeq.aA

def ForAllGoodPlaceSequences (f : ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (t : L) (U : Ultrafilter ℕ), RedSeq (A := A) p l g S t → Prop) : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L),
    HR.IsHyperbolicCurveData (HE.Cl K) L A g S → ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → ∀ R : RedSeq (A := A) p l g S t,
    f p l n g ka K L A S t U R

def FirstStepStatement : Prop := ForAllGoodPlaceSequences fun p l n g ka K _ _ _ _ _ L A _ _ _ _ S t U R =>
  ∃ io : HE.Cl K →+* UltralimitFunctionField.UP U (fun _ : ℕ => HR.kF (K := K) p),
    (∀ c : HR.kF (K := K) p, io c = UltralimitFunctionField.mk U (fun _ => c)) ∧
    ∀ (x : HE.Cl K) (cs : ℕ → HR.kF (K := K) p),
      (∀ᶠ i in (U : Filter ℕ), ∃ h : algebraMap L _ (algebraMap (HE.Cl K) L x) ∈ R.W i,
        R.r i ⟨_, h⟩ = algebraMap (R.L' i) _ (algebraMap _ (R.L' i) (cs i))) → io x = UltralimitFunctionField.mk U cs

def TowerReductionRingHom : Prop := ForAllGoodPlaceSequences fun p l n g ka K _ _ _ _ _ L A _ _ _ _ S t U R =>
  (∀ y : twT (HE.Cl K) L A l (Set.range S), ∀ᶠ i in (U : Filter ℕ), y ∈ R.W i) ∧
  ∃ Rm : twT (HE.Cl K) L A l (Set.range S) →+* UltralimitFunctionField.UP U R.A',
    ∀ (y : twT (HE.Cl K) L A l (Set.range S)) (ys : ∀ i, R.A' i),
      (∀ᶠ i in (U : Filter ℕ), ∃ h : y ∈ R.W i, ((R.r i ⟨y, h⟩ : twT _ _ _ l _) : R.A' i) = ys i) →
      Rm y = UltralimitFunctionField.mk U ys

end ReductionAlongGoodPlaces
end G
end PadicSections
