import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.Main02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.Descent02


namespace AbsoluteGrothendieck.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def isCentreOfPlaceAtEveryPrime {ι : Type} (T : Pre0AtEveryPrime A) (g : ι → T.KK) (O : Place (Qb p) T.KK) (y : ι → Qb p) : Prop :=
  ∃ j0, y j0 = 1 ∧ ∀ j, O.1.valuation (g j / g j0 - algebraMap (Qb p) T.KK (y j)) < 1
variable (p)

def ramifiedPlaceCentresFiniteAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedWithMatrixAction T f → Φ.SendsGeneratorsToChain a T f τ →
      (∀ τ' q, Φ.SendsGeneratorsToChain a T f τ' → Φ.IsLiftingSection T τ' q → PPAtEveryPrime Φ a T f τ' q) → PlaceStabiliserInCuspGroupAtEveryPrime T →
      ∃ Y0 : Set (Φ.J 0 → Qb p), Y0.Finite ∧ ∀ (O : Place (Qb p) T.KK) (e : T.E),
        (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → e ≠ 1 → (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) →
        ∀ y, isCentreOfPlaceAtEveryPrime T (f 0) O y → y ∈ Y0

def everyPlaceHasCentreAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedWithMatrixAction T f → Φ.SendsGeneratorsToChain a T f τ →
    ∀ O : Place (Qb p) T.KK, ∃ y, isCentreOfPlaceAtEveryPrime T (f 0) O y

def finitePlacesBelowCentre₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedWithMatrixAction T f → Φ.SendsGeneratorsToChain a T f τ → ∀ y : Φ.J 0 → Qb p,
    {s | ∃ O : Place (Qb p) T.KK, isCentreOfPlaceAtEveryPrime T (f 0) O y ∧ s = O.1.comap (algebraMap (RatFunc (Qb p)) T.KK)}.Finite
variable {p}

theorem branchPointsFinite_of_everyPlaceHasCentre_atEveryPrime (hI : InAtEveryPrime p) (hF : ramifiedPlaceCentresFiniteAtEveryPrime p) (hC : everyPlaceHasCentreAtEveryPrime p) (hB : finitePlacesBelowCentre₂AtEveryPrime p) : RamificationLocusFiniteAtEveryPrime p := by
  intro X A hG
  obtain ⟨κ, hκ⟩ := hF X A hG
  refine ⟨κ, fun Φ hΦ a T f τ hTC hPnt hPP hCusp => finitelyManyRamifiedPlaces_of_finiteBelow_atEveryPrime hI T ?_⟩
  obtain ⟨Y0, hY0, hY⟩ := hκ Φ hΦ a T f τ hTC hPnt hPP hCusp
  refine ⟨⋃ y ∈ Y0, {s | ∃ O : Place (Qb p) T.KK, isCentreOfPlaceAtEveryPrime T (f 0) O y ∧
    s = O.1.comap (algebraMap (RatFunc (Qb p)) T.KK)}, hY0.biUnion (fun y _ => hB X A Φ a T f τ hTC hPnt y), ?_⟩
  intro O e he1 hne hfix
  obtain ⟨y, hy⟩ := hC X A Φ a T f τ hTC hPnt O
  exact Set.mem_iUnion₂.2 ⟨y, hY O e he1 hne hfix y hy, O, hy, rfl⟩

end

end AbsoluteGrothendieck.LevelTower.Rm
