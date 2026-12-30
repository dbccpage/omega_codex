import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.GroupStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.TowerStatements

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂ FrattiniFrame

def wq (n Q : ℕ) : ℕ := if n = 0 then 1 else Q

def FixedPlacesFinite : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (Q : ℕ)
    (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), twHypS S → twFrob Q ph →
    {x : HPlace C.k C.L | x ∉ S ∧ CurveTraceFormula.phFix ph x}.Finite ∧
    ∃ (W : HPlace C.k C.L → towerPlace C.k C.L C.A l S) (gx : HPlace C.k C.L → towerGaloisGroup₂ C.k C.L C.A l S),
      ∀ x, x ∉ S → CurveTraceFormula.phFix ph x → CurveTraceFormula.lies (W x) x ∧ CurveTraceFormula.keeps ph (gx x) (W x)

def LevelStepAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (V : FramedCuspidalLevel C n Qm G), ∃ V₁ : FramedCuspidalLevel C (n + 1) Qm V.E, IsNextLevel V V₁

def LevelLefschetzAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (V : FramedCuspidalLevel C n Qm G) (H₁ : Subgroup V.E), H₁.Normal → IsOpen (H₁ : Set V.E) → ∃ H : Subgroup G, H.Normal ∧ IsOpen (H : Set G) ∧
  ∀ f₁ ∈ TT l H₁, ∃ f ∈ TT l H, ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e →
    ∀ (W : B.HPlace (C i).k (C i).L → towerPlace (C i).k (C i).L (C i).A l S) (gx : B.HPlace (C i).k (C i).L → towerGaloisGroup₂ (C i).k (C i).L (C i).A l S),
      (∀ x, x ∉ S → CurveTraceFormula.phFix ph x → CurveTraceFormula.lies (W x) x ∧ CurveTraceFormula.keeps ph (gx x) (W x)) →
      ∑ᶠ x ∈ {x | x ∉ S ∧ CurveTraceFormula.phFix ph x}, f₁ ((al (gx x) : V.E) * e) = (wq n Q : ℤ_[l]) * f (V.π e)

def TowerGameFrom (n₀ R : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (r m j : ℕ) (G G' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [T2Space G'] (V : FramedCuspidalLevel C (n₀ + r) Qm G) (V' : FramedCuspidalLevel C (n₀ + r) Qm G'),
  ∃ (H : Subgroup G) (H' : Subgroup G'), H.Normal ∧ IsOpen (H : Set G) ∧ H'.Normal ∧ IsOpen (H' : Set G') ∧
  ∀ (i : I) (lab : Fin n₀ → B.HPlace (C i).k (C i).L) (g₀ : ℕ) (nu : Bool → towerGaloisGroup₂ (C i).k (C i).L (C i).A l (Set.range lab) →* Qm), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (twoFrameTowerFamily (C i) lab g₀ m nu) → ∀ (o o' : FrattiniFrame.MarkedFamilyMember (twoFrameTowerFamily (C i) lab g₀ m nu)) (Q : ℕ) (g : G) (g' : G'), CarriesFramedWitness V i lab o Q g → CarriesFramedWitness V' i lab o' Q g' →
    Sim V V' H H' g g' → GradedDefinability.Lev (FrattiniFrame.Ext _) (fun a b => LabelledGroupData.Same (FrattiniFrame.objectDatum _ j a) (FrattiniFrame.objectDatum _ j b)) R o o'

def FrameSeparationAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (Qm : Type) [Group Qm] (g m : ℕ) (lab : Fin n → B.HPlace C.k C.L) (nu : Bool → towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) →* Qm), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (twoFrameTowerFamily C lab g m nu) →
  ∀ (Q : ℕ) (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)), twFrob Q ph →
  ∀ o o' : FrattiniFrame.MarkedFamilyMember (twoFrameTowerFamily C lab g m nu), o.s = 0 → o'.s = 0 →
    (∀ R, GradedDefinability.Lev (FrattiniFrame.Ext _) (fun a b => LabelledGroupData.Same (FrattiniFrame.objectDatum _ (m + R) a) (FrattiniFrame.objectDatum _ (m + R) b)) R o o') →
  ∃ (Th : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)) (th : C.L ≃+* C.L) (si : C.k ≃+* C.k),
    (∀ y, Th (algebraMap _ _ y) = algebraMap _ _ (th y)) ∧ (∀ c, th (algebraMap _ _ c) = algebraMap _ _ (si c)) ∧
    (∀ i x, th x ∈ (lab i).1 ↔ x ∈ (lab i).1) ∧ ∃ q : Qm, ∀ σ σ', twIsConj Th σ σ' → nu o'.i σ' = q * nu o.i σ * q⁻¹

def M1SepAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (m : ℕ), 1 ≤ m → ∀ (G E E' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
    (π : E →* G) (π' : E' →* G), Continuous π → Function.Surjective π → Continuous π' → Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker) (I : Type) (C : I → Cv l) (g : I → G) (be : I → π.ker ≃ₜ* π'.ker),
    DenseRange g → (∀ u, PreservesCuspGroups π π' c c' (be u) ∧ MatchesOuterAction π π' (be u) (g u) ∧
      ∃ S lab Q al ph e, π e = g u ∧ FrobeniusMarkingWitness π c (C u) S lab Q al ph e) → ∀ ga : π.ker ≃ₜ* π'.ker,
    (∀ H : Subgroup G, IsOpen (H : Set G) → ∃ U : Set G, IsOpen U ∧ (∃ h ∈ U, h ∈ H) ∧
      U ⊆ closure (g '' {u | ∀ x, (ga x)⁻¹ * be u x ∈ frattiniSeries₂ π'.ker l m})) →
  ∀ u S lab Q al ph e, π e = g u → FrobeniusMarkingWitness π c (C u) S lab Q al ph e →
    ∃ Th, LiesOverAutomorphismsKeepingLabels (C u) S lab Th ∧ ∃ q : π.ker, ∀ σ σ', twIsConj Th σ σ' →
      (ga (q * al σ * q⁻¹))⁻¹ * be u (al σ') ∈ frattiniSeries₂ π'.ker l m

def ConclusionAt₂ (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) S (lab : Fin n → HPlace C.k C.L), Set.range lab = S → twHypS S →
  ∀ Q ph, twFrob (l := l) (A := C.A) (S := S) Q ph → (∀ i, CurveTraceFormula.phFix ph (lab i)) → ∀ Th, LiesOverAutomorphismsKeepingLabels C S lab Th →
    (Rig C lab ∨ ∃ δ, ∀ σ σ', twIsConj ph σ σ' → (δ * σ * δ⁻¹)⁻¹ * σ' ∈ frattiniSeries₂ _ l 3) →
    ∃ δ : towerGaloisGroup₂ C.k C.L C.A l S, ∀ x, Th (ph (Th.symm x)) = δ (ph x)

def MultiplicityOneAt (n : ℕ) : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] (π : E →* G) (π' : E' →* G),
    Continuous π → Function.Surjective π → Continuous π' → Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker) (U : Set G), Dense {h | ∃ g ∈ U, ∃ j : ℕ, 1 ≤ j ∧ h = g ^ j} →
    (∀ g ∈ U, (∃ (C : Cv l) (S : Set (B.HPlace C.k C.L)) (lab : Fin n → B.HPlace C.k C.L) (Q : ℕ) (al : _) (ph : _) (e : E),
      π e = g ∧ FrobeniusMarkingWitness π c C S lab Q al ph e) ∧ ∃ be, PreservesCuspGroups π π' c c' be ∧ MatchesOuterAction π π' be g) →
  ∃ ga : π.ker ≃ₜ* π'.ker, PreservesCuspGroups π π' c c' ga ∧ (∀ g, ActsInnerModFrattini l 3 π g → MatchesOuterAction π π' ga g) ∧
    ∀ g ∈ U, (∃ (C : Cv l) (S : Set (B.HPlace C.k C.L)) (lab : Fin n → B.HPlace C.k C.L) (Q : ℕ) (al : _) (ph : _) (e : E),
      π e = g ∧ FrobeniusMarkingWitness π c C S lab Q al ph e ∧ Rig C lab) → MatchesOuterAction π π' ga g

def MultiplicityOneNumberFieldAt (n : ℕ) : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] (π : E →* HE.GK K) (π' : E' →* HE.GK K),
    Continuous π → Function.Surjective π → Continuous π' → Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → HR.InertiaInnerOutside π S₀ →
    HR.InertiaInnerOutside π' S₀ → ∀ rg : Prop, (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → (GenusZeroNumberField.nrm u).Prime →
      ∃ g, HE.FrobAt g u ∧ (∃ (C : Cv l) (S : Set (B.HPlace C.k C.L)) (lab : Fin n → B.HPlace C.k C.L) (Q : ℕ) (al : _) (ph : _)
        (e : E), π e = g ∧ FrobeniusMarkingWitness π c C S lab Q al ph e ∧ (rg → Rig C lab)) ∧ ∃ be, PreservesCuspGroups π π' c c' be ∧ MatchesOuterAction π π' be g) →
  ∃ ga : π.ker ≃ₜ* π'.ker, PreservesCuspGroups π π' c c' ga ∧ (∀ g, ActsInnerModFrattini l 3 π g → MatchesOuterAction π π' ga g) ∧
    (rg → ∃ Ps : E ≃ₜ* E', (∀ e, π' (Ps e) = π e) ∧ ∀ x : π.ker, (Ps x : E') = ga x)

def TowerGameStepFrom : Prop := TowerBasicProperties → WitnessBasicProperties → PadicFunctionSubalgebraStatement → CharacterIndependence₂ → FixedPlacesFinite → ∀ n₀, (∀ n, n₀ ≤ n → LevelStepAt n ∧ LevelLefschetzAt n) →
  TowerGameFrom n₀ 0 → ∀ R, TowerGameFrom n₀ R → TowerGameFrom n₀ (R + 1)

def M1SepOfN : Prop := TowerBasicProperties → WitnessBasicProperties → DeepMatchedSubgroups → AuxiliaryStatementNineteen → MultiplicityOneGroupProperty → ∀ n, (∀ R, TowerGameFrom n R) → FrameSeparationAt n → M1SepAt n

def M1TopOfN : Prop := TowerBasicProperties → WitnessBasicProperties → LimitOfMatches → DeepMatchedSubgroups → ∀ n, M1SepAt n → ConclusionAt₂ n → MultiplicityOneAt n

end G
end PadicSections
