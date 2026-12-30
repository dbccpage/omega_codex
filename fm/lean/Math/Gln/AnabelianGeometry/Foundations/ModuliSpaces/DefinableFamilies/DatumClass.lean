import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.UniversalStatement

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B FrattiniFrame

def PointedCover.sp {Φ : Fa} (c : CA Φ) {Γ : Type} [Group Γ] {r s : ℕ} {H : Fin s → Subgroup Γ} {i : Φ.I} (q : PointedCover Φ Γ r s H i) : Set (Φ.UnlabelledPlace i) :=
  br Φ Γ q.μ ∪ ⋃ a, c.pl.supp (q.u a)
def H2t : Prop := ForAllValidFamilies fun Φ c => ∀ (Γ : Type) [Group Γ] [Finite Γ], IsPGroup Φ.l Γ → ∀ r s (H : Fin s → Subgroup Γ), ∀ i (q : PointedCover Φ Γ r s H i) (z : Φ.k ≃+* Φ.k) φ, (Φ.X i).FixesLabelledPlacesOver φ z → (∃! q', q.Tr φ q') ∧
  ∀ q', q.Tr φ q' → q'.Tr φ.symm q ∧ (∀ ψ q'', q'.Tr ψ q'' → q.Tr (φ.trans ψ) q'') ∧
    (∀ a, (Φ.X i).CarriesPlaceTo₂ φ (labelledOrUnlabelledPlace (q.u a)) (labelledOrUnlabelledPlace (q'.u a))) ∧ ∀ V V' : Φ.UnlabelledPlace i, (Φ.X i).CarriesPlaceTo₂ φ V.1 V'.1 → (V ∈ q.sp c ↔ V' ∈ q'.sp c)
def H2s : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ i (D : Set _), D.Finite → Set.range (Φ.X i).S ⊆ D → ∀ (j : ℕ) (U : Subgroup (Φ.X i).G),
  LevelQuotientKernel (Φ.X i) Φ.l D j ≤ U → ∀ u ∈ D, ∀ V V' : ValuationSubring (Φ.X i).A, V.comap (algebraMap _ _) = u.1 →
    V'.comap (algebraMap _ _) = u.1 → (∀ σ' : (Φ.X i).G, (∀ t, σ' t ∈ V' ↔ t ∈ V') → ∃ υ ∈ U, ∃ σ : (Φ.X i).G,
      (∀ t, σ t ∈ V ↔ t ∈ V) ∧ σ'⁻¹ * (υ * σ * υ⁻¹) ∈ LevelQuotientKernel (Φ.X i) Φ.l D (j + 1)) → ∃ υ ∈ U, ∀ t, υ t ∈ V' ↔ t ∈ V
def H2e : Prop := ForAllValidFamilies fun Φ c => ∀ (Γ : Type) [Group Γ] [Finite Γ], IsPGroup Φ.l Γ → ∀ r s (H : Fin s → Subgroup Γ), ∀ τ : Φ.TestDatumType, Nat.card Γ < τ.1.2 →
  ∀ i (m : Φ.Fm τ i) (q : PointedCover Φ Γ r s H i), q.sp c ⊆ Set.range (c.pt m) → m.1.2.ker ≤ q.μ.ker ∧
    (∀ q' : PointedCover Φ Γ r s H i, q.ps c m = q'.ps c m → q' = q) ∧ ∀ i' (m' : Φ.Fm τ i'),
      (∃ q' : PointedCover Φ Γ r s H i', q.ps c m = q'.ps c m') ∧ ∀ q' : PointedCover Φ Γ r s H i', q.ps c m = q'.ps c m' →
        q'.sp c ⊆ Set.range (c.pt m') ∧ ∀ a, c.pt m a ∈ q.sp c ↔ c.pt m' a ∈ q'.sp c
def H2q : Prop := ForAllValidFamilies fun Φ c => ∀ (Γ : Type) [Group Γ] [Finite Γ], IsPGroup Φ.l Γ → ∀ r s (H : Fin s → Subgroup Γ), ∀ (τ : Φ.TestDatumType) i (m : Φ.Fm τ i) (q : PointedCover Φ Γ r s H i),
  (∀ (ξ : Φ.FrobeniusExponentPair i) q', q.Tr ξ.1.1 q' → q'.ps c (c.mv ξ m) = q.ps c m) ∧
  (∀ (σ : (Φ.X i).G) q', q.Tr σ.toRingEquiv q' → q'.ps c m = q.ps c (c.sm ⟨_, τ.1.1.inn (m.1.2 σ)⟩ m)) ∧
  ∀ i' (m' : Φ.Fm τ i') (q' : PointedCover Φ Γ r s H i'), q.ps c m = q'.ps c m' → ∀ h, q.ps c (c.sm h m) = q'.ps c (c.sm h m')
def H1a : Prop := ForAllValidFamilies fun Φ c => ∀ S : Sp c.amb, S.IsValidSpace → ∀ w : ∀ i, Φ.FrobeniusExponentPair i → S.Y i → ZMod (Φ.l ^ Φ.b), IsCodeCocycleWeight S w →
  ∃ (ι : Type) (_ : Fintype ι) (τ : ι → Φ.TestDatumType) (K : ∀ ν, Subgroup (τ ν).1.1.H) (ch : ∀ ν, K ν →* FamilyCyclicGroup Φ)
    (R : ∀ ν i, Φ.Fm (τ ν) i → S.Y i) (la : ∀ ν i, Φ.Fm (τ ν) i → ZMod (Φ.l ^ Φ.b)),
    (∀ ν γ, ∃ h : (⟨_, (τ ν).1.1.inn γ⟩ : (τ ν).1.1.H) ∈ K ν, ch ν ⟨_, h⟩ = 1) ∧ ∀ i, (∀ y, ∃! ν, ∃ m, R ν i m = y) ∧ ∀ ν m,
      (∀ m', R ν i m = R ν i m' ↔ ∃ h ∈ K ν, m' = c.sm h m) ∧ (∀ h : K ν, la ν i m = la ν i (c.sm h m) + Multiplicative.toAdd (ch ν h)) ∧
      ∀ ξ, R ν i (c.mv ξ m) = S.fr ξ (R ν i m) ∧ la ν i (c.mv ξ m) + w i ξ (R ν i m) = la ν i m
def DatumClassFirstImplication : Prop := E0 → H0a → H0b → H2s
def DatumClassSecondImplication : Prop := H0a → H0b → H2s → H2e
def DatumClassThirdImplication : Prop := H2t → H2q
def DatumClassSecondReduction : Prop := H0 → H2t → H2e → H2q → H2'
def DatumClassFifthImplication : Prop := H0 → H1a
def DatumClassFirstReduction : Prop := H0 → G0 → EqualOrbitProductsEqualSeries → H1a → H1
def prk (Φ : Fa) {i : Φ.I} {Γ : Type} [Group Γ] (μ : (Φ.X i).G →* Γ) (H : Subgroup Γ) : ℕ :=
  let Y := IntermediateField.fixedField (H.comap μ) ⊓ separableClosure (Φ.X i).L (Φ.X i).A
  letI : Algebra Φ.k Y := ((algebraMap (Φ.X i).L Y).comp (algebraMap Φ.k (Φ.X i).L)).toAlgebra
  Nat.card (Pic0Tors Φ.k Y Φ.p)
def IsSurjectiveUnramifiedAtBasePoint {Φ : Fa} {Γ : Type} [Group Γ] {r : ℕ} {H : Fin 1 → Subgroup Γ} {i : Φ.I} (q : PointedCover Φ Γ r 1 H i) : Prop :=
  Function.Surjective q.μ ∧ q.μ '' (Φ.X i).Can (Φ.l ^ Φ.b) (Φ.ζ i) (labelledOrUnlabelledPlace (q.u 0)) = {1}
def ForAllPGroupCoverClasses (P : ∀ (Φ : Fa) (c : CA Φ) (Γ : Type) [Group Γ] (r : ℕ) (C : Sp c.amb) (_ : ∀ i, PointedCover Φ Γ r 1 (fun _ => ⊥) i → C.Y i), Prop) : Prop :=
  ForAllValidFamilies fun Φ c => ∀ (Γ : Type) [Group Γ] [Finite Γ], IsPGroup Φ.l Γ → ∀ r C cl, IsCoverClassSpace c C cl → P Φ c Γ r C cl
def K1 : Prop := ForAllPGroupCoverClasses fun Φ c Γ _ r C cl => ∀ (H : Subgroup Γ) (C₁ : Sp c.amb) (cl₁ : ∀ i, PointedCover Φ Γ r 2 ![⊥, H] i → C₁.Y i), IsCoverClassSpace c C₁ cl₁ →
  ∀ π : ∀ i, C₁.Y i → C.Y i, (∀ i q₁ q, q.μ = q₁.μ → q.W 0 = q₁.W 0 → π i (cl₁ i q₁) = cl i q) → ∃ m N : ℕ, 1 ≤ m ∧
    ∀ i q, IsSurjectiveUnramifiedAtBasePoint q → ∃ γ ≤ N, prk Φ q.μ H = Φ.p ^ γ ∧ ∀ ξ : Φ.FrobeniusExponentPair i, C.fr ξ (cl i q) = cl i q →
      DworkCongruentTo Φ.p (fun j => fb (C₁.fr ξ) (π i) (j * m) (cl i q)) (1 - γ)
def K2 : Prop := ForAllPGroupCoverClasses fun Φ _ Γ _ _ C cl => ∀ rk : Subgroup Γ → ℕ, Ind C Φ.p fun i => cl i '' {q | IsSurjectiveUnramifiedAtBasePoint q ∧ ∀ H, prk Φ q.μ H = rk H}
def K3 : Prop := HB' fun Φ r m Q _ _ _ _ => ∀ j (o₀ : MarkedFamilyMember (fam Φ r m Q)), m ≤ j → Finite (objectDatum _ j o₀).Gp ∧ IsPGroup Φ.l (objectDatum _ j o₀).Gp ∧
  ∀ o : MarkedFamilyMember (fam Φ r m Q), o.s = o₀.s → ∀ ν : (Φ.X o.i.1.1).G →* Q,
    (∀ σ σ', (∀ t, ((σ' t : twT _ _ _ _ _) : (Φ.X o.i.1.1).A) = σ (t : (Φ.X o.i.1.1).A)) → ν σ = o.i.1.2.2 σ') → (o ∈ ObjectSetIndicators.objectClassLevelZero _ j o₀ ↔
    ∃ μ : (Φ.X o.i.1.1).G →* (objectDatum _ j o₀).Gp, IsOpen (μ.ker : Set (Φ.X o.i.1.1).G) ∧ Function.Surjective μ ∧
      (∀ V ∈ br Φ _ μ, V.1 ∈ labelledPlaces (lab Φ r o.i.1.2.1) o.P) ∧ (∀ a V, labAt (lab Φ r o.i.1.2.1) o.P a = some V →
        μ '' (Φ.X o.i.1.1).Can (Φ.l ^ Φ.b) (Φ.ζ o.i.1.1) V = (objectDatum _ j o₀).can a) ∧
      (objectDatum _ j o₀).nu.comp μ = ν ∧ ∀ H, prk Φ μ H = (objectDatum _ j o₀).rk H)
def DatumClassSixthImplication : Prop := H0a → H0b → H8 → H2t → K1
def DatumClassSeventhImplication : Prop := H0 → G1 → G2 → G3 → G4 → H2' → H2m → K1 → K2
def DatumClassEighthImplication : Prop := E0 → H0a → H0b → K3
def ImplicationFromHypotheses : Prop := H0 → H0a → H0b → H2t → G0 → G1 → G4 → H2' → H2m → UniqueElementUnderObject → K2 → K3 → AtomsAfterOnePoint

end FixedPointSeriesCongruence
end G
end PadicSections
