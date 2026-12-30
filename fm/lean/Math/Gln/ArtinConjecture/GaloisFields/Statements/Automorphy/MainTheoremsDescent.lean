import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings

set_option autoImplicit false

open scoped NumberField Polynomial
open NumberField DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGalois.BEnd

def Sol (K0 L : Fld) : Prop := K0 ≤ L ∧ ∃ m, (derivedSeries (Gal K0) m).map (Gal K0).subtype ≤ Gal L

def TheoremB0_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (K0 : Fld),
  d1.Q' ≤ K0 → Sol K0 d1.L → ∀ [NumberField ↥(K0 ⊔ d2.k')], ∃ S : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k'),
    ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k')), P.IsMaximal → (p : Zb) ∉ P → v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k')) →
      (∀ l : ℕ, l.Prime → (l : Zb) ∈ P → UnrIn (d1.L ⊔ d2.k') l ∧
        ∀ w : RamanujanSelberg.Pl d2.k, (l : 𝓞 d2.k) ∈ w.asIdeal → ArtinGalois.Aut.Unr w d4.f.φ) →
      ArtinGalois.Aut.Matches d3.ι S d4.r P v

def TheoremB0_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (κ : ℕ), 0 < κ → p ^ 2 - 1 ∣ κ →
  ∀ [IsCMField d2.k], ∃ Tw : ArtinGalois.FieldTowers.Tower d2.k, Tw.N = p ∧ (∀ τ, Tw.l τ = stepWeights d3.b κ) ∧
    ∃ δ > (0 : ℝ), ∃ e0 : ℕ, ∀ e ≥ e0, δ * (Tw.Floor e).ncard ≤
      {t ∈ Tw.Floor e | ∃ f, Tw.Member e t f ∧ ∃ r : Rep p f.n,
        Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 f r}.ncard

def TheoremB0_3 : Prop := ∀ (L0 K0 : Fld), FinGal L0 → K0 ≤ L0 → ArtinGalois.Aut.Layer K0 → ArtinGalois.FieldTowers.InducibilityHypothesis L0 K0

def CycTower (T T' : Finset ℕ) (F : Fld) (m : ℕ) (t : ℕ → Fld) : Prop := t 0 = F ∧ ∀ i < m, ∃ e, e.Prime ∧
  CycExt e (t i) (t (i + 1)) ∧ (∀ l ∈ T, ∀ P, Over l P → ∀ g ∈ DecompositionGroupAt P ⊓ Gal (t i), ∀ x ∈ t (i + 1), g x = x) ∧
  ∃ l, l ∉ T' ∧ l.Prime ∧ ∃ P, Over l P ∧ ∃ g ∈ Ine P ⊓ Gal (t i), ∃ x ∈ t (i + 1), g x ≠ x

def LemmaB9_1 : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K' : Fld) [NumberField K'] (S0 : Finset ℕ) (r : Rep p n),
  IsTotallyComplexField K' → IsRep K' r → (∀ P : Ideal Zb, P.IsMaximal → Off S0 P → RegularReciprocity.St.UnrAt K' P r) →
  (∀ T T' : Finset ℕ, (∀ l ∈ T, l.Prime) → Disjoint T S0 → ∃ (m : ℕ) (t : ℕ → Fld), 0 < m ∧ CycTower T T' K' m t ∧
    ∃ (_ : NumberField (t m)) (S : RamanujanSelberg.RealIsobaricSum (t m)),
      (∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl (t m)), P.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ P) → v.asIdeal = P.under (𝓞 (t m)) →
        ArtinGalois.Aut.Matches ι S r P v) ∧
      ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl (t m)), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 (t m)) →
        ArtinGalois.Aut.Matches ι S r P v) →
  ∃ S : RamanujanSelberg.RealIsobaricSum K', ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl K'), P.IsMaximal → Off S0 P → v.asIdeal = P.under (𝓞 K') →
    ArtinGalois.Aut.Matches ι S r P v


section ten
open ArtinGalois.Loc
variable {p : ℕ} [Fact p.Prime]
def StepAt (k : Fld) (P : Ideal Zb) (b κ : ℕ) (U : Rep p (2 * b + 1)) : Prop :=
  ∀ j : Qb →+* Ql p, Ind j P → ∀ γ : Γ p, HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j U) γ (stepWeights b κ)
def SameBreaks {n : ℕ} (k : Fld) (P : Ideal Zb) (κ : ℕ) (U U' : Rep p n) : Prop :=
  ∀ j : Qb →+* Ql p, Ind j P → ∀ i, Break (localGaloisSubgroup j k P) (pullbackToLocalGalois j U) κ i ↔ Break (localGaloisSubgroup j k P) (pullbackToLocalGalois j U') κ i
def CharacterSumsConnected : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (b κ : ℕ)
  (χ χ' : Fin (2 * b + 1) → AbsGaloisRat → (Ql p)ˣ), IsPadicPlace p k P →
  (∀ a, IsPotentiallyCrystallineAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ a)) → (∀ a, IsPotentiallyCrystallineAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ' a)) →
  StepAt k P b κ (TensorProductLifting.dg χ) → StepAt k P b κ (TensorProductLifting.dg χ') → SameBreaks k P κ (TensorProductLifting.dg χ) (TensorProductLifting.dg χ') →
  Approx k P (TensorProductLifting.dg χ) (TensorProductLifting.dg χ')
def WtFn (k : Fld) (P : Ideal Zb) (j : Qb →+* Ql p) (χ : AbsGaloisRat → (Ql p)ˣ) (wt : Γ p → ℤ) : Prop :=
  ∀ γ : Γ p, HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j (TensorProductLifting.dg fun _ : Fin 1 => χ)) γ {-(wt γ)}
def IncomparableSubsetsNoBreak : Prop := ∀ (p : ℕ) [Fact p.Prime] (k k' : Fld) (P : Ideal Zb) (j : Qb →+* Ql p) (w : Γ p → ℤ)
  (Y Y' : Set (Γ p)) (χ1 χ2 χ1' χ2' : AbsGaloisRat → (Ql p)ˣ), IsPadicPlace p k P → k ≤ k' → FiniteDimensional ℚ k' → Ind j P →
  (∀ γ, 0 < w γ) → IsLocallyConstant w → IsClopen Y → IsClopen Y' → ¬ Y ⊆ Y' → ¬ Y' ⊆ Y →
  (∀ χ ∈ [χ1, χ2, χ1', χ2'], IsPotentiallyCrystallineAt k' P (TensorProductLifting.dg fun _ : Fin 1 => χ)) →
  WtFn k' P j χ1 (Y.indicator w) → WtFn k' P j χ2 (w - Y.indicator w) →
  WtFn k' P j χ1' (Y'.indicator w) → WtFn k' P j χ2' (w - Y'.indicator w) →
  Approx k P (TensorProductLifting.dg ![χ1, χ2]) (TensorProductLifting.dg ![χ1', χ2'])
def ContactConnect : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (b κ : ℕ) (U U' : Rep p (2 * b + 1)),
  IsPadicPlace p k P → IsPotentiallyCrystallineAt k P U → IsPotentiallyCrystallineAt k P U' → StepAt k P b κ U → StepAt k P b κ U' → SameBreaks k P κ U U' → Approx k P U U'
end ten


def TheoremB0_2' : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (κ : ℕ), 0 < κ → p ^ 2 - 1 ∣ κ →
  ∀ [IsCMField d2.k], ∃ Tw : ArtinGalois.FieldTowers.Tower2 d2.k, Tw.N = p ∧ (∀ τ, Tw.l τ = stepWeights d3.b κ) ∧
    ∃ δ > (0 : ℝ), ∃ e0 : ℕ, ∀ e ≥ e0, δ * (Tw.Floor e).ncard ≤
      {t ∈ Tw.Floor e | ∃ f, Tw.Member e t f ∧ ∃ r : Rep p f.n,
        Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 f r}.ncard
def QuadraticCompositumIsBaseField : Prop := ∀ (d1 : I1) (d2 : I2 d1) [IsCMField d2.k], ArtinGalois.FieldTowers.BaseField' d2.k
def TheoremB0_3' : Prop := ∀ (L0 K0 : Fld), FinGal L0 → K0 ≤ L0 → ArtinGalois.Aut.Layer K0 → ArtinGalois.FieldTowers.InducibilityHypothesisPrimeRank L0 K0

section inputs
def InCycBC : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyComplexField F → (∃ e, e.Prime ∧ CycExt e F K) →
  ∀ f : RamanujanSelberg.Form F, ArtinGalois.Aut.Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, letI := ArtinGalois.alg h; ArtinGalois.Aut.WeakBC f S ∧
    ∀ (w : RamanujanSelberg.Pl K) (a : Multiset ℂ), RamanujanSelberg.Sat (w.under (𝓞 F)) f.φ a → S.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))
def CyclicWeakAutomorphicInduction : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), IsTotallyComplexField F → (∃ e, e.Prime ∧ CycExt e F K) →
  ∀ f : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, letI := ArtinGalois.alg h; ArtinGalois.Aut.WeakInd f S ∧
    ∀ (v : RamanujanSelberg.Pl F) (b : RamanujanSelberg.Pl K → Multiset ℂ),
      (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.Sat w f.φ (b w)) →
      S.HasIsobaricSatakeParameters v (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))
def StrongMultiplicityOneUnitarySums₂ : Prop := ∀ (k : Fld) [NumberField k] (S S' : RamanujanSelberg.RealIsobaricSum k), S.Unitary → S'.Unitary →
  (∀ i, ArtinGalois.Aut.Sph (S.f i).φ) → (∀ i, ArtinGalois.Aut.Sph (S'.f i).φ) →
  (∀ᶠ v in Filter.cofinite, ∀ a, ArtinGalois.Aut.IsobaricHasSatakeParameter S v a ↔ ArtinGalois.Aut.IsobaricHasSatakeParameter S' v a) →
  ∃ e : Fin S.r ≃ Fin S'.r, ∀ i, (S.f i).n = (S'.f (e i)).n ∧ S.x i = S'.x (e i) ∧
    ∀ᶠ v in Filter.cofinite, ∀ a, RamanujanSelberg.Sat v (S.f i).φ a ↔ RamanujanSelberg.Sat v (S'.f (e i)).φ a
end inputs

end ArtinGalois.BEnd
