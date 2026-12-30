import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.FourPointGluing

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldReductionSteps

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

section Ctx

variable {p l g : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
  {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
  {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] {n : ℕ}

def ReductionHypotheses (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K))
    {F' : Type} [Field F'] (ι : F' →+* kF (K := K) p) {nn : ℕ} (a : Fin nn → F') (b : Fin nn → Option F')
    (z : T) (si : kF (K := K) p →+* kF (K := K) p) (h : Fin nn → HE.Cl K) : Prop :=
  p.Prime ∧ CapSet (K := K) (p := p) L0 T l g ka S ∧ 1 ≤ n ∧ Add.HasPrimeRoots (K := K) (p := p) S T ∧
  Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 ∧ Add.GoodAll a b ∧ z ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) ∧
  (∀ i, IsUnitOffCusps₂ (K := K) (p := p) S T (z - constantsToIntermediateField (K := K) (p := p) T (ι (a i)))) ∧
  (∀ i t, b i = some t → IsUnitOffCusps₂ (K := K) (p := p) S T (z - constantsToIntermediateField (K := K) (p := p) T (ι t))) ∧
  ∀ i, Add.CompatibleRootsCondition (K := K) (p := p) om si (Add.ioT (K := K) ι z (some (a i)) / Add.ioT (K := K) ι z (b i)) (h i)

end Ctx

section W

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
  {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] {T : IntermediateField L A}

def KummerPartnerWithSubgroup (om : HE.GK K →* TowerAutomorphismGroup L0 T) (si : kF (K := K) p →+* kF (K := K) p) (H : Subgroup (HE.GK K))
    (a : T) (a' : HE.Cl K) : Prop :=
  a ≠ 0 ∧ a' ≠ 0 ∧ (∀ gg ∈ H, gg a' = a' ∧ om gg a = a) ∧
    ∀ m : ℕ, 1 ≤ m → Nat.Coprime m p → ∀ ro : T, ro ^ m = a → ∃ ro' : HE.Cl K, ro' ^ m = a' ∧
      ∀ gg ∈ H, ∀ c : kF (K := K) p, om gg ro = constantsToIntermediateField (K := K) (p := p) T c * ro → gg ro' = (si c : HE.Cl K) * ro'

def KpW (om : HE.GK K →* TowerAutomorphismGroup L0 T) (si : kF (K := K) p →+* kF (K := K) p) {F' : Type} [Field F']
    (ι : F' →+* kF (K := K) p) {nn : ℕ} (a : Fin nn → F') (b : Fin nn → Option F') (z : T)
    (h : Fin nn → HE.Cl K) (H : Subgroup (HE.GK K)) : Prop :=
  ∀ x : Fin nn → ℤ, KummerPartnerWithSubgroup (p := p) om si H
    (∏ i, (Add.ioT (K := K) ι z (some (a i)) / Add.ioT (K := K) ι z (b i)) ^ (x i)) (∏ i, h i ^ (x i))

end W

def IndOut {K : Type} [Field K] (p : ℕ) {nn : ℕ} (h : Fin nn → HE.Cl K) : Prop :=
  ∀ x : Fin nn → ℤ, (∏ i, h i ^ (x i)) ∈ kF (K := K) p → x = 0

structure FiniteFieldReductionData {K : Type} [Field K] (p : ℕ) (H : Subgroup (HE.GK K)) (S0 : Set (ValuationSubring K))
    {F' : Type} [Field F'] (jF' : F' →+* kF (K := K) p) {nn : ℕ} (h : Fin nn → HE.Cl K) where
  K1 : IntermediateField K (HE.Cl K)
  fin : FiniteDimensional K K1
  k0 : Type
  [fk : Field k0]
  [fi : Finite k0]
  [ch : CharP k0 p]
  [al : Algebra k0 K1]
  ff : B.IsFunField k0 K1
  j0 : k0 →+* kF (K := K) p
  hj0 : ∀ c : k0, ((algebraMap k0 K1 c : K1) : HE.Cl K) = (j0 c : HE.Cl K)
  jF : F' →+* k0
  hjF : j0.comp jF = jF'
  h1 : Fin nn → K1
  hh1 : ∀ i, (h1 i : HE.Cl K) = h i
  fixH : ∀ gg : HE.GK K, (∀ x ∈ K1, gg x = x) → gg ∈ H
  y : K1
  Fs : Finset k0
  th : K1
  s : ℕ
  md : KummerReductionSourceData.IsMonogenicModelData k0 y Fs th
  gal : IsGalois (IntermediateField.adjoin k0 {y}) K1
  un : ∀ i, h1 i ≠ 0 ∧ ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := K1) k0, v ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 y Fs → v.valuation (h1 i) = 1
  h0 : ∀ i0 : Fin nn, i0.val = 0 → h1 i0 = y ^ (p ^ s)
  offS : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → w.comap (algebraMap K1 (HE.Cl K)) ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 y Fs →
    w ∈ GenusZeroPrimeToP.closurePlacesOffSet S0

attribute [instance] FiniteFieldReductionData.fk FiniteFieldReductionData.fi FiniteFieldReductionData.ch FiniteFieldReductionData.al

def CommonOpenSubgroupMonomials : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K))
    (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p) (nn : ℕ) (a : Fin nn → F') (b : Fin nn → Option F')
    (z : T) (si : kF (K := K) p →+* kF (K := K) p) (h : Fin nn → HE.Cl K),
    ReductionHypotheses (l := l) (g := g) (ka := ka) S T om F0 S0 ι a b z si h →
    ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧ KpW (p := p) om si ι a b z h H

def MulIndependentModConstants : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K))
    (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p) (nn : ℕ) (a : Fin nn → F') (b : Fin nn → Option F')
    (z : T) (si : kF (K := K) p →+* kF (K := K) p) (h : Fin nn → HE.Cl K),
    ReductionHypotheses (l := l) (g := g) (ka := ka) S T om F0 S0 ι a b z si h → IndOut p h

def NormalFormInFiniteExtension : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K))
    (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p) (nn : ℕ) (a : Fin nn → F') (b : Fin nn → Option F')
    (z : T) (si : kF (K := K) p →+* kF (K := K) p) (h : Fin nn → HE.Cl K),
    ReductionHypotheses (l := l) (g := g) (ka := ka) S T om F0 S0 ι a b z si h → IndOut p h →
    ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → KpW (p := p) om si ι a b z h H →
    Nonempty (FiniteFieldReductionData p H S0 (si.comp ι) h)

def HypothesisAtTeichmuellerMaps : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K))
    (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p) (nn : ℕ) (a : Fin nn → F') (b : Fin nn → Option F')
    (z : T) (si : kF (K := K) p →+* kF (K := K) p) (h : Fin nn → HE.Cl K),
    ReductionHypotheses (l := l) (g := g) (ka := ka) S T om F0 S0 ι a b z si h → IndOut p h →
    ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → KpW (p := p) om si ι a b z h H →
    ∀ D : FiniteFieldReductionData p H S0 (si.comp ι) h, ∀ [Fact p.Prime] (om' : KummerReductionSourceData.TeichmullerMapData D.k0 p),
      AddL.TeichmullerSourceHypothesis (fun i => D.jF (a i)) (fun i => (b i).map D.jF) D.h1 D.y D.Fs om'

def IndependentModAlgebraic : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ) (H : Subgroup (HE.GK K)) (S0 : Set (ValuationSubring K))
    (F' : Type) [Field F'] (jF' : F' →+* kF (K := K) p) (nn : ℕ) (h : Fin nn → HE.Cl K),
    p.Prime → IndOut p h → ∀ D : FiniteFieldReductionData p H S0 jF' h, ∀ i0 i1 : Fin nn, i0.val = 0 → i1.val = 1 →
      AddL.IndepK D.k0 (D.h1 i0) (D.h1 i1)

def ConclusionDescends : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ) (H : Subgroup (HE.GK K)) (S0 : Set (ValuationSubring K))
    (F' : Type) [Field F'] (ι : F' →+* kF (K := K) p) (si : kF (K := K) p →+* kF (K := K) p) (nn : ℕ)
    (a : Fin nn → F') (b : Fin nn → Option F') (h : Fin nn → HE.Cl K),
    p.Prime → 3 ≤ nn → IndOut p h → ∀ D : FiniteFieldReductionData p H S0 (si.comp ι) h,
    AddL.ValOut (fun i => D.jF (a i)) (fun i => (b i).map D.jF) D.h1 →
      ∃ (Z : HE.Cl K) (ep : ℤ), Z ∉ kF (K := K) p ∧ (ep = 1 ∨ ep = -1) ∧ ∀ j : Fin nn, ((j : ℕ) = 1 ∨ (j : ℕ) = 2) →
        Add.Sim (p := p) (h j) ((Add.differenceLinearForm ι si Z (some (a j)) / Add.differenceLinearForm ι si Z (b j)) ^ ep)

end FiniteFieldReductionSteps
end G
end PadicSections

namespace PadicSections
namespace G
namespace FiniteFieldReductionSteps

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

theorem finiteFieldReduction_of_steps (hK : CommonOpenSubgroupMonomials) (hI : MulIndependentModConstants) (hN : NormalFormInFiniteExtension) (hT : HypothesisAtTeichmuellerMaps) (hD : IndependentModAlgebraic)
    (hB : ConclusionDescends) : PartnersArePowersReduction := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ L0 _ _ _ _ n S T hC hn hRt om F0 S0 hO _ F' _ _ ι nn a b hG z hz hU1 hU2 si h hKp
  have hpr : p.Prime := Fact.out
  have hP : ReductionHypotheses (l := l) (g := g) (ka := ka) S T om F0 S0 ι a b z si h :=
    ⟨hpr, hC, hn, hRt, hO, hG, hz, hU1, hU2, hKp⟩
  have hIO := hI p l g ka K L A L0 n S T om F0 S0 F' ι nn a b z si h hP
  obtain ⟨H, hHo, hW⟩ := hK p l g ka K L A L0 n S T om F0 S0 F' ι nn a b z si h hP
  obtain ⟨D⟩ := hN p l g ka K L A L0 n S T om F0 S0 F' ι nn a b z si h hP hIO H hHo hW
  have hGood := hG D.k0 D.jF
  obtain ⟨h3, -⟩ := hGood.1
  refine ⟨D.k0, inferInstance, inferInstance, inferInstance, D.jF, D.K1, inferInstance, inferInstance, D.y, D.Fs, D.th,
    D.h1, D.s, ⟨hGood, D.ff, D.md, D.gal, D.un, D.h0, fun i0 i1 e0 e1 => hD K p H S0 F' (si.comp ι) nn h hpr hIO D i0 i1 e0 e1,
    fun om' => hT p l g ka K L A L0 n S T om F0 S0 F' ι nn a b z si h hP hIO H hHo hW D om'⟩, fun hV => hB K p H S0 F' ι si nn a b h hpr h3 hIO D hV⟩

end FiniteFieldReductionSteps
end G
end PadicSections
