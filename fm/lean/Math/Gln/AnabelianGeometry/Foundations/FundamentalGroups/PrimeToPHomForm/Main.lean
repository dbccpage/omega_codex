import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.OpenMaps

noncomputable section

namespace PadicSections
namespace G
namespace PrimeToPHomForm

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def PrimeUltrafilter : Ultrafilter ℕ :=
  @Ultrafilter.of ℕ (Filter.cofinite ⊓ Filter.principal {l : ℕ | l.Prime})
    (Filter.cofinite_inf_principal_neBot_iff.mpr Nat.infinite_setOfPred_prime)

theorem setOf_prime_mem_UU : {l : ℕ | l.Prime} ∈ PrimeUltrafilter := by
  have : (Filter.cofinite ⊓ Filter.principal {l : ℕ | l.Prime}).NeBot :=
    Filter.cofinite_inf_principal_neBot_iff.mpr Nat.infinite_setOfPred_prime
  exact Ultrafilter.of_le _ (Filter.mem_inf_of_right (Filter.mem_principal_self _))

theorem compl_mem_UU_of_finite (s : Set ℕ) (hs : s.Finite) : sᶜ ∈ PrimeUltrafilter := by
  have : (Filter.cofinite ⊓ Filter.principal {l : ℕ | l.Prime}).NeBot :=
    Filter.cofinite_inf_principal_neBot_iff.mpr Nat.infinite_setOfPred_prime
  exact Ultrafilter.of_le _ (Filter.mem_inf_of_left (Filter.mem_cofinite.mpr (by simpa using hs)))

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]

def Layer (T Y : IntermediateField L A) : Prop := Y ≤ T ∧ FiniteDimensional L Y

def DivBy {F : Type} [Field F] (m : ℕ) (f : F) : Prop :=
  ∀ W : ValuationSubring F, W ≠ ⊤ → ∃ t : F, W.valuation f = (W.valuation t) ^ m

def Adm (F : Subfield (HE.Cl K)) : Set (HE.Cl K) :=
  {w | w ≠ 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ Nat.Coprime n p ∧ ∃ h : w ^ n ∈ F, DivBy n (⟨w ^ n, h⟩ : F)}

variable {T : IntermediateField L A}

def MatchesOnLayer (om : HE.GK K →* TowerAutomorphismGroup L0 T) (si : kF (K := K) p →+* kF (K := K) p) {Y : IntermediateField L A}
    (hY : Y ≤ T) (pi : Y →+* HE.Cl K) : Prop :=
  ∃ H1 : Subgroup (HE.GK K), IsOpen (H1 : Set (HE.GK K)) ∧
    (∀ ga ∈ H1 ⊓ GeometricGaloisSubgroup₅ K p, ∀ y : Y, om ga (IntermediateField.inclusion hY y) = IntermediateField.inclusion hY y ∧
      ga (pi y) = pi y) ∧
    ∀ᶠ l in (PrimeUltrafilter : Filter ℕ), ∀ f : Y, DivBy l f → ∀ (w : T) (w1 : HE.Cl K), (w : A) ^ l = ((f : A)) →
      w1 ^ l = pi f → ∀ ga ∈ H1 ⊓ GeometricGaloisSubgroup₅ K p, ∀ c : kF (K := K) p,
        om ga w = constantsToIntermediateField (K := K) (p := p) T c * w → ga w1 = (si c : HE.Cl K) * w1

variable (T) in
def ConstantsAdjoinGenerator (g0 : T) : Subfield A :=
  Subfield.closure (Set.range (fun c => ((constantsToIntermediateField (K := K) (p := p) T c : T) : A)) ∪ {(g0 : A)})

def SimpleAdjoinSubfield (g0 : T) : Subfield A := Subfield.closure (Set.range (algebraMap L A) ∪ {(g0 : A)})

def adjoinedGenerator (g0 : T) : SimpleAdjoinSubfield (L := L) g0 := ⟨(g0 : A), Subfield.subset_closure (Or.inr rfl)⟩

def Tm (g0 : T) : Prop :=
  ¬ p ∣ (ConstantsAdjoinGenerator (K := K) (p := p) T g0).relfinrank (SimpleAdjoinSubfield (L := L) g0) ∧
    ∀ W : ValuationSubring (SimpleAdjoinSubfield (L := L) g0), W ≠ ⊤ → W.valuation (adjoinedGenerator g0) < 1 →
      ¬ ∃ t, W.valuation (adjoinedGenerator g0) = (W.valuation t) ^ p


def OnK (si : kF (K := K) p →+* kF (K := K) p) {Y : IntermediateField L A} (pi : Y →+* HE.Cl K) : Prop :=
  ∀ (c : kF (K := K) p) (hc : ((constantsToIntermediateField (K := K) (p := p) T c : T) : A) ∈ Y), pi ⟨_, hc⟩ = (si c : HE.Cl K)

def LayerGenusGeTwo (Y : IntermediateField L A) : Prop :=
  @B.GenusGeTwo (kF (K := K) p) Y _ _ ((algebraMap L Y).comp (algebraMap (kF (K := K) p) L)).toAlgebra

def TmL (Y : IntermediateField L A) (g0 : T) : Prop :=
  ∃ h : (g0 : A) ∈ Y, ¬ p ∣ (ConstantsAdjoinGenerator (K := K) (p := p) T g0).relfinrank Y.toSubfield ∧
    ∀ W : ValuationSubring Y, W ≠ ⊤ → W.valuation ⟨_, h⟩ < 1 → ¬ ∃ t, W.valuation ⟨_, h⟩ = (W.valuation t) ^ p

def SeparableOverGeneratorField (Y : IntermediateField L A) (g0 : T) : Prop :=
  ∃ h : ConstantsAdjoinGenerator (K := K) (p := p) T g0 ≤ Y.toSubfield,
    @Algebra.IsSeparable (ConstantsAdjoinGenerator (K := K) (p := p) T g0) Y.toSubfield _ _ (Subfield.inclusion h).toAlgebra

end PrimeToPHomForm

namespace PrimeToPHomForm

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  {T : IntermediateField L A}

def GenGe2 (F : Subfield (HE.Cl K)) : Prop :=
  ∃ h : kF (K := K) p ≤ F, @B.GenusGeTwo (kF (K := K) p) F _ _ (Subfield.inclusion h).toAlgebra

def ConstantsAdjoinElement (y : HE.Cl K) : Subfield (HE.Cl K) := Subfield.closure ((kF (K := K) p : Set (HE.Cl K)) ∪ {y})

def DeG (y : HE.Cl K) (M : Subfield (HE.Cl K)) : Set (HE.Cl K ≃+* HE.Cl K) :=
  {de | (∀ x ∈ ConstantsAdjoinElement (K := K) (p := p) y, de x = x) ∧ M.map de.toRingHom = M}

def LayerImageSubfield {Y : IntermediateField L A} (hY : Y ≤ T) (pt : T →+* HE.Cl K) : Subfield (HE.Cl K) :=
  (pt.comp (IntermediateField.inclusion hY).toRingHom).fieldRange

def AdmissibleQuotientSet (C M : Subfield (HE.Cl K)) (de : HE.Cl K ≃+* HE.Cl K) : Set (HE.Cl K) :=
  {w | w ∈ Adm (p := p) C ∧ de w / w ∈ M}

def Xd' (om : HE.GK K →* TowerAutomorphismGroup L0 T) (si : kF (K := K) p →+* kF (K := K) p) (pt : T →+* HE.Cl K)
    (C M : Subfield (HE.Cl K)) (de : HE.Cl K ≃+* HE.Cl K) : Set (HE.Cl K) :=
  {w | w ∈ Adm (p := p) C ∧ ∃ w0 : T, pt w0 = w ∧ ∀ ga ∈ GeometricGaloisSubgroup₅ K p, (∀ m ∈ M, ga m = m) →
    ∀ c : kF (K := K) p, om ga w0 = constantsToIntermediateField (K := K) (p := p) T c * w0 → ga (de w) = (si c : HE.Cl K) * de w}

end PrimeToPHomForm

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def PrimeToPHomSetting (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)) : Prop :=
  CapSet (K := K) (p := p) L0 T l g ka S ∧ 1 ≤ n ∧ Add.HasPrimeRoots (K := K) (p := p) S T ∧ Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0

def ExistsMatchingMapOnLayer : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (y0 : HE.Cl K), Add.CompatibleRootsCondition (K := K) (p := p) om si g0 y0 →
    Add.CompatibleRootsCondition (K := K) (p := p) om si (1 - g0) (1 - y0) →
  ∀ C : IntermediateField L A, ∀ hC : PrimeToPHomForm.Layer T C, ∀ hT : PrimeToPHomForm.TmL (K := K) (p := p) C g0,
    PrimeToPHomForm.LayerGenusGeTwo (K := K) (p := p) C →
  ∃ pi : C →+* HE.Cl K, PrimeToPHomForm.OnK (T := T) si pi ∧ pi ⟨(g0 : A), hT.fst⟩ = y0 ∧
    PrimeToPHomForm.MatchesOnLayer (K := K) (p := p) om si hC.1 pi

def MatchingMapUnique : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 →
  ∀ (g0 : T) (si : kF (K := K) p →+* kF (K := K) p) (y0 : HE.Cl K) (C : IntermediateField L A)
    (hC : PrimeToPHomForm.Layer T C) (hg : (g0 : A) ∈ C), PrimeToPHomForm.SeparableOverGeneratorField (K := K) (p := p) C g0 → PrimeToPHomForm.LayerGenusGeTwo (K := K) (p := p) C →
  ∀ pi1 pi2 : C →+* HE.Cl K, PrimeToPHomForm.OnK (T := T) si pi1 → PrimeToPHomForm.OnK (T := T) si pi2 →
    pi1 ⟨(g0 : A), hg⟩ = y0 → pi2 ⟨(g0 : A), hg⟩ = y0 →
    PrimeToPHomForm.MatchesOnLayer (K := K) (p := p) om si hC.1 pi1 → PrimeToPHomForm.MatchesOnLayer (K := K) (p := p) om si hC.1 pi2 → pi1 = pi2

def GoodLayersCofinal : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 →
    (∀ Y : IntermediateField L A, PrimeToPHomForm.Layer T Y → ¬ p ∣ Module.finrank L Y) →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) → PrimeToPHomForm.Tm (K := K) (p := p) g0 →
  ∀ Y0 : IntermediateField L A, PrimeToPHomForm.Layer T Y0 → ∃ C : IntermediateField L A, PrimeToPHomForm.Layer T C ∧ Y0 ≤ C ∧
    PrimeToPHomForm.TmL (K := K) (p := p) C g0 ∧ PrimeToPHomForm.LayerGenusGeTwo (K := K) (p := p) C ∧ PrimeToPHomForm.SeparableOverGeneratorField (K := K) (p := p) C g0

def GluingMapsOnGoodLayers : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A)
    (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) →
  ∀ (si : kF (K := K) p →+* kF (K := K) p) (y0 : HE.Cl K), Add.CompatibleRootsCondition (K := K) (p := p) om si g0 y0 →
    Add.CompatibleRootsCondition (K := K) (p := p) om si (1 - g0) (1 - y0) →
    (∀ Y0 : IntermediateField L A, PrimeToPHomForm.Layer T Y0 → ∃ C : IntermediateField L A, PrimeToPHomForm.Layer T C ∧ Y0 ≤ C ∧
      PrimeToPHomForm.TmL (K := K) (p := p) C g0 ∧ PrimeToPHomForm.LayerGenusGeTwo (K := K) (p := p) C ∧ PrimeToPHomForm.SeparableOverGeneratorField (K := K) (p := p) C g0) →
    (∀ C : IntermediateField L A, ∀ hC : PrimeToPHomForm.Layer T C, ∀ hT : PrimeToPHomForm.TmL (K := K) (p := p) C g0,
      PrimeToPHomForm.LayerGenusGeTwo (K := K) (p := p) C →
      ∃ pi : C →+* HE.Cl K, PrimeToPHomForm.OnK (T := T) si pi ∧ pi ⟨(g0 : A), hT.fst⟩ = y0 ∧
        PrimeToPHomForm.MatchesOnLayer (K := K) (p := p) om si hC.1 pi) →
    (∀ (C : IntermediateField L A) (hC : PrimeToPHomForm.Layer T C) (hg : (g0 : A) ∈ C), PrimeToPHomForm.SeparableOverGeneratorField (K := K) (p := p) C g0 →
      PrimeToPHomForm.LayerGenusGeTwo (K := K) (p := p) C →
      ∀ pi1 pi2 : C →+* HE.Cl K, PrimeToPHomForm.OnK (T := T) si pi1 → PrimeToPHomForm.OnK (T := T) si pi2 →
        pi1 ⟨(g0 : A), hg⟩ = y0 → pi2 ⟨(g0 : A), hg⟩ = y0 →
        PrimeToPHomForm.MatchesOnLayer (K := K) (p := p) om si hC.1 pi1 → PrimeToPHomForm.MatchesOnLayer (K := K) (p := p) om si hC.1 pi2 → pi1 = pi2) →
    Add.PiOut (K := K) om

def PrimeToPOpenMapGivesRingMap : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
    (∀ Y : IntermediateField L A, PrimeToPHomForm.Layer T Y → ¬ p ∣ Module.finrank L Y) →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 →
    IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) → PrimeToPHomForm.Tm (K := K) (p := p) g0 → Add.PiOut (K := K) om

theorem primeToPOpenMapIsRingMap_of (hA : UnitEquationKummerPartners) (hC : GoodLayersCofinal) (hM : ExistsMatchingMapOnLayer) (hU : MatchingMapUnique) (hE : GluingMapsOnGoodLayers) : PrimeToPOpenMapGivesRingMap := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ L0 _ _ _ _ n S T hS hn hRt om F0 S0 hO hP g0 h1 h2 h3 hTm
  have hMS : PrimeToPHomSetting p l g ka K L A L0 n S T om F0 S0 := ⟨hS, hn, hRt, hO⟩
  obtain ⟨si, y0, hk1, hk2⟩ := hA p l g ka K L A L0 n S T hS hn hRt om F0 S0 hO g0 h1 h2 h3
  exact hE p l g ka K L A L0 n S T om F0 S0 hMS g0 h1 h2 h3 si y0 hk1 hk2
    (hC p l g ka K L A L0 n S T om F0 S0 hMS hP g0 h1 h2 h3 hTm)
    (fun C hCl hT hG => hM p l g ka K L A L0 n S T om F0 S0 hMS g0 h1 h2 h3 si y0 hk1 hk2 C hCl hT hG)
    (fun C hCl hg hsep hG => hU p l g ka K L A L0 n S T om F0 S0 hMS g0 si y0 C hCl hg hsep hG)

end G
end PadicSections
