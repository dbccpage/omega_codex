import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.F8E_7c
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

def aE {B : Base} (D : Datum B) (c : Coef B) (n : ℕ) (w : RamanujanSelberg.Pl D.K) : AbstractLevelHeckeAlgebra D c n :=
  if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w then Eof D.N (LevelHeckePolynomial D c n ⟨w, h⟩) else 0

def LevelPointsIntegralAndLimits [CanP] : Prop := CoefficientRingProperties → WeightRingProperties → ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ),
  (∀ (χ : Arith D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ → EvS χ n f → ∀ s, ‖f s‖ ≤ 1) ∧
  ∀ s : ℕ → LevelWeightDiamondAlgebra D c n, ∃ s0 : LevelWeightDiamondAlgebra D c n, ∀ (χ : Arith D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ → EvS χ n f →
    Tendsto (fun m => f (s m)) NatHyperfilter₂ (𝓝 (f s0))

def HomotopyOperatorsFinite [CanP] : Prop := CoefficientRingProperties → WeightRingProperties → ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H) (n : ℕ),
  ∃ (k : ℕ) (g : Fin k → AbstractLevelHeckeAlgebra D c n), ∀ t : AbstractLevelHeckeAlgebra D c n, ∃ s : Fin k → LevelWeightDiamondAlgebra D c n,
    ChainHomotopic (C.d n) (C.opT n t) (C.opT n (∑ j, algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s j) * g j))

def EisensteinPointVanishing [CanP] : Prop := CoefficientRingProperties → ExistsEisensteinPolynomial → Null_ex → ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ)
  (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (w : ℕ → RamanujanSelberg.Pl D.K), (∀ t, ‖f t‖ ≤ 1) → EisSys n f → NullSeq w →
    Tendsto (fun m => f (aE D c n (w m))) atTop (𝓝 0)

def N_join : Prop := (∀ [CanP], LevelPointsIntegralAndLimits) → (∀ [CanP], HomotopyOperatorsFinite) → (∀ [CanP], EisensteinPointVanishing) → EisensteinLocusThirdImplication
def UniversalLevelPointsIntegralAndLimits : Prop := ∀ [CanP], LevelPointsIntegralAndLimits
def UniversalHomotopyOperatorsFinite : Prop := ∀ [CanP], HomotopyOperatorsFinite
def UniversalEisensteinPointVanishing : Prop := ∀ [CanP], EisensteinPointVanishing
end ArtinGalois.Fam.F8E_7c
