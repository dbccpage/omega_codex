import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLemmas
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLanglandsHypotheses
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.WeilRepBoundedConductorFiniteness
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (WD)
def Jordan : Prop := ∀ n : ℕ, ∃ J : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G → ∃ A : Subgroup (GL (Fin n) ℂ), A ≤ G ∧
  (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A.relIndex G ≤ J
def FinSub : Prop := ∀ (x : LocalCorrespondence.LF) (J : ℕ), {H : Subgroup x.W | IsOpen (H : Set x.W) ∧ 0 < H.index ∧ H.index ≤ J}.Finite ∧
  ∀ H : Subgroup x.W, IsOpen (H : Set x.W) → 0 < H.index → ∃ (y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y), e.deg = H.index ∧
    ∀ w, w ∈ H ↔ ∃ w', e.Im w' w
def FinCond : Prop := AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n c : ℕ), ∃ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, WD x (d i)),
  (∀ i, (V i).Irr) ∧ ∀ (m : ℕ) (U : WD x m), m ≤ n → U.Irr → CondLe ε D U c → ∃ i, UTw (V i) U
def NFinSub : Prop := LocalCorrespondence.LLC → LocalGlobalInputs.Lent2 → FinSub
def NFinCond : Prop := LocalCorrespondence.LLC → LocalGlobalInputs.Lent2 → DeligneLocalConstants.Loc → EL.WDa → EL.WDb → EL.WDc → Jordan → FinSub → FinCond
end ArtinGalois.WeilRepBoundedConductorFiniteness
