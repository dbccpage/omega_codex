import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.UnitaryProductLifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

def Simple {K : Type} [Field K] [NumberField K] (R : Sys K → Prop) (α : Sys K) : Prop :=
  ∀ β γ, R β → R γ → ¬ ∀ᶠ v in cofinite, β v ≠ 0 ∧ γ v ≠ 0 ∧ α v = β v + γ v

def EndAll : Prop := ∀ (F : Frame3) (K : Type) [Field K] [NumberField K],
  (WeakInduction ℚ K → WeakBaseChange ℚ K → (∀ α : Sys K, F.RepK K α ↔ IsWeaklyAutomorphic α) ∧ ∀ n ≥ 1, ∀ f : EigenformK n K, F.RepK K f.params ∧ Simple (F.RepK K) f.params) ∧
  (AllWeakTransfers → EndsOver K ∧ Lifts K ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L], C1 K L ∧ BaseChangeExists K L)

def SeparatingUnramifiedCharacters : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ (r : ℕ) (μ : Fin r → Pl K → ℂ), (∀ i, Chr (μ i)) ∧
  ∀ (v w : Pl K) (a b : ℕ), v ≠ w → 0 < a → 0 < b → q v ^ a = q w ^ b → ∃ i, μ i v ^ a ≠ μ i w ^ b
def SeparatingFamilyImplication : Prop := St_fg → SeparatingUnramifiedCharacters
def TwistSeparationAllFields : Prop := ∀ (K : Type) [Field K] [NumberField K] (α β : Sys K), Tm α → Tm β → (∀ e, Chr e → inductionToRat (tw α e) =ᶠ[cofinite] inductionToRat (tw β e)) → α =ᶠ[cofinite] β
def SeparationAllFieldsImplication : Prop := Degs → AllFieldsUnramifiedCharacterRules → SeparatingUnramifiedCharacters → TwistSeparationAllFields
def SystemUniquenessAllFields : Prop := ∀ (K : Type) [Field K] [NumberField K] (α β : Sys K), In α → In β → Close (tr α) (tr β) → α =ᶠ[cofinite] β
def UniquenessAllFieldsImplication : Prop := AllFieldsUnramifiedCharacterRules → InducedDirichletMeans → WaP → TwistSeparationAllFields → SystemUniquenessAllFields
def Seq : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ (r : ℕ) (χ : ℕ → Pl K → ℂ), (∀ j, Chr (χ j)) ∧
  ∀ v w : Pl K, HasResidueDegreeOne ℚ v → w ≠ v → w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → ∀ (y : ℂ) (J : Finset ℕ), (∀ j ∈ J, χ j w = y * χ j v ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) → J.card ≤ r
def St_seq : Prop := AllFieldsUnramifiedCharacterRules → SeparatingUnramifiedCharacters → Seq
def Rec : Prop := ∀ (K : Type) [Field K] [NumberField K] (α : Sys K), Tm α → IsWeaklyAutomorphic (inductionToRat α) → HasMeanInnerProduct (tr α) (tr (res K (inductionToRat α))) 0 → α =ᶠ[cofinite] 0
def St_rec : Prop := Mns → Degs → Was → WaP → Rec
def Mem : Prop := ∀ (K : Type) [Field K] [NumberField K] S (c γ : Sys K), IsUnimodularCuspidalOff S c → IsWeaklyAutomorphic γ → ¬ HasMeanInnerProduct (tr c) (tr γ) 0 → ∃ δ, IsWeaklyAutomorphic δ ∧ γ =ᶠ[cofinite] c + δ
def St_mem : Prop := Mns → Mem
def sX {K : Type} [Field K] [NumberField K] (c : Sys K) (e : Pl K → ℂ) : Sys K := tw (res K (inductionToRat (tw c e))) e⁻¹
def Rem : Prop := ∀ (K : Type) [Field K] [NumberField K] S (c : Sys K), AllRanksTemperedAE K → WeakBaseChange ℚ K → IsUnimodularCuspidalOff S c → In c →
  ∃ C : ℝ, ∀ e, Chr e → ∃ E, IsWeaklyAutomorphic E ∧ sX c e =ᶠ[cofinite] c + E ∧ ∀ᶠ v in cofinite, ‖tr E v‖ ≤ C
def St_rem : Prop := Mns → Degs → AllFieldsUnramifiedCharacterRules → Was → Rec → Mem → Rem
def Loc : Prop := ∀ (K : Type) [Field K] [NumberField K] (c : Sys K) (e : Pl K → ℂ) (v : Pl K) (E : Multiset ℂ), HasResidueDegreeOne ℚ v → e v ≠ 0 → sX c e v = c v + E →
  ∀ y ∈ E, ∃ w : Pl K, w ≠ v ∧ w.under (𝓞 ℚ) = v.under (𝓞 ℚ) ∧ ∃ z ∈ c w, (y * e v) ^ w.asIdeal.inertiaDeg (𝓞 ℚ) = z * e w
def St_loc : Prop := Degs → Loc
def RemainderOrthogonality : Prop := ∀ (K : Type) [Field K] [NumberField K] S (c : Sys K), AllRanksTemperedAE K → WeakBaseChange ℚ K → IsUnimodularCuspidalOff S c → In c →
  ∃ (χ : ℕ → Pl K → ℂ) (E : ℕ → Sys K) (C : ℝ), (∀ j, Chr (χ j) ∧ IsWeaklyAutomorphic (E j) ∧ sX c (χ j) =ᶠ[cofinite] c + E j ∧ ∀ᶠ v in cofinite, ‖tr (E j) v‖ ≤ C) ∧
    ∀ γ : Sys K, IsWeaklyAutomorphic γ → {j | ¬ HasMeanInnerProduct (tr γ) (tr (E j)) 0}.Finite
def St_rest : Prop := Mns → Degs → AllFieldsUnramifiedCharacterRules → Was → Seq → Mem → Rem → Loc → RemainderOrthogonality
def MatchA : Prop := ∀ (K : Type) [Field K] [NumberField K] (R : Sys K → Prop), Ring R → AllRanksTemperedAE ℚ → AllRanksTemperedAE K → WeakInduction ℚ K → WeakBaseChange ℚ K →
  (∀ S c, IsUnimodularCuspidalOff S c → R c) ∧ (∀ α, R α → IsWeaklyAutomorphic α) ∧ ∀ S c, IsUnimodularCuspidalOff S c → Simple R c
def St_matchA : Prop := Mns → Degs → AllFieldsUnramifiedCharacterRules → Was → WaP → Avg → SystemClassClosureAndUniqueness → SystemUniquenessAllFields → Rec → RemainderOrthogonality → MatchA
def St_endAll : Prop := RationalFieldConclusion → Mns → AllFieldsUnramifiedCharacterRules → Was → Rng → St_eig → TowerFieldConclusionImplication → MatchA → EndAll

end GeneralLinearForms.LanglandsGroupStatements
