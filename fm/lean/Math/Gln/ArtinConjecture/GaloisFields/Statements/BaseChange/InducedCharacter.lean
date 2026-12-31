import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.InducedFamilyCharacter
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def IsEmbeddingOver (v : RamanujanSelberg.Pl F) (σ : K →+* (lf v).Kb) : Prop :=
  ∀ a : F, σ (algebraMap F K a) = algebraMap (lf v).K (lf v).Kb (algebraMap F (lf v).K a)
def Def {v : RamanujanSelberg.Pl F} (σ : K →+* (lf v).Kb) {u : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf u)) : Prop :=
  ∀ y : K, e.b (σ y) = algebraMap (lf u).K (lf u).Kb (algebraMap K (lf u).K y)
end
def IndTr : Prop := AllExt fun F K _ _ _ _ _ => ∀ v : RamanujanSelberg.Pl F,
  (∀ σ : K →+* (lf v).Kb, IsEmbeddingOver v σ → ∃ (u : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf u)), u.under (𝓞 F) = v ∧ e.Over ∧ Def σ e ∧
    ∀ g : (lf v).W, (∀ y, g.1.1 (σ y) = σ y) ↔ ∃ g', e.Im g' g) ∧
  ∀ (φ' : Fam K) (φ : Fam F) (g : (lf v).W), Ind φ' φ → ∃ T : (K →+* (lf v).Kb) → ℂ,
    (φ.fin v).tr g = ∑ᶠ σ ∈ {σ : K →+* (lf v).Kb | IsEmbeddingOver v σ ∧ ∀ y, g.1.1 (σ y) = σ y}, T σ ∧
    ∀ (σ : K →+* (lf v).Kb) (u : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf u)) g', IsEmbeddingOver v σ → Def σ e → e.Im g' g → T σ = (φ'.fin u).tr g'
def NIndTr : Prop := LocalCorrespondence.LLC → IndTr
end ArtinGalois.InducedFamilyCharacter
