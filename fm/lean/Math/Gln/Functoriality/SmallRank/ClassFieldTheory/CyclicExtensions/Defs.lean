import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Defs
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
section
variable {k k' : Fld} [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k']
def Ok (h : k ≤ k') : Prop := IsUnramifiedCMField k' ∧ ∀ v : Pl k, Split v ∨ UnrIn h v
end
def Places : Prop := Cyc fun k k' _ _ d _ _ η C => ∀ v : Pl k, (∀ w, w ∈ ov C.le v ↔ und C.le w = v) ∧
  (SplitIn C.le v ↔ η.loc v = 1) ∧ (¬ SplitIn C.le v ↔ ∃ w, ov C.le v = {w}) ∧ (UnrIn C.le v ↔ WeilDeligneTheory.cond (ptV k v) (η.loc v) = 0) ∧
  η.loc v ^ d = 1 ∧ (∀ w, und C.le w = v → SymplecticTransfer.qv w = SymplecticTransfer.qv v ^ fd C.le w ∧
    (∀ χ : Chr (ptV k v), Continuous χ → (cN C.le w χ = 1 ↔ ∃ i : ℕ, χ = (η.loc v ^ i : Chr (ptV k v)))) ∧
    (∀ z, cN C.le w (nu (ptV k v) z) = nu (ptV k' w) z) ∧
    (SplitIn C.le v → fd C.le w = 1 ∧ ∃ e, IsSplitCompletionIso (incl C.le) v w e)) ∧
  ∀ [IsCMField k] [IsCMField k'], ∀ w, und C.le (cv w) = cv (und C.le w)
def GrunwaldWangPrimeDegreeSplit : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (d : ℕ) (X : Fld) (R : Finset (Pl k)) (η : ∀ v : Pl k, Chr (ptV k v)),
  IsUnramifiedCMField k → d.Prime → FiniteDimensional ℚ X → GalOver k X →
  (∀ v ∈ R, Continuous (η v) ∧ η v ^ d = 1 ∧ (η v ≠ 1 → Split v ∧ cv v ∉ R)) →
  ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s σ ξ : _) (C : CycExt k k' d s σ ξ), Ok C.le ∧ LinearlyDisjointFromGalois k k' X ∧
    ∀ v ∈ R, ξ.loc v = η v
def Quad : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (X : Fld) (B U : Finset (Pl k)), IsUnramifiedCMField k →
  FiniteDimensional ℚ X → GalOver k X →
  ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s σ ξ : _) (C : CycExt k k' 2 s σ ξ), Ok C.le ∧ LinearlyDisjointFromGalois k k' X ∧
    (∀ v ∈ B, SplitIn C.le v ∧ ∀ w, und C.le w = v → Split w) ∧ ∀ v ∈ U, SplitIn C.le v
def Comp : Prop := ∀ (k M k₁ : Fld) [NumberField k] [NumberField M] [NumberField k₁] [IsCMField k] [IsCMField M] [IsCMField k₁]
  (d d₁ : ℕ) s σ η s₁ σ₁ η₁ (C : CycExt k M d s σ η) (C₁ : CycExt k k₁ d₁ s₁ σ₁ η₁), d.Prime → d₁.Prime → d ≠ d₁ →
  IsUnramifiedCMField k → Ok C.le → Ok C₁.le → ∃ (_ : NumberField (M ⊔ k₁ : Fld)) (_ : IsCMField (M ⊔ k₁ : Fld)) (t t₁ τ τ₁ : _)
    (D : CycExt k₁ (M ⊔ k₁) d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C₁.le η)) (D₁ : CycExt M (M ⊔ k₁) d₁ t₁ τ₁ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le η₁)),
    Ok D.le ∧ Ok D₁.le ∧ ∀ a : M, τ (incl D₁.le a) = incl D₁.le (σ a)
def TowerF : Prop := ∀ (B : Set (Ideal Zb)) (k k' : Fld), Tower B k k' → k ≤ k' ∧
  (∀ k'', Tower B k' k'' → Tower B k k'') ∧ (∀ B' ⊆ B, Tower B' k k') ∧
  (∀ k'' X : Fld, k' ≤ k'' → FiniteDimensional ℚ k' → FiniteDimensional ℚ X → GalOver k X → LinearlyDisjointFromGalois k k' X →
    GalOver k' (X ⊔ k') ∧ (LinearlyDisjointFromGalois k' k'' (X ⊔ k') → LinearlyDisjointFromGalois k k'' X)) ∧
  ∀ [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k'], Base k → Base k'
def SplitF : Prop := ∀ (k k' k'' : Fld) [NumberField k] [NumberField k'] [NumberField k''] (h : k ≤ k') (h' : k' ≤ k''),
  (∀ w, und (h.trans h') w = und h (und h' w) ∧ fd (h.trans h') w = fd h (und h' w) * fd h' w) ∧
  (∀ v, {w | und h w = v}.Finite ∧ (∃ w, und h w = v) ∧
    (SplitIn h v → (∀ w, und h w = v → SplitIn h' w) → SplitIn (h.trans h') v)) ∧
  (∀ (S : Set (Pl k)), ovr {w | und h w ∈ S} = ovr S) ∧ (∀ v, und (le_refl k) v = v ∧ SplitIn (le_refl k) v) ∧
  ∀ [IsCMField k], (∀ v : Pl k, cv (cv v) = v ∧ SymplecticTransfer.qv (cv v) = SymplecticTransfer.qv v) ∧ {v : Pl k | Split v}.Infinite ∧
    ∀ [IsCMField k'], ∀ w, Split (und h w) → Split w
end AutomorphicTensorProduct
