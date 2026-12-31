import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
open NumberField Complex
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def inducedCentralCharacter (C : CycExt k k' 2 s σ η) (χ : Hecke k') : Hecke k := letI := (incl C.le).toAlgebra; (res χ).mul η
def InfFam : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' 2 s σ η), IsTotallyComplex k' → ∀ χ : Hecke k', UH χ →
  ∃ (α : ℝ) (𝒲R : RP k → Set (GL (Fin 2) ℝ → ℂ)) (𝒲C : CP k → Set (GL (Fin 2) ℂ → ℂ))
    (γR : RP k → ℕ → ℝ → ℂ → ℂ) (γC : CP k → ℤ → ℝ → ℂ → ℂ) (c : ℂ), 0 ≤ α ∧ α < 1 / 2 ∧ c ≠ 0 ∧
    (∀ w, LocW ((inducedCentralCharacter C χ).re w) α (𝒲R w) ∧ ∀ e (t : ℝ), FEk α (𝒲R w) (chR e (t * I)) (chR e (-(t * I))) (γR w e t)) ∧
    (∀ w, LocW ((inducedCentralCharacter C χ).co w) α (𝒲C w) ∧
      ∀ l (t : ℝ), FEk α (𝒲C w) (chC l (t * I)) (chC (-l) (-(t * I))) (γC w l t)) ∧
    ∀ (μ : Hecke k) e t l r, UH μ → AtInf μ e t l r → ∀ (l' : CP k' → ℤ) (r' : CP k' → ℝ),
      (∀ w x, ((χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)).co w x : ℂ) = chC (l' w) (r' w * I) x) →
      ∀ s : ℂ, (∏ w, γR w (e w) (t w) s) * (∏ w, γC w (l w) (r w) s) = c * ∏ w, gC (l' w) (r' w * I) s
def TwRam : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' 2 s σ η), IsTotallyComplex k' → ∀ χ : Hecke k', ∃ θ : Hecke k, AutomorphicTensorProduct.Fin0 θ ∧
    ∃ v : AutomorphicTensorProduct.Pl k, ¬ SplitIn C.le v ∧ ∀ w ∈ ov C.le v, ¬ Unr (lch (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ)) w)
def HeckeL : Prop := ∀ (K : Fld) [NumberField K] (ψ : Hecke K) (e t l r), UH ψ → AtInf ψ e t l r → (∃ w, ¬ ψ.Unr w) →
  ∃ E Ed : ℂ → ℂ, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun w : AutomorphicTensorProduct.Pl K => (evq w (Lc (lch ψ w)) s)⁻¹) (E s) ∧
      HasProd (fun w : AutomorphicTensorProduct.Pl K => (evq w (Lc (lch ψ w)⁻¹) s)⁻¹) (Ed s)) ∧
    ∀ [Fact CharCusp] (P Pd : AutomorphicTensorProduct.Pl K → Polynomial ℂ) (ε : AutomorphicTensorProduct.Pl K → ℂ → ℂ),
      RankinSelbergTheory.AreFiniteLocalFactors ψ.cusp (Hecke.one K).cusp P Pd ε → (∀ᶠ w in Filter.cofinite, ε w = 1) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        E s = (∏ᶠ w, ε w s) * (∏ w, gR (e w) (t w * I) s) * (∏ w, gC (l w) (r w * I) s) * Ed (1 - s)
def GamInd : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' 2 s σ η), ∃ c : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, c v ≠ 0) ∧ (∀ᶠ v in Filter.cofinite, c v = 1) ∧
    ∀ v (φ : Chr (ptV k v)), Continuous φ →
      MeromorphicEq (fun s => ∏ w ∈ ov C.le v, gam (ch 1) (ch (cN C.le w φ)) (ψv w) s)
        fun s => c v * gam (ch 1) (ch φ) (ψv v) s * gam (ch 1) (ch (φ * lch η v)) (ψv v) s
def CentralCharacterFinitePlace : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' 2 s σ η) (χ : Hecke k') (v : AutomorphicTensorProduct.Pl k), ¬ Bad C χ v →
    lch (inducedCentralCharacter C χ) v = ccM ((Dat C χ v).bind supp)
def LocMatch : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' 2 s σ η), ∃ c : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, c v ≠ 0) ∧ (∀ᶠ v in Filter.cofinite, c v = 1) ∧
    ∀ [Fact CharCusp] (χ : Hecke k') (μ : Hecke k) (v : AutomorphicTensorProduct.Pl k), UH χ → UH μ → ¬ Bad C χ v →
    ∀ (P Pd : Cl (ptV k v) → Polynomial ℂ) (ε : Cl (ptV k v) → ℂ → ℂ),
      (∀ a ∈ Dat C χ v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (μ.cusp.loc v) a.out.2 (ψv v) (P a) (Pd a) (ε a)) →
    ∀ (P' Pd' : AutomorphicTensorProduct.Pl k' → Polynomial ℂ) (ε' : AutomorphicTensorProduct.Pl k' → ℂ → ℂ),
      (∀ w ∈ ov C.le v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ((χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)).cusp.loc w) ((Hecke.one k').cusp.loc w) (ψv w)
        (P' w) (Pd' w) (ε' w)) →
    ∀ s : ℂ, (∏ w ∈ ov C.le v, evq w (P' w) s) = ((Dat C χ v).map fun a => evq v (P a) s).prod ∧
      (∏ w ∈ ov C.le v, evq w (Pd' w) s) = ((Dat C χ v).map fun a => evq v (Pd a) s).prod ∧
      (∏ w ∈ ov C.le v, ε' w s) = c v * ((Dat C χ v).map fun a => ε a s).prod
def RamifiedPlaceMonomialFactors₂ : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' 2 s σ η) [Fact CharCusp] (χ : Hecke k') (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k'), ov C.le v = {w} →
    ¬ Unr (lch χ w) → ∃ (c : ℂ) (f : ℤ), c ≠ 0 ∧ ∀ μ : Hecke k, μ.Unr v → ∀ P' Pd' ε',
      AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ((χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)).cusp.loc w) ((Hecke.one k').cusp.loc w) (ψv w) P' Pd' ε' →
      P' = 1 ∧ Pd' = 1 ∧ ∀ s : ℂ, ε' s = c * ((μ.loc v (SymplecticTransfer.unif v) : ℂ) * (SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ f
end BaseChangeAndInduction.QuadraticCharacterInduction
