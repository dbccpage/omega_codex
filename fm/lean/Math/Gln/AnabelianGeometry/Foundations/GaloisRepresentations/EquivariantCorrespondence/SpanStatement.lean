import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
def LevelDifferenceSpanStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F F' : Type) [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
    (b : ConstantFieldWithResidueMap l Ω κ) (e : κ) (ε : ℤˣ) (M : GaussModel b F) (M' : GaussModel b F') (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (τ' : Au l → ConstantPreservingAut₃ Ω F') (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F')
    (φ : Pic Ω F →+ Pic Ω F) (φ' : Pic Ω F' →+ Pic Ω F') (θ : ℂ_[l]) (N : ℕ) (ζ ζ' : ConstantPreservingAut₃ Ω F)
    (L : CorrespondenceLevel b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ') (s' : Module.End ℚ_[l] L.S.Z)
    (g : Option (Au l) → Module.End ℚ_[l] (Vp T φ θ)), IsActionFamily T k τ φ θ g →
  Vp T φ θ = LinearMap.range (mq T (Pic.push ζ') - 1) → (∀ y z, L.X.PicardSequenceMapsTo y z → L.X.PicardSequenceMapsTo (Pic.push ζ' ∘ y) (s' z)) →
  Submodule.span ℚ_[l] {x | ∃ z, L.S.at z 0 = 0 ∧ x = s' z - z} = LinearMap.range L.io ∧
    ∀ σ, IsIsometryFixingField L.k1 σ → ∀ v, L.S.V.g σ (L.io v) = L.io (g (some σ) v)
def LevelLogarithmVanishing : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F F' : Type) [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
    (b : ConstantFieldWithResidueMap l Ω κ) (e : κ) (ε : ℤˣ) (M : GaussModel b F) (M' : GaussModel b F') (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (τ' : Au l → ConstantPreservingAut₃ Ω F') (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F')
    (φ : Pic Ω F →+ Pic Ω F) (φ' : Pic Ω F' →+ Pic Ω F') (θ : ℂ_[l]) (N : ℕ) (ζ ζ' : ConstantPreservingAut₃ Ω F)
    (L : CorrespondenceLevel b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ') (w : Vp T' φ' (N * θ)), L.S'.V.L (L.S'.at (L.io' w) 0) = 0
end PadicSections.G.LocalCurveModels
