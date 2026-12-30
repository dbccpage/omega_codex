import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part12
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
section defs
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}
def Arc (a : RamanujanSelberg.G k N) : Prop := ∀ i j, (a.val i j).2 = if i = j then 1 else 0
def HasTrivialInfiniteComponents (u : RamanujanSelberg.G k N) : Prop := ∀ i j, (u.val i j).1 = if i = j then 1 else 0
def ht (a : RamanujanSelberg.G k N) : ℝ := ∏ w : InfinitePlace k, (ArtinGalois.KA.entrywiseNorm (cI w a) * ArtinGalois.KA.entrywiseNorm (cI w a⁻¹))
structure IsAlgebraicallyAutomorphic (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (F : RamanujanSelberg.G k N → ℂ) : Prop where
  linv : ∀ (γ : GL (Fin N) k) g, F (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ * g) = F g
  cen : ∀ z : (RamanujanSelberg.Ad k)ˣ, c z.val = z.val → ∀ g, F (g * RamanujanSelberg.blockScalarDiagonal N z) = F g
  fin : ∃ U : Set (RamanujanSelberg.G k N), IsOpen U ∧ (1 : RamanujanSelberg.G k N) ∈ U ∧ ∀ u ∈ U, HasTrivialInfiniteComponents u → ∀ g, F (g * u) = F g
structure IsSmoothUniformModerateGrowth (F : RamanujanSelberg.G k N → ℂ) : Prop where
  smooth : ∀ m : List (LieAlgebraBasisIndex k N), Continuous (der m F) ∧ ∀ (a : LieAlgebraBasisIndex k N) (y : RamanujanSelberg.G k N),
    DifferentiableAt ℝ (fun t : ℝ => der m F (y * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0
  growth : ∀ Ω : Set (RamanujanSelberg.G k N), IsCompact Ω → ∃ p : ℝ, ∀ m : List (LieAlgebraBasisIndex k N), ∃ C : ℝ,
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a : RamanujanSelberg.G k N, Arc a → ‖der m F (x * a * y)‖ ≤ C * ht a ^ p
end defs

def CuspBd : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (F : RamanujanSelberg.G k N → ℂ),
  1 ≤ N → IsConj c → IsAlgebraicallyAutomorphic c F → IsSmoothUniformModerateGrowth F →
  (∀ r, 0 < r → r < N → ∀ (μ : MeasureTheory.Measure (RamanujanSelberg.Blk N r → RamanujanSelberg.Ad k)) [μ.IsAddHaarMeasure]
    (D : Set (RamanujanSelberg.Blk N r → RamanujanSelberg.Ad k)), MeasureTheory.IsAddFundamentalDomain
      (AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk N r => AdeleRing.principalSubgroup (𝓞 k) k) D μ →
    ∀ y, ∫ x in D, F (RamanujanSelberg.uni x * y) ∂μ = 0) → ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C
end ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound
