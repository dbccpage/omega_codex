import Gln.Functoriality.SmallRank.Statements.AbelianSurfaces.RealEndomorphisms
open CategoryTheory Limits AlgebraicGeometry NumberField Polynomial
open scoped MonObj Obj Classical
noncomputable section
namespace AbelianSurfaceModularity
variable (A : Over (Spec (.of ℚ))) [GrpObj A]
abbrev IntegersLocalizedAtPrime (v : RamanujanSelberg.Pl ℚ) : Type := Localization.subalgebra.ofField ℚ v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors
def Good (v : RamanujanSelberg.Pl ℚ) : Prop := ∃ (𝒜 : Over (Spec (.of (IntegersLocalizedAtPrime v)))) (_ : GrpObj 𝒜), SmoothOfRelativeDimension 2 𝒜.hom ∧
  IsProper 𝒜.hom ∧ GeometricallyConnected 𝒜.hom ∧
  ∃ e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (IntegersLocalizedAtPrime v) ℚ)))).obj 𝒜 ≅ A, IsMonHom e.hom
def LocalAt (S : RamanujanSelberg.RealIsobaricSum ℚ) (v : RamanujanSelberg.Pl ℚ) (f : ℤ[X]) : Prop := ∃ a : Multiset ℂ, S.HasIsobaricSatakeParameters v a ∧
  f.map (Int.castRingHom ℂ) = (a.map fun z : ℂ => X - C (((√(RamanujanSelberg.q v) : ℝ) : ℂ) * z)).prod ∧
  ∀ (P : Ideal (𝓞 Qbar)) (σ : Γ) (n : ℕ), P.IsPrime → P.under (𝓞 ℚ) = v.asIdeal →
    (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → (n : 𝓞 Qbar) ∉ P → HasCharpoly A n σ f
def ModularOff (T : Set (RamanujanSelberg.Pl ℚ)) : Prop := T.Finite ∧ ∃ (S : RamanujanSelberg.RealIsobaricSum ℚ) (f : RamanujanSelberg.Pl ℚ → ℤ[X]), S.rank = 4 ∧ S.Unitary ∧
  (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, 1 / 2, -1 / 2, -1 / 2}) ∧ (∀ v ∉ T, LocalAt A S v (f v)) ∧
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
    HasProd (fun v : {v // v ∉ T} => (aeval ((RamanujanSelberg.q v.1 : ℂ) ^ (-s)) (f v.1).reverse)⁻¹) (L s)
def Final : Prop := ∀ (A : Over (Spec (.of ℚ))) [GrpObj A], IsProperSurface A →
  PotentiallyAbelian A ∨ EndRealNeInt A → ModularOff A {v | ¬ Good A v}
end AbelianSurfaceModularity
