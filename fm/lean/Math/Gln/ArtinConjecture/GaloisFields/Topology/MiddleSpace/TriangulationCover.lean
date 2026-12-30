import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.KernelFactor
import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.Triangulation
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped Classical
namespace ArtinGalois.KernelFactor
open ArtinGalois.HermitianSpaceCohomology ArtinGalois.MiddleSpaceCells ArtinGalois.TSpace ArtinGalois.MiddleSpaceTriangulation

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : HermitianSpaceCohomology.Base K p} {N : ℕ} {C : Type} [Group C] {Cl : Type}
  [MulAction C Cl] {Xc : EquivariantCellComplex C Cl} {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)} {Cg : Subgroup Kˣ} {kk : B.S → ℕ}
  (dat : Cl → Cell B N) (chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg kk)

def IsLiftZ (σ : Cl) (L : (Fin (Xc.dim σ + 1) → ℝ) → ((dat σ).E → Set.Icc (0 : ℝ) 1) × DetOneMajorants B N) : Prop :=
  ContinuousOn L (stdSimplex ℝ _) ∧ ∀ x ∈ stdSimplex ℝ (Fin (Xc.dim σ + 1)), chart σ x = Quot.mk _ (⟨dat σ, L x⟩ : Raw B N)

def Fine : Prop := {σ | ¬ ∃ L, IsLiftZ dat chart σ L ∧ ∃ v ∈ (dat σ).lo, v ≠ 0 ∧
  ∀ x ∈ stdSimplex ℝ (Fin (Xc.dim σ + 1)), len2 1 ((L x).2 : RealMajorant B (N + 1)) v < 1}.Finite

variable {ofC : C → Kˣ} {Q₀ : Finset (PlaceOfField K)} {good₂ : PlaceOfField K → ℕ}
def CovOf (Zc : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂) : Prop := ∃ L : ∀ σ, _, (∀ σ, IsLiftZ dat chart σ (L σ) ∧
    Zc.dat (Zc.rep σ) = dat σ ∧ Zc.maj (Zc.rep σ) = (fun x => ((L σ x).2 : RealMajorant B (N + 1))) '' stdSimplex ℝ _) ∧
  ∀ τ σ (g : EqualDetSubgroup 𝒰 Cg kk), Zc.π g = 1 → (Zc.face (g • Zc.rep τ) (Zc.rep σ) ↔
    ∀ x ∈ stdSimplex ℝ (Fin (Xc.dim τ + 1)), ∃ y ∈ stdSimplex ℝ (Fin (Xc.dim σ + 1)), ∃ a : Raw B N,
      Moved g.1.1 g.1.2⁻¹ ⟨dat τ, L τ x⟩ a ∧ Glue a ⟨dat σ, L σ y⟩)

def CovEx : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N))
  (Cg : Subgroup Kˣ) (kk : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ) (C : Type) [Group C] (Cl : Type) [MulAction C Cl]
  (Xc : EquivariantCellComplex C Cl) (ofC : C → GL (Fin (N + 1)) K) (real : Cl → Set (Z 𝒰 Cg kk)) (dat : Cl → Cell B N)
  (chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg kk) (or : Cl → ℤ),
  p.Prime → p ≠ 2 → IsLevel B N 𝒰 → (Cg : Set Kˣ).Finite → (∀ g ∈ Cg, (g : K) * B.X.c (g : K) = 1) → Odd (Nat.card Cg) →
  IsDivisibleByPSqAndPrimesOfS (B := B) kk → (∀ w ∈ Q₀, Stable B w) →
  (∀ g, ofC g = Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal (Function.update 1 (Fin.last N) (ofC g).1.det))
    (by simp [det_diagonal, Fin.prod_univ_castSucc, (Matrix.isUnits_det_units (ofC g)).ne_zero])) →
  (∀ ς ∈ Cg, ∃! g, Matrix.GeneralLinearGroup.det (ofC g) = ς) →
  IsZTri C Xc ofC Cg 𝒰 kk Q₀ good₂ real dat chart or → (∀ σ, ∃ L, IsLiftZ dat chart σ L) → Fine dat chart →
  ∃ Zc : Cov C Xc (fun g => Matrix.GeneralLinearGroup.det (ofC g)) 𝒰 Cg kk Q₀ good₂, CovOf dat chart Zc

end ArtinGalois.KernelFactor
