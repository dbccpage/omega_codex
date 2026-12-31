import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.LocalSystemInvariantCycle
import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.Statements

set_option autoImplicit false

noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped Classical
namespace ArtinGalois.TSpace
open ArtinGalois.HermitianSpaceCohomology ArtinGalois.MiddleSpaceCells ArtinGalois.MiddleSpaceTriangulation ArtinGalois.KernelFactor ArtinGalois.LocalSystemInvariantCycle

def ZTri2ExistsTC : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (N : ℕ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ)
    (k : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ), (∀ τ : K →+* ℂ, ¬ OverReal B.X τ) →
    p.Prime → p ≠ 2 → IsLevel B N 𝒰 → (Cg : Set Kˣ).Finite →
    (∀ g ∈ Cg, (g : K) * B.X.c (g : K) = 1) → Odd (Nat.card Cg) → IsDivisibleByPSqAndPrimesOfS (B := B) k → (∀ w ∈ Q₀, ArtinGalois.MiddleSpaceCells.Stable B w) →
    (∀ w, good₂ w < 2) →
    ∃ (Cl : Type) (_ : MulAction Cg Cl) (Xc : EquivariantCellComplex Cg Cl) (real : Cl → Set (Z 𝒰 Cg k)) (dat : Cl → Cell B N)
      (chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg k) (or : Cl → ℤ),
      IsZTri2 (B := B) (N := N) Cg Xc (fun g => Matrix.GeneralLinearGroup.mkOfDetNeZero
        (diagonal (Function.update 1 (Fin.last N) ((g : Kˣ) : K))) (by simp [det_diagonal, Fin.prod_univ_castSucc]))
        Cg 𝒰 k Q₀ good₂ real dat chart or ∧ (∀ σ, ∃ L, ArtinGalois.KernelFactor.IsLiftZ dat chart σ L) ∧ ArtinGalois.KernelFactor.Fine dat chart

def ZFromFan : Prop := ArtinGalois.TFan.FanEx → ArtinGalois.TFan.CommonRefine → ZTri2ExistsTC

end ArtinGalois.TSpace
