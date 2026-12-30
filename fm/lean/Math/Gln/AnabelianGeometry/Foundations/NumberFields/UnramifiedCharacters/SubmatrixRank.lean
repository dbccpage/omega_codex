import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

def o {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι k) : ℕ :=
  ((univ : Finset (Finset ι × Finset ι)).filter fun IJ => Disjoint IJ.1 IJ.2).sup
    fun IJ => (A.submatrix (fun i : IJ.1 => i.1) (fun j : IJ.2 => j.1)).rank

def MatrixPencil {k : Type} [Field k] [CharP k 2] {B : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Fin B → Matrix ι ι Z2) (μ : Fin B → k) : Matrix ι ι k :=
  ∑ j, μ j • (A j).map (ZMod.castHom (dvd_refl 2) k)

def SymmetricFormModTwoProperty : Prop := ∀ (V : Type) [AddCommGroup V] [Module Z2 V] [Module.Finite Z2 V]
  (b : LinearMap.BilinForm Z2 V), b.IsSymm → b.Nondegenerate → ∀ Λ L : Submodule Z2 V,
  b.orthogonal Λ = Λ →
  2 * Module.finrank Z2 (Λ ⊓ L : Submodule Z2 V) + Module.finrank Z2 V =
    2 * Module.finrank Z2 (Λ ⊓ b.orthogonal L : Submodule Z2 V) + 2 * Module.finrank Z2 L

def SubspacePairRankProperty : Prop := ∀ (V : Type) [AddCommGroup V] [Module Z2 V] [Module.Finite Z2 V]
  (X Y : Submodule Z2 V) (ρ : ℕ), Module.finrank Z2 X = ρ → Module.finrank Z2 Y = ρ →
  ∃ φ : V →ₗ[Z2] (Fin ρ → Z2), Disjoint X (LinearMap.ker φ) ∧ Disjoint Y (LinearMap.ker φ)

def DiagonalShiftExists : Prop := ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K),
  ∃ D : ι → K, (A - Matrix.diagonal D).rank ≤ 3 * o A

def MatrixPencilClosedFieldProperty : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (B : ℕ) (ι : Type) [Fintype ι]
  [DecidableEq ι] (n : ℕ) (A : Fin B → Matrix ι ι Z2), ∃ U : Submodule Z2 (Fin B → Z2),
  (∀ z ∈ U, o (MatrixPencil A z) ≤ B * n) ∧
  ∀ μ : Fin B → k, o (MatrixPencil A μ) ≤ n →
    μ ∈ Submodule.span k ((fun (z : Fin B → Z2) (j : Fin B) => ZMod.castHom (dvd_refl 2) k (z j)) '' (U : Set (Fin B → Z2)))

def MatrixPencilUniformBound : Prop := ∀ B ν : ℕ, ∃ n : ℕ, ∀ (k : Type) [Field k] [CharP k 2] (ι : Type) [Fintype ι]
  [DecidableEq ι] (A : Fin B → Matrix ι ι Z2) (p : ι → ℕ),
  (∀ μ : Fin B → k, μ ≠ 0 → n ≤ o (MatrixPencil A μ)) → (∀ i, n ≤ #{j | p j = p i}) →
  ∃ I : Finset ι,
    (∀ μ : Fin B → k, μ ≠ 0 →
      ν ≤ ((MatrixPencil A μ).submatrix (fun i : I => i.1) (fun j : (Iᶜ : Finset ι) => j.1)).rank) ∧
    ∀ i, ν ≤ #{j ∈ I | p j = p i} ∧ ν ≤ #{j ∈ Iᶜ | p j = p i}

end CharactersAndValuations
end G
end PadicSections
