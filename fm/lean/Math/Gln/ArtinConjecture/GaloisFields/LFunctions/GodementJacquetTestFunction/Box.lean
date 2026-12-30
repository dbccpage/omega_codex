import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.PiecewiseConstantIntegral
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox
variable {x : LF}

theorem norm_ϖ (D : Ms x) : ‖(D.ϖ : x.K)‖ = (SymplecticTransfer.qv x.v)⁻¹ := by
  have h := D.unif
  unfold RamanujanSelberg.Unif at h
  rw [NumberField.FinitePlace.norm_def, h]
  have hne : WithZero.exp (-1 : ℤ) ≠ 0 := WithZero.exp_ne_zero
  have e : Multiplicative.toAdd (WithZero.unzero hne) = -1 := by
    rw [WithZero.toAdd_unzero_eq_log, WithZero.log_exp]
  rw [WithZeroMulInt.toNNReal_neg_apply _ hne, e]
  simp [SymplecticTransfer.qv]


def Box (n : ℕ) (r : ℝ) (A d m : ℤ) : Set (Matrix (Fin n) (Fin n) x.K) :=
  {M | ∀ i j : Fin n, (i.val = 0 → j.val = 0 → ‖M i j‖ ≤ r ^ A) ∧ (i.val = 0 → j.val ≠ 0 → ‖M i j‖ ≤ r ^ d) ∧
    (i.val ≠ 0 → ‖M i j - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ r ^ m)}

def BoxDeterminantShell (n : ℕ) (r : ℝ) (A d m k : ℤ) : Set (x.G n) := {g | g.val ∈ Box n r A d m ∧ ‖g.val.det‖ = r ^ k}

def BoxDecomposition : Prop := ∀ (x : LF) (n : ℕ) (σ : Irr x n) (D : Ms x) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (m : ℕ) (d : ℤ),
  2 ≤ n → 1 ≤ m → IsWhittakerFunctional₄ σ D.ψ Λ → (∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → σ.π (dgG n u) a = a) →
  (∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m, σ.π g a = a) → (∀ y : x.K, ‖y‖ ≤ ‖(D.ϖ : x.K)‖ ^ d → D.ψ y = 1) →
  ∀ g : x.G n, g.val ∈ Box n ‖(D.ϖ : x.K)‖ (d - m) d m →
    (∃ k : ℤ, ‖g.val.det‖ = ‖(D.ϖ : x.K)‖ ^ k) ∧
    (∀ k : ℤ, ‖g.val.det‖ = ‖(D.ϖ : x.K)‖ ^ k → Λ (σ.π g a) = Λ (σ.π (dgG n (D.ϖ ^ k)) a)) ∧
    ∀ j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) (m + m + d.natAbs),
      (j * g).val ∈ Box n ‖(D.ϖ : x.K)‖ (d - m) d m ∧ ‖(j * g).val.det‖ = ‖g.val.det‖

def WhittakerDiagonalVanishing : Prop := ∀ (x : LF) (n : ℕ) (σ : Irr x n) (D : Ms x) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (m : ℕ) (d : ℤ),
  2 ≤ n → 1 ≤ m → IsWhittakerFunctional₄ σ D.ψ Λ → (∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m, σ.π g a = a) →
  (∃ y : x.K, ‖y‖ ≤ ‖(D.ϖ : x.K)‖ ^ (d - 1) ∧ D.ψ y ≠ 1) →
  ∀ k : ℤ, k < d - m → Λ (σ.π (dgG n (D.ϖ ^ k)) a) = 0

def BoxVolumeDecomposition : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (μ : Measure (x.G n)) (m : ℕ) (d : ℤ), 2 ≤ n → 1 ≤ m →
  μ.IsHaarMeasure →
  (∀ k, MeasurableSet (BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m k)) ∧ (∀ k, μ (BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m k) < ⊤) ∧
  0 < μ.real (BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m (d - m)) ∧
  ∀ k : ℤ, μ.real (BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m k) = if d - m ≤ k then
    ‖(D.ϖ : x.K)‖ ^ (-((k - (d - m)) * ((n : ℤ) - 1))) * μ.real (BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m (d - m)) else 0

def BoxIndicatorSchwartz : Prop := ∀ (x : LF) (n : ℕ) (D : Ms x) (A d m : ℤ),
  IsSchwartzVanishingIf false (fun M : Matrix (Fin n) (Fin n) x.K => if M ∈ Box n ‖(D.ϖ : x.K)‖ A d m then (1 : ℂ) else 0)

end ArtinGaloisProofs.GodementJacquetBox
