import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.LocalGodementJacquet
import Gln.ArtinConjecture.GaloisFields.Statements.MatrixSchwartzFunctions.EquivariantMap
set_option autoImplicit false
open MeasureTheory Matrix Complex Polynomial LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Z
variable {x : LF} {n : ℕ}
abbrev Fn (x : LF) (n : ℕ) : Type := Matrix (Fin n) (Fin n) x.K → ℂ
def IsSchwartzVanishingIf (z : Bool) (φ : Fn x n) : Prop := φ ∈ MatrixSchwartzSpace x n ∧ (z = true → φ 0 = 0)
def rt (g : x.G n) (φ : Fn x n) : Fn x n := fun l => φ (l * g⁻¹.val)
def IsZetaMatrixCoefficient (L : LL) (μ : Measure (x.G n)) (Φ : x.W) {σ τ : Irr x n} (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (φ : Fn x n) (a : σ.V) (b : τ.V)
    (e : ℤ →₀ ℂ) : Prop := ∃ c : ℝ, ∀ s : ℂ, c < s.re →
  godementJacquetZeta₂ μ φ (fun g => B (σ.π g a) b) s * (L.r x n σ).WeilDeligneLFactorInv Φ s = e.sum fun k r => r * (x.q : ℂ) ^ (-(k * s))
def AllL (P : ∀ (_ : LL) (x : LF) (n : ℕ) (σ τ : Irr x n), (σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) → Measure (x.G n) → x.W → Prop) : Prop :=
  ∀ L x n σ τ B μ Φ, 0 < n → σ.Generic → μ.IsHaarMeasure → B ≠ 0 → (∀ g a b, B (σ.π g a) (τ.π g b) = B a b) → LF.deg Φ = -1 →
    P L x n σ τ B μ Φ
def godementJacquetPairs (D : Ms x) (μ : Measure (x.G n)) {σ τ : Irr x n} (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) : Set ((ℂ → ℂ) × (ℂ → ℂ)) :=
  {Ψ | ∃ a b φ, IsSchwartzVanishingIf false φ ∧ Ψ = (godementJacquetZeta₂ μ φ fun g => B (σ.π g a) b, godementJacquetZeta₂ μ (godementJacquetFourier D φ) fun g => B (σ.π g⁻¹ a) b)}
def GodementJacquetGeneric : Prop := AllL fun L x n σ _ B μ Φ => ∀ (D : Ms x) (V' : WD x n), (L.r x n σ).IsDual V' →
  HasLocalFactors x (godementJacquetPairs D μ B) ((L.r x n σ).WeilDeligneLFactorInv Φ) (V'.WeilDeligneLFactorInv Φ) ((L.r x n σ).eps L.ε Φ D.ψ)
def Far (f g : ℂ → ℂ) : Prop := ∃ c : ℝ, ∀ s : ℂ, c < s.re → f s = g s
def GodementJacquetInJPSSSpan : Prop := AllL fun _ x n σ _ B μ _ => 2 ≤ n → ∀ D : Ms x, ∀ Ψ ∈ godementJacquetPairs D μ B, ∃ (r : ℕ) (W : Fin r → x.G n → ℂ),
  (∀ i, W i ∈ σ.Wh D.ψ) ∧ Far Ψ.1 (fun s => ∑ i, RankinSelbergIntegralLowerRank D 0 (W i) (fun _ : x.G 1 => 1) s) ∧
  Far Ψ.2 fun s => ∑ i, RankinSelbergIntegralLowerRank D (n - 2) (partialLongWeylTranslate 1 (tilde (W i))) (fun _ : x.G 1 => 1) s
def JPSSInGodementJacquetSpan : Prop := AllL fun _ x n σ _ B μ _ => 2 ≤ n → ∀ D : Ms x, ∀ W ∈ σ.Wh D.ψ,
  ∃ Z ∈ Submodule.span ℂ (Prod.fst '' godementJacquetPairs D μ B), Far Z (RankinSelbergIntegralLowerRank D 0 W fun _ : x.G 1 => 1)
def GodementJacquetGenericOfJPSS : Prop := LocalCorrespondence.LLC → GodementJacquetInJPSSSpan → JPSSInGodementJacquetSpan → GodementJacquetGeneric
def LocalBiequivariantFactorisation : Prop := L5 → GodementJacquetGeneric → AllL fun L x n σ τ B μ Φ => ∀ (R : Type) [CommRing R] [Algebra ℂ R] (X : Type)
  [AddCommGroup X] [Module R X] [Module ℂ X] [IsScalarTower ℂ R X] (ψ : x.Kˣ →* Rˣ) (T : Rˣ) (ϖ : x.Kˣ)
  (Λ : Fn x n →ₗ[ℂ] σ.V →ₗ[ℂ] σ.V ⊗[ℂ] X) (z : Bool) (H : Polynomial ℂ), Gen R X ψ → (∀ u : x.Kˣ, ‖u.val‖ = 1 → ψ u = 1) →
  RamanujanSelberg.Unif x.v ϖ → (T : R) = (x.q : ℂ) ^ (((n : ℂ) - 1) / 2) • (ψ ϖ : R) →
  (∀ s : ℂ, H.eval ((x.q : ℂ) ^ (-s)) = (L.r x n σ).WeilDeligneLFactorInv Φ s) →
  (∀ φ g a, IsSchwartzVanishingIf z φ → Λ (lt g φ) a = act σ ψ g (Λ φ a) ∧ Λ (rt g φ) a = TensorProduct.map .id
    ((LinearMap.lsmul R X ((ψ (GeneralLinearGroup.det g) : Rˣ) : R)).restrictScalars ℂ) (Λ φ (σ.π g a))) →
  ∃ m : X, ∀ φ a b e, IsSchwartzVanishingIf z φ → IsZetaMatrixCoefficient L μ Φ B φ a b e →
    aeval (T : R) H • TensorProduct.lift ((LinearMap.lsmul ℂ X).comp (B.flip b)) (Λ φ a) =
      e.sum fun k r => r • ((T ^ k : Rˣ) : R) • m
def IOp : Prop := LocalCorrespondence.LLC → GodementJacquetGeneric → GodementJacquetUnramified → AllL fun L x n σ τ B μ Φ => (∀ φ a b, IsSchwartzVanishingIf false φ → ∃! e, IsZetaMatrixCoefficient L μ Φ B φ a b e) ∧
  (μ (RamanujanSelberg.KO x.v n) = 1 → ∀ a b, (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k a = a) → (∀ k ∈ RamanujanSelberg.KO x.v n, τ.π k b = b) →
    IsZetaMatrixCoefficient L μ Φ B (fun l => if ∀ i j, ‖l i j‖ ≤ 1 then 1 else 0) a b (Finsupp.single 0 (B a b))) ∧
  ∀ (D : Ms x) φ a b e e', IsSchwartzVanishingIf false φ → IsZetaMatrixCoefficient L μ Φ B φ a b e → IsZetaMatrixCoefficient L μ Φ B.flip (godementJacquetFourier D φ) b a e' → ∀ s : ℂ,
    (e'.sum fun k r => r * (x.q : ℂ) ^ (-(k * (1 - s)))) =
      (L.r x n σ).eps L.ε Φ D.ψ s * e.sum fun k r => r * (x.q : ℂ) ^ (-(k * s))
def Weak : Prop := LocalCorrespondence.LLC → GodementJacquetGeneric → AllL fun L x n σ τ B μ Φ => Module.finrank ℂ σ.V ≠ 1 → ∀ D : Ms x,
  (∃ (r : ℕ) (φ : Fin r → Fn x n) (a : Fin r → σ.V) (b : Fin r → τ.V) (e : Fin r → ℤ →₀ ℂ),
    (∀ i, IsSchwartzVanishingIf true (φ i) ∧ IsZetaMatrixCoefficient L μ Φ B (φ i) (a i) (b i) (e i)) ∧ ∑ i, e i = Finsupp.single 0 1) ∧
  ∃ (r : ℕ) (φ : Fin r → Fn x n) (a : Fin r → σ.V) (b : Fin r → τ.V) (e : Fin r → ℤ →₀ ℂ),
    (∀ i, IsSchwartzVanishingIf false (φ i) ∧ godementJacquetFourier D (φ i) 0 = 0 ∧ IsZetaMatrixCoefficient L μ Φ B (φ i) (a i) (b i) (e i)) ∧ ∑ i, e i = Finsupp.single 0 1
def GodementJacquetSphericalOfLLC : Prop := LocalCorrespondence.LLC → GodementJacquetUnramified
end ArtinGalois.Z
