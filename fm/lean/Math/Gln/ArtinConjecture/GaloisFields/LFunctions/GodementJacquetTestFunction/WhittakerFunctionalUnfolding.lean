import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.FixedVectorPairing
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox
variable {x : LF}

def IsWhittakerFunctional₄ {n : ℕ} (σ : Irr x n) (ψ : AddChar x.K Circle) (Λ : σ.V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
    Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b

def dgG (n : ℕ) (u : x.Kˣ) : x.G n where
  val := diagonal fun i => if i.val = 0 then (u : x.K) else 1
  inv := diagonal fun i => if i.val = 0 then ((u⁻¹ : x.Kˣ) : x.K) else 1
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; split_ifs <;> simp
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; split_ifs <;> simp

def Ser (D : Ms x) (f : ℤ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℤ, f k * (((‖(D.ϖ : x.K)‖ ^ k : ℝ)) : ℂ) ^ (s - ((n : ℂ) - 1) / 2)

def WhittakerUnitAveraging : Prop := ∀ (x : LF) (n : ℕ) (σ : Irr x n) (D : Ms x), 2 ≤ n → ∀ W ∈ σ.Wh D.ψ,
  ∃ (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (c : ℂ), IsWhittakerFunctional₄ σ D.ψ Λ ∧ (∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → σ.π (dgG n u) a = a) ∧
    ∀ s, RankinSelbergIntegralLowerRank D 0 W (fun _ : x.G 1 => 1) s = c * Ser D (fun k => Λ (σ.π (dgG n (D.ϖ ^ k)) a)) n s

def Core : Prop := ∀ (x : LF) (n : ℕ) (σ : Irr x n) (μ : Measure (x.G n)) (D : Ms x), 2 ≤ n → μ.IsHaarMeasure →
  ∀ (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V), IsWhittakerFunctional₄ σ D.ψ Λ → (∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → σ.π (dgG n u) a = a) →
  ∃ (J : Subgroup (x.G n)) (φ : Fn x n) (c : ℂ), c ≠ 0 ∧ IsOpen (J : Set (x.G n)) ∧ IsCompact (J : Set (x.G n)) ∧
    IsSchwartzVanishingIf false φ ∧ (∀ g : x.G n, φ g.val ≠ 0 → ∀ j ∈ J, Λ (σ.π (j * g) a) = Λ (σ.π g a)) ∧
    ∀ s, godementJacquetZeta₂ μ φ (fun g => Λ (σ.π g a)) s = c * Ser D (fun k => Λ (σ.π (dgG n (D.ϖ ^ k)) a)) n s

theorem unfold_of (hP : WhittakerUnitAveraging) (hC : Core) : Unfold := by
  intro x n σ μ D h2 hμ W hW
  obtain ⟨Λ, a, c₁, hΛ, ha, hPs⟩ := hP x n σ D h2 W hW
  obtain ⟨J, φ, c₂, hc₂, hJ, hJc, hφ, hL, hZ⟩ := hC x n σ μ D h2 hμ Λ a hΛ ha
  refine ⟨J, φ, Λ, a, c₁ / c₂, hJ, hJc, hφ, hL, 0, fun s _ => ?_⟩
  show c₁ / c₂ * godementJacquetZeta₂ μ φ (fun g => Λ (σ.π g a)) s = RankinSelbergIntegralLowerRank D 0 W (fun _ : x.G 1 => 1) s
  rw [hZ s, hPs s, ← mul_assoc, div_mul_cancel₀ _ hc₂]

theorem jpssInGodementJacquetSpan_of_unitAveraging (hP : WhittakerUnitAveraging) (hC : Core) : ArtinGalois.Z.JPSSInGodementJacquetSpan := jpssInGodementJacquetSpan_of_unfold (unfold_of hP hC)

end ArtinGaloisProofs.GodementJacquetBox
