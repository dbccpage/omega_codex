import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.GeneralisedEigenfunctions
noncomputable section
namespace ArtinSoluble.X.Fr.SphericalSpectralMeasure
open NumberField MeasureTheory Filter ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open scoped Classical

structure Calc (X : Type) [MeasurableSpace X] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  Φ : (X → ℂ) → H →L[ℂ] H
  μ : H → Measure X
  fin : ∀ w, IsFiniteMeasure (μ w)
  norm_sq : ∀ {m}, IsBoundedMeasurable₃ m → ∀ w, ‖Φ m w‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ w
  Φ_one : Φ 1 = 1
  Φ_star : ∀ {m}, IsBoundedMeasurable₃ m → Φ (star m) = star (Φ m)
  Φ_smul : ∀ {m}, IsBoundedMeasurable₃ m → ∀ c : ℂ, Φ (c • m) = c • Φ m
  Φ_mul : ∀ {m m'}, IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Φ (m * m') = Φ m * Φ m'
  Φ_add : ∀ {m m'}, IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Φ (m + m') = Φ m + Φ m'
attribute [instance] Calc.fin

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def deg (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) : ℕ :=
  (MulAction.orbit (RamanujanSelberg.KO v r) (y : _ ⧸ RamanujanSelberg.KO v r)).ncard

def Box (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Set (Dat k) := {x | (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ t : Fin r → ℂ,
  (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m}

def V (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : Submodule ℂ (RamanujanSelberg.G k r → ℂ) where
  carrier := {w | Z.L2 Sg w}
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ _ => rfl, MemLp.zero⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun a g => congrArg₂ (· + ·) (h.2.1 a g) (h'.2.1 a g),
    fun v hv x hx g => congrArg₂ (· + ·) (h.2.2.1 v hv x hx g) (h'.2.2.1 v hv x hx g), h.2.2.2.add h'.2.2.2⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun a g => congrArg (c * ·) (h.2.1 a g),
    fun v hv x hx g => congrArg (c * ·) (h.2.2.1 v hv x hx g), h.2.2.2.const_smul c⟩

structure Model (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  ι : V Z Sg →ₗ[ℂ] H
  dense : DenseRange ι
  inner_eq : ∀ w w' : V Z Sg, inner ℂ (ι w') (ι w) = ∫ g in Z.D, w.1 g * star (w'.1 g) ∂Z.μ
  T : ∀ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k) → H →L[ℂ] H
  T_ι : ∀ v ∉ Sg, ∀ y (w : V Z Sg), ∃ w' : V Z Sg, w'.1 = RamanujanSelberg.hecke v y w.1 ∧ T v y (ι w) = ι w'
  norm_le : ∀ v ∉ Sg, ∀ y, ‖T v y‖ ≤ deg v y
  star_T : ∀ v ∉ Sg, ∀ y, star (T v y) = T v y⁻¹

end ArtinSoluble.X.Fr.SphericalSpectralMeasure
