import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.Reduction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma der_star (β : RamanujanSelberg.G k r → ℂ) (hβ : IsSmoothAtInfinity₃ β) : ∀ l : List (LieAlgebraBasisIndex k r), der l (fun g => star (β g)) = fun g => star (der l β g) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext g
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l (fun g => star (β g))) g = star (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l β) g)
    rw [ih]
    unfold RamanujanSelberg.lie
    exact ((hβ l).2 a g).hasDerivAt.star.deriv

lemma smo_star_of_smo (β : RamanujanSelberg.G k r → ℂ) (hβ : IsSmoothAtInfinity₃ β) : IsSmoothAtInfinity₃ (fun g => star (β g)) := by
  intro l
  rw [der_star β hβ l]
  exact ⟨continuous_star.comp (hβ l).1, fun a g => ((hβ l).2 a g).hasDerivAt.star.differentiableAt⟩

lemma der_lin (f₁ f₂ : RamanujanSelberg.G k r → ℂ) (h1 : IsSmoothAtInfinity₃ f₁) (h2 : IsSmoothAtInfinity₃ f₂) (c : ℂ) :
    ∀ l : List (LieAlgebraBasisIndex k r), der l (fun g => f₁ g + c * f₂ g) = fun g => der l f₁ g + c * der l f₂ g := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext g
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l (fun g => f₁ g + c * f₂ g)) g =
      RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f₁) g + c * RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f₂) g
    rw [ih]
    unfold RamanujanSelberg.lie
    exact (((h1 l).2 a g).hasDerivAt.add (((h2 l).2 a g).hasDerivAt.const_mul c)).deriv

lemma smooth_add_const_mul₃ (f₁ f₂ : RamanujanSelberg.G k r → ℂ) (h1 : IsSmoothAtInfinity₃ f₁) (h2 : IsSmoothAtInfinity₃ f₂) (c : ℂ) : IsSmoothAtInfinity₃ (fun g => f₁ g + c * f₂ g) := by
  intro l
  rw [der_lin f₁ f₂ h1 h2 c l]
  exact ⟨(h1 l).1.add (continuous_const.mul (h2 l).1),
    fun a g => (((h1 l).2 a g).hasDerivAt.add (((h2 l).2 a g).hasDerivAt.const_mul c)).differentiableAt⟩

lemma conv_inv (Z : Fix k r) (γ α : RamanujanSelberg.G k r → ℂ) (h : RamanujanSelberg.G k r) :
    conv Z γ α h⁻¹ = conv Z (fun g => α g⁻¹) (fun g => γ g⁻¹) h := by
  haveI := Z.h
  unfold conv
  rw [← integral_mul_left_eq_self (fun y => γ y * α (y⁻¹ * h⁻¹)) h⁻¹]
  congr 1; funext z
  simp only [_root_.mul_inv_rev, inv_inv]
  rw [mul_comm]
  congr 2
  group

lemma lev_mono {L M : ℕ} (hM : 0 < M) (f : RamanujanSelberg.G k r → ℂ) (hf : Lev L f) : Lev (L * M) f := by
  intro u hu hv g
  refine hf u hu (fun v => ⟨(hv v).1, fun i j => ((hv v).2 i j).trans ?_⟩) g
  rw [Nat.cast_mul, map_mul]
  have h1 : Valued.v ((M : ℕ) : v.adicCompletion k) ≤ 1 :=
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (K := k) (v := v)).1 (natCast_mem _ M)
  exact mul_le_of_le_one_right' h1

end ArtinGaloisProofs.CapelliSmoothing
