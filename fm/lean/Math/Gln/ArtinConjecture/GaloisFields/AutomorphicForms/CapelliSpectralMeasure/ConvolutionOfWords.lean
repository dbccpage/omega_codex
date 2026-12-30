import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.Composition
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma ev1 (c : ℂ) (m : List (LieAlgebraBasisIndex k r)) (α : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : ev [(c, m)] α g = c * der m α g := by
  simp [ev]

lemma neg_derivative_evalWords_singleton (α : RamanujanSelberg.G k r → ℂ) (hα : IsSmoothAtInfinity₃ α) (a : LieAlgebraBasisIndex k r) (c : ℂ) (m : List (LieAlgebraBasisIndex k r)) :
    (fun h => -(der [a] (ev [(c, m)] α) h)) = ev [(-c, a :: m)] α := by
  funext g
  rw [der_one, (ev_lie a [(c, m)] α g (by intro q hq; simp at hq; subst hq; exact (hα m).2 a g)).2]
  simp [ev, pre]

lemma R_kernel_smul (Z : Fix k r) (κ F : RamanujanSelberg.G k r → ℂ) (c : ℂ) : Z.R (fun x => c * κ x) F = fun g => c * Z.R κ F g := by
  funext g; unfold Fix.R; rw [← integral_const_mul]; congr 1; funext h; ring

lemma R_kernel_add (Z : Fix k r) (κ₁ κ₂ F : RamanujanSelberg.G k r → ℂ) (h1 : Continuous κ₁) (h1s : HasCompactSupport κ₁)
    (h2 : Continuous κ₂) (h2s : HasCompactSupport κ₂) (hF : Continuous F) (g : RamanujanSelberg.G k r) :
    Z.R (fun x => κ₁ x + κ₂ x) F g = Z.R κ₁ F g + Z.R κ₂ F g := by
  haveI := Z.h
  have i1 : Integrable (fun h => κ₁ h * F (g * h)) Z.μ :=
    (h1.mul (hF.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport h1s.mul_right
  have i2 : Integrable (fun h => κ₂ h * F (g * h)) Z.μ :=
    (h2.mul (hF.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport h2s.mul_right
  unfold Fix.R
  rw [← integral_add i1 i2]; congr 1; funext h; ring

lemma R_const_mul_add (Z : Fix k r) (κ F₁ F₂ : RamanujanSelberg.G k r → ℂ) (hκ : Continuous κ) (hκs : HasCompactSupport κ)
    (h1 : Continuous F₁) (h2 : Continuous F₂) (c : ℂ) (g : RamanujanSelberg.G k r) :
    Z.R κ (fun x => c * F₁ x + F₂ x) g = c * Z.R κ F₁ g + Z.R κ F₂ g := by
  haveI := Z.h
  have i1 : Integrable (fun h => κ h * F₁ (g * h)) Z.μ :=
    (hκ.mul (h1.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hκs.mul_right
  have i2 : Integrable (fun h => κ h * F₂ (g * h)) Z.μ :=
    (hκ.mul (h2.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hκs.mul_right
  unfold Fix.R
  rw [← integral_const_mul, ← integral_add (i1.const_mul c) i2]; congr 1; funext h; ring

lemma R_fun_ev (Z : Fix k r) (κ : RamanujanSelberg.G k r → ℂ) (hκ : Continuous κ) (hκs : HasCompactSupport κ)
    (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (F : RamanujanSelberg.G k r → ℂ) (hF : ∀ q ∈ s, Continuous (der q.2 F)) (g : RamanujanSelberg.G k r) :
    Z.R κ (ev s F) g = (s.map fun q => q.1 * Z.R κ (der q.2 F) g).sum := by
  induction s with
  | nil =>
    have e : ev ([] : List (ℂ × List (LieAlgebraBasisIndex k r))) F = fun _ => 0 := rfl
    rw [e]; simp [Fix.R]
  | cons q s ih =>
    have e : ev (q :: s) F = fun x => q.1 * der q.2 F x + ev s F x := funext fun x => ev_cons _ _ _ _
    have hs : ∀ q' ∈ s, Continuous (der q'.2 F) := fun q' h => hF q' (List.mem_cons_of_mem _ h)
    rw [e, R_const_mul_add Z κ _ _ hκ hκs (hF q List.mem_cons_self) (ev_cont s F hs), ih hs]
    simp

end ArtinGaloisProofs.CapelliSmoothing
