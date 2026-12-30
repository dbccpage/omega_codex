import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.Identity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def ev (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (w : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : ℂ := (s.map fun q => q.1 * der q.2 w g).sum
def pre (a : LieAlgebraBasisIndex k r) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) : List (ℂ × List (LieAlgebraBasisIndex k r)) := s.map fun q => (q.1, a :: q.2)
def scale₃ (c : ℂ) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) : List (ℂ × List (LieAlgebraBasisIndex k r)) := s.map fun q => (c * q.1, q.2)

lemma ev_cons (q : ℂ × List (LieAlgebraBasisIndex k r)) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (w : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    ev (q :: s) w g = q.1 * der q.2 w g + ev s w g := by simp [ev]
lemma ev_append (s₁ s₂ : List (ℂ × List (LieAlgebraBasisIndex k r))) (w : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    ev (s₁ ++ s₂) w g = ev s₁ w g + ev s₂ w g := by simp [ev]
lemma evalWords_scale (c : ℂ) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (w : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    ev (scale₃ c s) w g = c * ev s w g := by
  induction s with
  | nil => simp [ev, scale₃]
  | cons q s ih =>
    have e1 : scale₃ c (q :: s) = (c * q.1, q.2) :: scale₃ c s := rfl
    rw [e1, ev_cons, ev_cons, ih]; ring

lemma ev_lie (a : LieAlgebraBasisIndex k r) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (w : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r)
    (h : ∀ q ∈ s, DifferentiableAt ℝ (fun t : ℝ => der q.2 w (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0) :
    DifferentiableAt ℝ (fun t : ℝ => ev s w (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0 ∧
    RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (ev s w) g = ev (pre a s) w g := by
  induction s with
  | nil => simp [ev, pre, RamanujanSelberg.lie]
  | cons q s ih =>
    have hq := h q List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    have e1 : (fun t : ℝ => ev (q :: s) w (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) =
        fun t : ℝ => q.1 * der q.2 w (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit) +
          ev s w (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit) := funext fun t => ev_cons _ _ _ _
    refine ⟨?_, ?_⟩
    · rw [e1]; exact (hq.const_mul _).add ih1
    · have e2 : pre a (q :: s) = (q.1, a :: q.2) :: pre a s := rfl
      rw [e2, ev_cons, ← ih2]
      unfold RamanujanSelberg.lie
      rw [e1]
      exact ((hq.hasDerivAt.const_mul q.1).add ih1.hasDerivAt).deriv

end ArtinGaloisProofs.CapelliSmoothing
