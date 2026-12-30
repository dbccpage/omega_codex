import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.WordExpansion
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def prependWord (l : List (LieAlgebraBasisIndex k r)) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) : List (ℂ × List (LieAlgebraBasisIndex k r)) := s.map fun q => (q.1, l ++ q.2)
def cN (s : List (ℂ × List (LieAlgebraBasisIndex k r))) : ℝ := (s.map fun q => ‖q.1‖).sum

lemma der_append (l₁ l₂ : List (LieAlgebraBasisIndex k r)) (w : RamanujanSelberg.G k r → ℂ) : der (l₁ ++ l₂) w = der l₁ (der l₂ w) := by
  simp [der, List.foldr_append]

lemma der_ev (j m : ℕ) (w : RamanujanSelberg.G k r → ℂ) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (hs : ∀ q ∈ s, q.2.length ≤ m)
    (hw : HasContinuousRightDerivatives (j + m) w) : ∀ l : List (LieAlgebraBasisIndex k r), l.length ≤ j → der l (ev s w) = ev (prependWord l s) w := by
  intro l
  induction l with
  | nil => intro _; funext g; simp [prependWord, der]
  | cons a l ih =>
    intro hl
    have hl' : l.length < j := by simp at hl; omega
    have e1 : der (a :: l) (ev s w) = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l (ev s w)) := rfl
    rw [e1, ih hl'.le]
    funext g
    have hd : ∀ q ∈ prependWord l s, DifferentiableAt ℝ
        (fun t : ℝ => der q.2 w (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0 := by
      intro q hq
      simp only [prependWord, List.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      have := hs q' hq'
      exact (hw _ (by simp; omega)).2 (by simp; omega) a g
    rw [(ev_lie a _ w g hd).2]
    simp only [prependWord, pre, List.map_map]; rfl

lemma ev_cont (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (w : RamanujanSelberg.G k r → ℂ) (h : ∀ q ∈ s, Continuous (der q.2 w)) :
    Continuous (ev s w) := by
  induction s with
  | nil => exact continuous_const
  | cons q s ih =>
    have e : ev (q :: s) w = fun g => q.1 * der q.2 w g + ev s w g := funext fun g => ev_cons _ _ _ _
    rw [e]
    exact (continuous_const.mul (h q List.mem_cons_self)).add (ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

lemma ev_norm (μ : Measure (RamanujanSelberg.G k r)) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (w : RamanujanSelberg.G k r → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ q ∈ s, Continuous (der q.2 w) ∧ eLpNorm (der q.2 w) 2 μ ≤ ENNReal.ofReal B) :
    eLpNorm (ev s w) 2 μ ≤ ENNReal.ofReal (cN s * B) := by
  induction s with
  | nil =>
    have e : ev ([] : List (ℂ × List (LieAlgebraBasisIndex k r))) w = 0 := rfl
    simp [e]
  | cons q s ih =>
    have e : ev (q :: s) w = (fun g => q.1 • der q.2 w g) + ev s w := funext fun g => ev_cons _ _ _ _
    haveI : SecondCountableTopologyEither (RamanujanSelberg.G k r) ℂ := secondCountableTopologyEither_of_right _ _
    have hq := h q List.mem_cons_self
    have ih' := ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    have hc : Continuous (ev s w) := ev_cont s w fun q' hq' => (h q' (List.mem_cons_of_mem _ hq')).1
    rw [e]
    have m1 : AEStronglyMeasurable (fun g => q.1 • der q.2 w g) μ := (hq.1.const_smul q.1).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (ev s w) μ := hc.aestronglyMeasurable
    have h12 : (1 : ENNReal) ≤ 2 := by norm_num
    refine (CompatibilityTheory.MeasureTheory.eLpNorm_add_le m1 m2 h12).trans ?_
    rw [show (fun g => q.1 • der q.2 w g) = q.1 • der q.2 w from rfl, eLpNorm_const_smul]
    have hcN : cN (q :: s) = ‖q.1‖ + cN s := by simp [cN]
    have hs0 : 0 ≤ cN s := List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨q', -, rfl⟩; exact norm_nonneg _)
    rw [hcN, add_mul, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm_eq_enorm]
    exact add_le_add (mul_le_mul' le_rfl hq.2) ih'

end ArtinGaloisProofs.CapelliSmoothing
