import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.SimpleRoots
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.EvaluationMap
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace ParameterDivisionGenerator
open GeneratorRootEvaluation SeriesEvaluationValue
variable {B L : Type} [Field B] [Field L] [Algebra B L] (Q : HPlace B L)
  (W : Submodule B L) (h1 : 1 ∈ W) (hm : ∀ x y, x ∈ W → y ∈ W → x * y ∈ W) (e : L → B)
  (hv : ∀ h ∈ W, Val Q h (e h))

theorem claim_of_gen (t : L) (ht : t ∈ W) (G : Set L) (hG : W = Submodule.span B G)
    (hgen : ∀ g (hg : g ∈ W), g ∈ G → Gd (evA Q W h1 hm e hv) ⟨t, ht⟩ ⟨g, hg⟩) :
    ∀ h ∈ W, ∃ S' ∈ W, ∃ a' ∈ W, e S' ≠ 0 ∧ S' * (h - algebraMap B L (e h)) = (t - algebraMap B L (e t)) * a' := by
  have key : ∀ h (hh : h ∈ W), Gd (evA Q W h1 hm e hv) ⟨t, ht⟩ ⟨h, hh⟩ := by
    intro h hh
    have hh' := hh
    rw [hG] at hh'
    induction hh' using Submodule.span_induction with
    | mem x hx => exact hgen x _ hx
    | zero =>
      convert good_algebraMap (evA Q W h1 hm e hv) ⟨t, ht⟩ 0 using 1
      ext; simp
    | add x y hx hy ihx ihy =>
      have := good_add₃ (evA Q W h1 hm e hv) ⟨t, ht⟩ (ihx (hG ▸ hx)) (ihy (hG ▸ hy))
      exact this
    | smul c x hx ihx =>
      have := good_mul₂ (evA Q W h1 hm e hv) ⟨t, ht⟩ (good_algebraMap (evA Q W h1 hm e hv) ⟨t, ht⟩ c) (ihx (hG ▸ hx))
      have e2 : (algebraMap B (W.toSubalgebra h1 hm) c * ⟨x, hG ▸ hx⟩) = ⟨c • x, hh⟩ := by
        ext; simp [Algebra.smul_def]
      rwa [e2] at this
  intro h hh
  obtain ⟨S, a, hS, he⟩ := key h hh
  refine ⟨S, S.2, a, a.2, hS, ?_⟩
  have := congrArg Subtype.val he
  simpa [evA_apply] using this
end ParameterDivisionGenerator
end PadicSections.G.LocalCurveModels
