import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomialMean.EpsilonFactor
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestStrip
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem IsSeparatelyHolomorphicOnStrip.congr' {m : ℕ} {a b : ℝ} {Ψ Φ : (Fin m → ℂ) → ℂ} (h : IsSeparatelyHolomorphicOnStrip a b Ψ) (e : ∀ u ∈ strip m a b, Ψ u = Φ u) :
    IsSeparatelyHolomorphicOnStrip a b Φ :=
  ⟨h.1.congr fun u hu => (e u hu).symm, fun u hu j => (h.2 u hu j).congr fun w hw => (e _ (update_mem_strip hu j hw)).symm⟩

theorem mle {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ a * b := by
  rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem app_diff {m m' : ℕ} (s : Fin m' → ℂ) :
    Differentiable ℂ (fun u : Fin m → ℂ => (s, (Fin.append (-s) u : Fin (m' + m) → ℂ))) := by
  refine (differentiable_const _).prodMk ?_
  rw [differentiable_pi]
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; exact differentiable_apply j

end ArtinGaloisProofs.MeanTestStrip
