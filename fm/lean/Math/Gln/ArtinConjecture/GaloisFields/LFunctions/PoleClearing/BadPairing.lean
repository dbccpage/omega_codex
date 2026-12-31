import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.ContinuationHypothesis
import Gln.ArtinConjecture.GaloisFields.LFunctions.Continuation.Symmetries
set_option autoImplicit false
open Complex Filter Polynomial
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.BadPairingContinuation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.A6Symm

theorem analytic_conj {G : ℂ → ℂ} {a b : ℝ} (h : AnalyticOnNhd ℂ G {z | a ≤ z.re ∧ z.re ≤ b}) :
    AnalyticOnNhd ℂ (fun v => conj (G (conj v))) {z | a ≤ z.re ∧ z.re ≤ b} := by
  intro v hv
  have hv' : conj v ∈ {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := by simpa using hv
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have e := (Complex.analyticAt_iff_eventually_differentiableAt.1 (h _ hv'))
  filter_upwards [(Complex.continuous_conj.tendsto v).eventually e] with w hw
  simpa [Function.comp_def] using hw.conj_conj

theorem eval_map_conj (p : ℂ[X]) (v : ℂ) :
    (p.map (starRingEnd ℂ)).eval (exp v) = conj (p.eval (exp (conj v))) := by
  rw [eval_map, ← eval₂_at_apply, ← exp_conj, Complex.conj_conj]

end ArtinGaloisProofs.BadPairingContinuation

namespace ArtinGalois.BadPairingLineShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.A6Symm ArtinGaloisProofs.BadPairingContinuation

theorem badPair_holds : BadPair := by
  intro B c W Y p γ C hW hY hγ hcl
  obtain ⟨K, hK⟩ := hcl W.S
  refine ⟨K, fun ψ hψ π hπ => ?_⟩
  obtain ⟨-, hsr, hsc, hsd⟩ := hW.a4.star π
  obtain ⟨G, hGa, hGe, hGb⟩ := hK ψ hψ (some π) ⟨π, rfl, hπ⟩
  obtain ⟨H, hHa, hHe, hHb⟩ := hK ψ hψ (some (B.star π)) ⟨_, rfl, hsr.trans_le hπ⟩
  refine ⟨G, fun v => conj (H (conj v)), hGa, analytic_conj hHa,
    fun v h₁ h₂ => ⟨hGb v h₁ h₂, ?_⟩, fun v h₁ h₂ => ⟨?_, ?_⟩⟩
  · have h := hHb (conj v) (by simpa using h₁) (by simpa using h₂)
    simpa [cd, hsc] using h
  · rw [hGe v h₁ h₂, TowerWithFamilies.dat, hsd, off_st]
    rfl
  · show conj (H (conj v)) = _
    rw [hHe (conj v) (by simpa using h₁) (by simpa using h₂), map_mul, eval_map_conj]
    congr 1
    rw [← D_swap, ← D_star, st_st]
    rfl

end ArtinGalois.BadPairingLineShift
