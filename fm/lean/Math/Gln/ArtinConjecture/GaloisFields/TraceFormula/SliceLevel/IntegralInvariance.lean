import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.TestFunctionInvariance
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N r : ℕ}

theorem H_inv (hr : 2 * r ≤ N) (h1 : 1 ≤ r) (Φ : RamanujanSelberg.G k N → ℂ) (f : RamanujanSelberg.G k r → ℝ) (x p : RamanujanSelberg.G k r)
    (hf : f (x * p) = f x)
    (hHaar : ∀ F : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) → ℂ,
      ∫ b, F (sig g N r hr p⁻¹ b) ∂(muH g N r) = ∫ b, F b ∂(muH g N r))
    (hΦ : ∀ b, Φ (g.act (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k _))) (emb N r x * uB g N r b)) (emb N r p)) =
      Φ (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k _))) (emb N r x * uB g N r b)))
    (hψ : ∀ b, Φ (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k _))) (emb N r x * uB g N r b)) ≠ 0 →
      (g.Z N).ψ (yv hr h1 p⁻¹ b) = 1) :
    g.H N r Φ f (x * p) = g.H N r Φ f x := by
  rw [H_eq, H_eq, hf]
  congr 1
  set s0 := GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k))) with hs0
  set G : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) → ℂ := fun b => Φ (g.act s0 (emb N r x * uB g N r b)) with hG
  have e1 : ∀ b, Φ (g.act s0 (emb N r (x * p) * uB g N r b)) = G (sig g N r hr p b) := by
    intro b
    rw [emb_mul (by omega), mul_assoc, emb_conj hr, ← mul_assoc, act_mul, hΦ]
  simp_rw [e1]
  rw [← hHaar]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp only
  have e2 : sig g N r hr p (sig g N r hr p⁻¹ b) = b := by
    have := sig_inv (g := g) hr p⁻¹ b
    rwa [inv_inv] at this
  rw [e2, chi_sig hr h1 p⁻¹ b, show Φ (g.act s0 (emb N r x * uB g N r b)) = G b from rfl]
  by_cases h0 : G b = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [hψ b h0]
    simp

end ArtinGaloisProofs.SliceLevelBound
