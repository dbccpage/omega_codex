import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.FormalSolutions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
open Matrix PowerSeries

noncomputable section
attribute [-instance] PowerSeries.algebraPowerSeries MvPowerSeries.algebraMvPowerSeries

theorem formalSolutionCocycleTrivial_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : FormalSolutionCocycleTrivialModPowAtEveryPrime p := by
  intro h R D m e c he hli hS k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨⊤, 1, inferInstance, fun _ => rfl, ?_, fun _ _ _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), det_one]
    exact one_ne_zero
  obtain ⟨H, hH, hH1, N, v, w, hv1, hv2, hv3⟩ := D.jets k
  obtain ⟨C', hC⟩ := D.idem
  have hind := coeff_eq_zero_of_sum_mem_degreeVanishingSubmodule (k := k) D.T C' hC e he hli
  have hck : ∀ σ, D.ck σ ≠ 0 := fun σ => (((D.χ σ).isUnit.map (GaussFieldAbelConverse.zc p)).map D.io).ne_zero
  have hq : ∀ f : Fin m → D.K⟦X⟧, ∑ i, f i • (degreeVanishingSubmodule D.K k R).mkQ (e i) = 0 → ∑ i, f i • e i ∈ degreeVanishingSubmodule D.K k R := by
    intro f hf
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul] using hf
  obtain ⟨g, hg, hfix⟩ := exists_trivialising_matrix_of_eigenvector_span ((degreeVanishingSubmodule D.K k R).mapQ _ (thetaLinearMap D.T) (degreeVanishingSubmodule_le_comap_theta _)) (G := H)
    (fun σ => MulSemiringAction.toRingHom D.Γ D.K σ)
    (fun σ => (degreeVanishingSubmodule D.K k R).mapQ _ (twistedSemilinearMap _ (D.ck σ) (kC (D.ck σ)⁻¹) (D.U σ)) (degreeVanishingSubmodule_le_comap_twisted _ _ _ _))
    (fun i => (degreeVanishingSubmodule D.K k R).mkQ (e i)) (fun σ => c σ) (fun l => (degreeVanishingSubmodule D.K k R).mkQ (v l)) w
    (fun i => by
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply]
      exact congrArg _ (he i))
    (fun σ i => by
      simp only [← map_smul, ← map_sum]
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply]
      refine congrArg _ ((hS σ i).trans (Finset.sum_congr rfl fun l _ => ?_))
      funext r
      simp only [Pi.smul_apply, smul_eq_C_mul, smul_eq_mul])
    (fun σ l hl => by
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq]
      intro r
      have h1 := degreeVanishing_mul_left (kC (D.ck σ)⁻¹) (hv1 σ σ.2 l r)
      rw [hl, pow_one, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hck σ), map_one, one_mul] at h1
      exact h1)
    (fun l => by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      intro r
      have h1 := hv2 l r
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_C_mul, map_natCast]
      exact h1)
    (fun u => by
      obtain ⟨u, rfl⟩ := (degreeVanishingSubmodule D.K k R).mkQ_surjective u
      obtain ⟨x, hx⟩ := hv3 u
      refine ⟨x, ?_⟩
      simp only [← map_smul, ← map_sum]
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      intro r
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul]
      exact hx r)
    (fun f hf i => by rw [← coeff_zero_eq_constantCoeff_apply]; exact hind f (hq f hf) 0 hk i)
  exact ⟨H, g, hH, hH1, hg, fun σ hσ i l j hj => hind _ (hq _ (hfix ⟨σ, hσ⟩ l)) j hj i⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
