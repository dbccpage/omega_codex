import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.ComponentKFinite
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.ConstantTerms
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

section ge
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem component_invariant_of_open_stabiliser {ι : Type} [Fintype ι] {E : Finset (places k).V} (hT : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (f ψ : ι → RamanujanSelberg.G k N → ℂ)
    (hfs : ∀ τ, ArtinGalois.Aut.Sph (f τ)) (hψ : ∀ τ, ψ τ ∈ ArtinGalois.Aut.SatakeSpan (f τ)) (hInd : IndepP fun τ => ArtinGalois.Aut.SatakeSpan (f τ))
    (θ : RamanujanSelberg.G k N → ℂ) (hsum : ∀ x, θ x = ∑ τ, ψ τ x) (hK : ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.IsArchimedeanKFinite θ)
    (hKO : ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E, w ≠ v.1 ∧ w ≠ conjOf v.1) → ∀ x ∈ RamanujanSelberg.KO w N, ∀ y, θ (y * RamanujanSelberg.finitePlaceEmbedding w x) = θ y)
    (hop : ∀ v ∈ E, ∀ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ∃ U : Subgroup (GL (Fin N) (w.adicCompletion k)),
      IsOpen (U : Set (GL (Fin N) (w.adicCompletion k))) ∧ ∀ x ∈ U, ∀ y, θ (y * RamanujanSelberg.finitePlaceEmbedding w x) = θ y) (τ : ι) :
    ArtinGalois.AutomorphicHeckeAnalysis.Mz.IsKFiniteUnramifiedOff E (ψ τ) := by
  refine ⟨kFinite_component_of_kFinite_sum hT f ψ hfs hψ hInd θ hsum hK τ, fun w hw x hx y =>
    inv_tr hT f ψ hfs hψ hInd θ hsum _ (hKO w hw x hx) τ y, fun v hv w hw => ?_⟩
  obtain ⟨U, hU, hUθ⟩ := hop v hv w hw
  exact ⟨U, hU, fun x hx y => inv_tr hT f ψ hfs hψ hInd θ hsum _ (hUθ x hx) τ y⟩

theorem open_in (θ : RamanujanSelberg.G k N → ℂ) (t : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k) (ht : ArtinGalois.AutomorphicAnalyticInputs.cpt w t = 1)
    (hop : IsOpen {x : GL (Fin N) (w.adicCompletion k) | ∀ y, θ (y * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) = θ (y * t⁻¹)}) :
    ∃ U : Subgroup (GL (Fin N) (w.adicCompletion k)),
      IsOpen (U : Set (GL (Fin N) (w.adicCompletion k))) ∧ ∀ x ∈ U, ∀ y, θ (y * RamanujanSelberg.finitePlaceEmbedding w x) = θ y := by
  let U : Subgroup (GL (Fin N) (w.adicCompletion k)) :=
    { carrier := {x | ∀ y, θ (y * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹) = θ (y * t⁻¹)}
      one_mem' := fun y => by rw [map_one, mul_one]
      mul_mem' := fun {x₁ x₂} h₁ h₂ y => by
        show θ (y * RamanujanSelberg.finitePlaceEmbedding w (x₁ * x₂) * t⁻¹) = _
        rw [map_mul, ← mul_assoc, h₂ (y * RamanujanSelberg.finitePlaceEmbedding w x₁), h₁ y]
      inv_mem' := fun {x₁} h₁ y => by
        show θ (y * RamanujanSelberg.finitePlaceEmbedding w x₁⁻¹ * t⁻¹) = _
        have := h₁ (y * RamanujanSelberg.finitePlaceEmbedding w x₁⁻¹)
        rw [mul_assoc y, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  refine ⟨U, hop, fun x hx y => ?_⟩
  have hc : RamanujanSelberg.finitePlaceEmbedding w x * t = t * RamanujanSelberg.finitePlaceEmbedding w x := by
    have h0 := ArtinGaloisProofs.ThetaSpectralExpansion.conj_jFin w x t
    rw [ht, inv_one, one_mul, mul_one] at h0
    calc RamanujanSelberg.finitePlaceEmbedding w x * t = t * (t⁻¹ * RamanujanSelberg.finitePlaceEmbedding w x * t) := by group
      _ = t * RamanujanSelberg.finitePlaceEmbedding w x := by rw [h0]
  have := hx (y * t)
  rw [mul_assoc y t, ← hc, ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_right] at this
  exact this

theorem open_out {J : ℕ} (θ : RamanujanSelberg.G k N → ℂ) (t : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k) (φ : Fin J → RamanujanSelberg.G k N → ℂ)
    (hKφ : ∀ j, ∀ x ∈ RamanujanSelberg.KO w N, ∀ y, φ j (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ j y) (hθ : ∀ y, θ y = ∑ j, φ j (y * t)) :
    ∃ U : Subgroup (GL (Fin N) (w.adicCompletion k)),
      IsOpen (U : Set (GL (Fin N) (w.adicCompletion k))) ∧ ∀ x ∈ U, ∀ y, θ (y * RamanujanSelberg.finitePlaceEmbedding w x) = θ y := by
  let tw := ArtinGalois.AutomorphicAnalyticInputs.cpt w t
  let U : Subgroup (GL (Fin N) (w.adicCompletion k)) :=
    Subgroup.comap (MulAut.conj tw⁻¹).toMonoidHom (RamanujanSelberg.KO w N)
  have hKO : IsOpen ((RamanujanSelberg.KO w N : Subgroup _) : Set (GL (Fin N) (w.adicCompletion k))) := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
  have hcont : Continuous fun x : GL (Fin N) (w.adicCompletion k) => tw⁻¹ * x * tw⁻¹⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨U, hKO.preimage hcont, fun x hx y => ?_⟩
  have hx' : tw⁻¹ * x * tw ∈ RamanujanSelberg.KO w N := by
    have : tw⁻¹ * x * tw⁻¹⁻¹ ∈ RamanujanSelberg.KO w N := hx
    rwa [inv_inv] at this
  have e : y * RamanujanSelberg.finitePlaceEmbedding w x * t = y * t * RamanujanSelberg.finitePlaceEmbedding w (tw⁻¹ * x * tw) := by
    rw [← ArtinGaloisProofs.ThetaSpectralExpansion.conj_jFin w x t]
    group
  rw [hθ, hθ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e]
  exact hKφ j _ hx' (y * t)
end ge

end ArtinGaloisProofs.HeckeSpectralProjection
