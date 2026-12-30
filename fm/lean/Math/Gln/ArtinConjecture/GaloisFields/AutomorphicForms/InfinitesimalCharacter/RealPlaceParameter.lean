import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.ArchimedeanParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
set_option autoImplicit false
open NumberField NumberField.InfinitePlace.Completion
noncomputable section
namespace ArtinGaloisProofs.InfinitesimalCharacterParameters
variable {n : ℕ}

theorem isLieCompactModuleMap_transport_real {H H' : Type} [Group H] [Group H'] (e : H ≃* H') {j : GL (Fin n) ℝ →* H}
    {j' : GL (Fin n) ℝ →* H'} (hj : ∀ h, e (j h) = j' h) {M : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)} {T : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] (H → ℂ)}
    (hT : AutomorphicRepresentationsGL.IsGKModuleMap j M V T) (hV : ∀ f ∈ M, (fun g => T f (e.symm g)) ∈ V') :
    AutomorphicRepresentationsGL.IsGKModuleMap j' M V' (LinearMap.funLeft ℂ ℂ e.symm ∘ₗ T) := by
  have hj' : ∀ h, e.symm (j' h) = j h := fun h => by rw [← hj h, MulEquiv.symm_apply_apply]
  intro f hf
  refine ⟨hV f hf, fun k hk => ?_, fun X g => ?_⟩
  · funext g
    have := congrFun ((hT f hf).2.1 k hk) (e.symm g)
    simp only [SymplecticTransfer.rt] at this
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, SymplecticTransfer.rt, map_mul, hj', this]
  · have h1 := (hT f hf).2.2 X (e.symm g)
    have e1 : (fun t : ℝ => (LinearMap.funLeft ℂ ℂ e.symm ∘ₗ T) f (g * j' (AutomorphicRepresentationsGL.matrixExpGL X t))) =
        fun t => T f (e.symm g * j (AutomorphicRepresentationsGL.matrixExpGL X t)) := funext fun t => by
      simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, map_mul, hj']
    rw [e1]
    exact h1

theorem maps_of_isLieCompactModuleMap_real {H H' : Type} [Group H] [Group H'] (e : H ≃* H') {j : GL (Fin n) ℝ →* H}
    {j' : GL (Fin n) ℝ →* H'} (hj : ∀ h, e (j h) = j' h) {M : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)} {T : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] (H → ℂ)}
    (hT : AutomorphicRepresentationsGL.IsGKModuleMap j M V T) (hV : ∀ f ∈ M, (fun g => T f (e.symm g)) ∈ V') {f : GL (Fin n) ℝ → ℂ}
    (hf : f ∈ M) (h0 : T f ≠ 0) : AutomorphicRepresentationsGL.Maps j' M V' := by
  refine ⟨_, isLieCompactModuleMap_transport_real e hj hT hV, f, hf, fun h => h0 ?_⟩
  funext x
  have := congrFun h (e x)
  simpa only [LinearMap.comp_apply, LinearMap.funLeft_apply, MulEquiv.symm_apply_apply, Pi.zero_apply] using this

variable {k : Type} [Field k] [NumberField k]

theorem parR_to (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (hE : RamanujanSelberg.IsAdelicModelComparison e) {φ : RamanujanSelberg.G k n → ℂ} {π : AutomorphicRepresentationsGL.Cusp k (Fin n)}
    (h1 : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, (fun g => ψ (e.symm g)) ∈ π.1) (w : InfinitePlace k) (hw : w.IsReal)
    (P : Multiset (SymmetricPowerDeduction.RI × ℝ)) (hP : ArtinGalois.Aut.HasRealLocalParameter w hw φ P) : P = π.parR ⟨w, hw⟩ := by
  rw [← LocalHarmonicAnalysis.parR_iff]
  unfold ArtinGalois.Aut.HasRealLocalParameter AutomorphicRepresentationsGL.HasRealParameter at hP
  obtain ⟨β, a, ε, hd, ha, hPa, T, hT, f, hf, h0⟩ := hP
  have hB := (RamanujanSelberg.isoB k n e hE).2.2.1 ⟨w, hw⟩
  exact ⟨β, a, ε, hd, ha, hPa, maps_of_isLieCompactModuleMap_real e.toMulEquiv (fun h => hB h) hT (fun f hf => h1 _ (hT f hf).1) hf h0⟩

end ArtinGaloisProofs.InfinitesimalCharacterParameters
