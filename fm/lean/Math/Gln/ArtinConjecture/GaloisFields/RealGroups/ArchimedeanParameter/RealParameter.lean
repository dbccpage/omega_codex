import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.ArchimedeanParameter
set_option autoImplicit false
open NumberField NumberField.InfinitePlace.Completion
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanParameterExistence
variable {n : ℕ}

theorem isLieCompactModuleMap_transport {H H' : Type} [Group H] [Group H'] (e : H ≃* H') {j : GL (Fin n) ℝ →* H}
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

theorem maps_of {H H' : Type} [Group H] [Group H'] (e : H ≃* H') {j : GL (Fin n) ℝ →* H}
    {j' : GL (Fin n) ℝ →* H'} (hj : ∀ h, e (j h) = j' h) {M : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)} {T : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] (H → ℂ)}
    (hT : AutomorphicRepresentationsGL.IsGKModuleMap j M V T) (hV : ∀ f ∈ M, (fun g => T f (e.symm g)) ∈ V') {f : GL (Fin n) ℝ → ℂ}
    (hf : f ∈ M) (h0 : T f ≠ 0) : AutomorphicRepresentationsGL.Maps j' M V' := by
  refine ⟨_, isLieCompactModuleMap_transport e hj hT hV, f, hf, fun h => h0 ?_⟩
  funext x
  have := congrFun h (e x)
  simpa only [LinearMap.comp_apply, LinearMap.funLeft_apply, MulEquiv.symm_apply_apply, Pi.zero_apply] using this

variable {k : Type} [Field k] [NumberField k]

theorem parR_from (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (hE : RamanujanSelberg.IsAdelicModelComparison e) {φ : RamanujanSelberg.G k n → ℂ} {π : AutomorphicRepresentationsGL.Cusp k (Fin n)}
    (h2 : ∀ ψ ∈ π.fin, (fun g => ψ (e g)) ∈ ArtinGalois.Aut.SatakeSpan φ) (w : InfinitePlace k) (hw : w.IsReal) :
    ArtinGalois.Aut.HasRealLocalParameter w hw φ (π.parR ⟨w, hw⟩) := by
  obtain ⟨β, a, ε, hc, ha, hPa, hm⟩ := (LocalHarmonicAnalysis.parR_iff π ⟨w, hw⟩ (π.parR ⟨w, hw⟩)).2 rfl
  obtain ⟨M0, -, i0, k0⟩ := LocalHarmonicAnalysis.Lr.exists_irrGK_maps_iff_real_place π ⟨w, hw⟩
  obtain ⟨M1, -, i1, s1⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flR π ⟨w, hw⟩
  obtain ⟨ψ, hψ, h0, -⟩ := RamanujanSelberg.upV k n π
  have hT : ∃ T, AutomorphicRepresentationsGL.IsGKModuleMap (AutomorphicRepresentationsGL.jR ⟨w, hw⟩) M1 π.1 T ∧ (∀ f ∈ M1, T f ∈ π.fin) ∧ ∃ f ∈ M1, T f ≠ 0 := by
    by_contra hc'
    push Not at hc'
    refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ (s1 hψ)))
    rintro _ ⟨T, t1, t2, y, hy, rfl⟩
    exact hc' T t1 t2 y hy
  obtain ⟨T, t1, t2, f1, hf1, hT0⟩ := hT
  have e10 : AutomorphicRepresentationsGL.Maps (MonoidHom.id _) M1 M0 := (k0 M1 i1.1).1 ⟨T, t1, f1, hf1, hT0⟩
  have gk : AutomorphicRepresentationsGL.IsGK (AutomorphicRepresentationsGL.realStandardModule β a ε) := AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span β a ε ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard
  have eP0 : AutomorphicRepresentationsGL.Maps (MonoidHom.id _) (AutomorphicRepresentationsGL.realStandardModule β a ε) M0 := (k0 _ gk).1 hm
  have eP1 := AutomorphicRepresentationsGL.Loc.maps_comp i0 eP0 (AutomorphicRepresentationsGL.BadulescuRenardClassification.maps_symm i1 i0 e10)
  have hB := (RamanujanSelberg.isoB k n e hE).2.2.1 ⟨w, hw⟩
  have hj : ∀ h, e.symm.toMulEquiv (AutomorphicRepresentationsGL.jR ⟨w, hw⟩ h) = RamanujanSelberg.infinitePlaceEmbedding w (ringEquivRealOfIsReal hw) h :=
    fun h => by
      rw [← hB h]
      exact e.symm_apply_apply _
  have mφ : AutomorphicRepresentationsGL.Maps (RamanujanSelberg.infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) M1 (ArtinGalois.Aut.SatakeSpan φ) :=
    maps_of e.symm.toMulEquiv hj t1 (fun f hf => h2 _ (t2 f hf)) hf1 hT0
  exact ⟨β, a, ε, hc, ha, hPa, AutomorphicRepresentationsGL.Loc.maps_comp i1 eP1 mφ⟩

end ArtinGaloisProofs.ArchimedeanParameterExistence
