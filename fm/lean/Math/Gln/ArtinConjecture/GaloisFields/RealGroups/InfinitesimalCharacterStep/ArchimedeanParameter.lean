import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
set_option autoImplicit false
open NumberField NumberField.InfinitePlace.Completion
noncomputable section
namespace ArtinGaloisProofs.StepInfinitesimalCharacter
variable {n : ℕ}

theorem isLieCompactModuleMap_transport₂ {H H' : Type} [Group H] [Group H'] (e : H ≃* H') {j : GL (Fin n) ℂ →* H}
    {j' : GL (Fin n) ℂ →* H'} (hj : ∀ h, e (j h) = j' h) {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)}
    {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)} {T : (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] (H → ℂ)}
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

theorem maps_of {H H' : Type} [Group H] [Group H'] (e : H ≃* H') {j : GL (Fin n) ℂ →* H}
    {j' : GL (Fin n) ℂ →* H'} (hj : ∀ h, e (j h) = j' h) {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)}
    {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)} {T : (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] (H → ℂ)}
    (hT : AutomorphicRepresentationsGL.IsGKModuleMap j M V T) (hV : ∀ f ∈ M, (fun g => T f (e.symm g)) ∈ V') {f : GL (Fin n) ℂ → ℂ}
    (hf : f ∈ M) (h0 : T f ≠ 0) : AutomorphicRepresentationsGL.Maps j' M V' := by
  refine ⟨_, isLieCompactModuleMap_transport₂ e hj hT hV, f, hf, fun h => h0 ?_⟩
  funext x
  have := congrFun h (e x)
  simpa only [LinearMap.comp_apply, LinearMap.funLeft_apply, MulEquiv.symm_apply_apply, Pi.zero_apply] using this

variable {k : Type} [Field k] [NumberField k]

theorem eq_parC_of_parC (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (hE : RamanujanSelberg.IsAdelicModelComparison e) {φ : RamanujanSelberg.G k n → ℂ} {π : AutomorphicRepresentationsGL.Cusp k (Fin n)}
    (h1 : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, (fun g => ψ (e.symm g)) ∈ π.1) (w : InfinitePlace k) (hw : w.IsComplex)
    (P : Multiset (ℤ × ℂ)) (hP : ArtinGalois.Aut.HasComplexLocalParameter w hw φ P) : P = π.parC ⟨w, hw⟩ := by
  rw [← LocalHarmonicAnalysis.parC_jC_iff_eq]
  unfold ArtinGalois.Aut.HasComplexLocalParameter AutomorphicRepresentationsGL.HasComplexParameter at hP
  obtain ⟨a, ha, hPa, T, hT, f, hf, h0⟩ := hP
  have hB := (RamanujanSelberg.isoB k n e hE).2.2.2.1 ⟨w, hw⟩
  exact ⟨a, ha, hPa, maps_of e.toMulEquiv (fun h => hB h) hT (fun f hf => h1 _ (hT f hf).1) hf h0⟩

theorem parC_form_of_representation (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (hE : RamanujanSelberg.IsAdelicModelComparison e) {φ : RamanujanSelberg.G k n → ℂ} {π : AutomorphicRepresentationsGL.Cusp k (Fin n)}
    (h2 : ∀ ψ ∈ π.fin, (fun g => ψ (e g)) ∈ ArtinGalois.Aut.SatakeSpan φ) (w : InfinitePlace k) (hw : w.IsComplex) :
    ArtinGalois.Aut.HasComplexLocalParameter w hw φ (π.parC ⟨w, hw⟩) := by
  obtain ⟨a, ha, hPa, hm⟩ := (LocalHarmonicAnalysis.parC_jC_iff_eq π ⟨w, hw⟩ (π.parC ⟨w, hw⟩)).2 rfl
  obtain ⟨M0, -, i0, k0⟩ := LocalHarmonicAnalysis.Lr.coreC π ⟨w, hw⟩
  obtain ⟨M1, -, i1, s1⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flC π ⟨w, hw⟩
  obtain ⟨ψ, hψ, h0, -⟩ := RamanujanSelberg.upV k n π
  have hT : ∃ T, AutomorphicRepresentationsGL.IsGKModuleMap (AutomorphicRepresentationsGL.jC ⟨w, hw⟩) M1 π.1 T ∧ (∀ f ∈ M1, T f ∈ π.fin) ∧ ∃ f ∈ M1, T f ≠ 0 := by
    by_contra hc
    push Not at hc
    refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ (s1 hψ)))
    rintro _ ⟨T, t1, t2, y, hy, rfl⟩
    exact hc T t1 t2 y hy
  obtain ⟨T, t1, t2, f1, hf1, hT0⟩ := hT
  have e10 : AutomorphicRepresentationsGL.Maps (MonoidHom.id _) M1 M0 := (k0 M1 i1.1).1 ⟨T, t1, f1, hf1, hT0⟩
  have eP0 : AutomorphicRepresentationsGL.Maps (MonoidHom.id _) (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)) M0 :=
    (k0 _ AutomorphicRepresentationsGL.Loc.isGK_span_prin).1 hm
  have eP1 := AutomorphicRepresentationsGL.Loc.maps_comp i0 eP0 (AutomorphicRepresentationsGL.BadulescuRenardClassification.maps_symm i1 i0 e10)
  have hB := (RamanujanSelberg.isoB k n e hE).2.2.2.1 ⟨w, hw⟩
  have hj : ∀ h, e.symm.toMulEquiv (AutomorphicRepresentationsGL.jC ⟨w, hw⟩ h) = RamanujanSelberg.infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw) h :=
    fun h => by
      rw [← hB h]
      exact e.symm_apply_apply _
  have mφ : AutomorphicRepresentationsGL.Maps (RamanujanSelberg.infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) M1 (ArtinGalois.Aut.SatakeSpan φ) :=
    maps_of e.symm.toMulEquiv hj t1 (fun f hf => h2 _ (t2 f hf)) hf1 hT0
  exact ⟨a, ha, hPa, AutomorphicRepresentationsGL.Loc.maps_comp i1 eP1 mφ⟩

end ArtinGaloisProofs.StepInfinitesimalCharacter
