import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.StepFromParameters
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.StepInfinitesimalCharacter

theorem par_of_inf {k : Type} [Field k] [NumberField k] {n : ℕ} (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp k (Fin n))
    (hu : π.Unitary) (b κ : ℕ)
    (h : ∀ τ, π.inf τ = (ArtinGalois.Data.stepWeights b κ).map fun a : ℤ => (a : ℂ)) (w : InfinitePlace k)
    (hw : w.IsComplex) : π.parC ⟨w, hw⟩ = ArtinGalois.Aut.stepPar b (κ : ℤ) := by
  have hne : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := fun he =>
    InfinitePlace.not_isReal_iff_isComplex.2 hw (InfinitePlace.isReal_iff.2 he)
  have hmk : InfinitePlace.mk (ComplexEmbedding.conjugate w.embedding) = w := by
    rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
  have h1 := h w.embedding
  rw [inf_emb π w hw _ (InfinitePlace.mk_embedding w) rfl, ← pz_stepPar_eq_map_stepW] at h1
  have h2 := h (ComplexEmbedding.conjugate w.embedding)
  rw [inf_conj π w hw _ hmk hne, ← qz_stepPar_eq_map_stepW] at h2
  refine CyclicBaseChange.C.pQ.1 _ _ (fun x hx => ?_) h1 h2
  rcases Multiset.mem_add.1 hx with hx | hx
  · exact (RankinSelbergTheory.Main.ms k n π hn hu).2 ⟨w, hw⟩ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq _ _ _).2 rfl) x hx
  · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    norm_num

theorem main (hTC : ArtinGalois.AutomorphyLiftingGlobalData.ToCusp) (k : Type) [Field k] [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k)
    (b κ : ℕ) (hn : f.n = 2 * b + 1) (hsph : ArtinGalois.Aut.Sph f.φ) :
    ((∀ τ : k →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ ((ArtinGalois.Data.stepWeights b κ).map fun a : ℤ => (a : ℂ))) → ArtinGalois.Aut.Step (κ : ℤ) f) ∧
    (ArtinGalois.Aut.Step (κ : ℤ) f → ∀ (τ : k →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l →
      l = (ArtinGalois.Data.stepWeights b κ).map fun a : ℤ => (a : ℂ)) := by
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison k f.n
  obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down k f
  obtain ⟨ψ, hψ, h0, -⟩ := RamanujanSelberg.upV k f.n π
  obtain ⟨-, hs, hr⟩ := (hTC k f.n e f.pos hE).2 π hu ψ hψ h0
  have hev : ∀ᶠ v in Filter.cofinite, ∀ c, RamanujanSelberg.Sat v f.φ c ↔ RamanujanSelberg.Sat v (fun g => ψ (e g)) c :=
    (hsph.and hs).mono fun v ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ => sat_iff e hE hl hψ h0 v ha ha'
  have hsp : ArtinGalois.Aut.SatakeSpan (fun g => ψ (e g)) = ArtinGalois.Aut.SatakeSpan f.φ := (sp_eq hsph hs hev).symm
  have hR : ArtinGalois.AutomorphyLiftingGlobalData.Rel e f.φ π := by
    unfold ArtinGalois.AutomorphyLiftingGlobalData.Rel at hr ⊢
    rw [hsp] at hr
    exact hr
  constructor
  · intro hI
    refine ⟨b, hn, fun w => ⟨IsTotallyComplex.isComplex w, ?_⟩⟩
    rw [← par_of_inf f.pos π hu b κ (fun τ => hl.2 τ _ (hI τ)) w (IsTotallyComplex.isComplex w)]
    exact parC_form_of_representation e hE hR.2 w _
  · rintro ⟨b', hb', hP⟩ τ l hl'
    obtain rfl : b' = b := by omega
    obtain ⟨hw, hPw⟩ := hP (InfinitePlace.mk τ)
    have h1 := eq_parC_of_parC e hE hR.1 _ hw _ hPw
    rw [← hl.2 τ l hl']
    by_cases ht : τ = (InfinitePlace.mk τ).embedding
    · rw [inf_emb π _ hw τ rfl ht, ← h1, pz_stepPar_eq_map_stepW]
    · rw [inf_conj π _ hw τ rfl ht, ← h1, qz_stepPar_eq_map_stepW]

end ArtinGaloisProofs.StepInfinitesimalCharacter

theorem ArtinGalois.AutomorphyLiftingGlobalData.stepInfinitesimalOfCuspidal_holds : ArtinGalois.AutomorphyLiftingGlobalData.StepInfinitesimalOfCuspidal := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.StepInfinitesimalOfCuspidal ArtinGalois.AutomorphyLiftingGlobalData.StepInf
  intro hTC k _ _ _ f b κ hn hsph
  exact ArtinGaloisProofs.StepInfinitesimalCharacter.main hTC k f b κ hn hsph
