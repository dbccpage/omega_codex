import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusEigenvalueBound.Eigenvectors
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.msd
open LocalCorrespondence LocalCorrespondence.LF

theorem fam (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F : Type} [Field F]
    [NumberField F] (f : RamanujanSelberg.Form F) (hf : ArtinGalois.Aut.Sph f.φ) : ∃ φ, ArtinGalois.Par.OfForm r f φ := by
  obtain ⟨φ, θ, hθ, -⟩ := (hT.comp a ε r hL F (ArtinGalois.Par.single f) (fun _ => hf)).1
  exact ⟨θ ⟨0, Nat.one_pos⟩, hθ ⟨0, Nat.one_pos⟩⟩

theorem frob (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (y : LocalCorrespondence.LF) : ∃ Φ : y.W, deg Φ = -1 := (hT.llc.2.1.1 y).2.2

theorem frobeniusEigenvalueFamilies_of_inputs (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hMS : ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) : ArtinGalois.PW.MSd := by
  intro k _ _ f hN w z hz
  have hsph : ArtinGalois.Aut.Sph f.φ := hN.1
  unfold ArtinGalois.PW.roots at hz
  split_ifs at hz with h1 h2
  · obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
    obtain ⟨φ, hφ⟩ := fam hT hL f hsph
    obtain ⟨Φ, hΦ⟩ := frob hT (LocalCorrespondence.lf w)
    obtain ⟨hu, hr⟩ := (hNP a ε r hL k f φ hφ).2.1 w _ h1.choose_spec
    rw [← hr Φ hΦ] at hz
    obtain ⟨v, hv0, hv⟩ := mat_eig hz
    exact core _ _ ((hMS a ε r hL k f φ hsph hφ).1 w) Φ hΦ z v hv0 (by rw [hu.1]; exact Matrix.zero_mulVec v) hv
  · obtain ⟨hΦ, ⟨a, ε, r, hL, hP⟩, -⟩ := h2.choose_spec.choose_spec
    obtain ⟨φ, hφ⟩ := fam hT hL f hsph
    obtain ⟨h, hI⟩ := (hT.compF a ε r hL k f hsph).2.2 φ hφ
    exact root_bound h _ (φ.fin w) ((hI w _).1 hP) _ ((hMS a ε r hL k f φ hsph hφ).1 w) _ hΦ _ z hz
  · simp at hz

theorem satakeExponentBelowHalf_of_muellerSpeh (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hfix : ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) : ArtinGalois.PW.SatakeExponentBelowHalf := by
  intro K _ f hsph
  obtain ⟨a, ε, r, hL⟩ := hT.llc.2.2.1
  obtain ⟨φ, hφ⟩ := fam hT hL f hsph
  obtain ⟨θ, hθ, hE⟩ := hfix a ε r hL K f φ hsph hφ
  refine ⟨θ, hθ, fun w b hb z hz => ?_⟩
  obtain ⟨hu, hr⟩ := (hNP a ε r hL K f φ hφ).2.1 w b hb
  obtain ⟨Φ, hΦ⟩ := frob hT (LocalCorrespondence.lf w)
  rw [← hr Φ hΦ] at hz
  obtain ⟨v, hv0, hv⟩ := mat_eig hz
  exact core _ θ (hE.1 w) Φ hΦ z v hv0 (by rw [hu.1]; exact Matrix.zero_mulVec v) hv

end ArtinGaloisProofs.msd
