import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.FrobeniusRoots
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)
open Matrix

section
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem fam_ex (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) : ∃ φ, ArtinGalois.Par.OfForm r f φ := by
  obtain ⟨φ0, θ, hθ, -⟩ := (hT.comp a ε r hr k (ArtinGalois.Par.single f) fun _ => hf).1
  exact ⟨_, hθ ⟨0, Nat.one_pos⟩⟩

theorem roots_fam (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) (h : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph h.φ)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ : ArtinGalois.Par.Fam k} (hφ : ArtinGalois.Par.OfForm r h φ)
    (w : RamanujanSelberg.Pl k) {Φ : (lf w).W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) : ArtinGalois.PW.roots h w = InertiaInvariantFrobeniusRoots (φ.fin w) Φ := by
  unfold ArtinGalois.PW.roots
  split_ifs with h1 h2
  · obtain ⟨hU, hroots⟩ := (hnp a ε r hr k h φ hφ).2.1 w _ h1.choose_spec
    rw [RF_eq_charpoly_roots_of_unramified hU, hroots Φ hΦ]
  · obtain ⟨hΦ', ⟨a', ε', r', hr', σ, hLoc, hIso'⟩, -⟩ := h2.choose_spec.choose_spec
    show InertiaInvariantFrobeniusRoots h2.choose h2.choose_spec.choose = _
    rw [← RF_eq_of_iso hIso', ← RF_eq_of_iso (hT.llc.2.2.2.2.2.1 a ε r a' ε' r' hr hr' _ _ σ), frobenius_RF_eq_of_deg_eq_neg_one _ hΦ' hΦ]
    obtain ⟨hn, hiff⟩ := (hT.compF a ε r hr k h hs).2.2 φ hφ
    have hI := (hiff w (r _ _ σ)).1 ⟨σ, hLoc, iso_refl _⟩
    obtain ⟨n', fin', re', co', dR, dC, unr⟩ := φ
    dsimp only at hn hI ⊢
    subst hn
    exact RF_eq_of_iso hI Φ
  · exfalso
    obtain ⟨σ, hLoc, -⟩ := ((hT.compF a ε r hr k h hs).1 w).1
    exact h2 ⟨r _ _ σ, Φ, hΦ, ⟨a, ε, r, hr, σ, hLoc, iso_refl _⟩, ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN _ Φ⟩

theorem datF_eq_of_near (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) (f g : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ)
    (hg : ArtinGalois.Aut.Sph g.φ) (hfg : ArtinGalois.Pair.Near f g) : f.n = g.n ∧ ArtinGalois.PW.normalizedPowerSumDatum f = ArtinGalois.PW.normalizedPowerSumDatum g := by
  obtain ⟨a, ε, r, hr⟩ := hT.llc.2.2.1
  obtain ⟨φ, hφ⟩ := fam_ex hT hr f hf
  have hφg := (hnp a ε r hr k f φ hφ).1 g hg hfg
  obtain ⟨Φs, hΦs⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := k) hT
  refine ⟨hφ.1.trans hφg.1.symm, ?_⟩
  funext p
  unfold ArtinGalois.PW.normalizedPowerSumDatum
  rw [roots_fam hT hnp f hf hr hφ _ (hΦs _), roots_fam hT hnp g hg hr hφg _ (hΦs _)]

end
end ArtinGaloisProofs.a12_b41
