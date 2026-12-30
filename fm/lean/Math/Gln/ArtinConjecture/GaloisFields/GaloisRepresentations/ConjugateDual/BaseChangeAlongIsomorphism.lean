import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.DegreeOneRoots
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonSize
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

theorem RF_cast_eq {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) (Φ : x.W) : InertiaInvariantFrobeniusRoots (h ▸ V : WD x m) Φ = InertiaInvariantFrobeniusRoots V Φ := by
  subst h; rfl

theorem nrm_zero' {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm (0 : ℂ) w = 1 := by unfold LocalCorrespondence.LF.nrm; simp

section
variable {F K : DworkFamily.St.Fld} [NumberField F] [IsCMField F] [NumberField K] [IsCMField K] [Algebra F K]

theorem exists_exactBaseChange_along_iso (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hone : ArtinGalois.LocalGlobalCompatibilityInputs.One) (hnp : ArtinGalois.BaseChangeIntermediate.NearPar) (haw : ArtinGalois.BaseChangeLemmaOfInputs.ConductorRestrictionDegreeOne)
    (hs : Function.Surjective (algebraMap F K)) (u : RamanujanSelberg.Pl K → RamanujanSelberg.Pl F)
    (hu0 : ∀ w (a : 𝓞 F) (b : 𝓞 K), (b : K) = algebraMap F K a → (a ∈ (u w).asIdeal ↔ b ∈ w.asIdeal))
    (hub : Function.Bijective u) (f : ArtinGalois.PW.NormalizedSphericalForm F) :
    ∃ h : ArtinGalois.PW.NormalizedSphericalForm K, h.1.n = f.1.n ∧ ArtinGalois.AutomorphicAnalyticInputs.cond h.1 = ArtinGalois.AutomorphicAnalyticInputs.cond f.1 ∧
      (∀ w, ArtinGalois.PW.roots h.1 w = ArtinGalois.PW.roots f.1 (u w)) ∧
      ∀ᶠ w in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum h.1 w m = ArtinGalois.Pair.cuspFormDatum f.1 (u w) m := by
  have hu : ∀ w, w.under (𝓞 F) = u w := fun w =>
    HeightOneSpectrum.ext (Ideal.ext fun a => (hu0 w a (algebraMap (𝓞 F) (𝓞 K) a) rfl).symm)
  obtain ⟨a, ε, r, hr⟩ := hT.llc.2.2.1
  obtain ⟨g, hbc, hex⟩ := hone F K (fin_one hs) f.1 f.2.1
  obtain ⟨gs, gae⟩ := spherical_and_datF_ae_eq_of_exactBaseChange hs f.2.1 ⟨hbc, hex⟩
  obtain ⟨φ, θ, hφ, hres, hsum⟩ := hex a ε r hr
  obtain ⟨θ', hθ', hsumv, -, hco⟩ := hsum
  have hg : ArtinGalois.Par.OfForm r g (θ' ⟨0, Nat.one_pos⟩) := hθ' ⟨0, Nat.one_pos⟩
  obtain ⟨hn, hR, -, -, hRco⟩ := hres
  obtain ⟨Φs, hΦs⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := K) hT
  obtain ⟨Ψs, hΨs⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := F) hT
  have key : ∀ w, ArtinGalois.PW.roots g w = ArtinGalois.PW.roots f.1 (u w) ∧ ArtinGalois.AutomorphicAnalyticInputs.aExp g w = ArtinGalois.AutomorphicAnalyticInputs.aExp f.1 (u w) := by
    intro w
    rw [← hu w]
    obtain ⟨e, he, hd, hq⟩ := loc_ext hs hT.llc w
    have hI := hR w e he
    have hsw := hsumv w
    refine ⟨?_, ?_⟩
    · rw [roots_fam hT hnp g gs hr hg w (hΦs w), roots_fam hT hnp f.1 f.2.1 hr hφ _ (hΨs _)]
      have e1 : InertiaInvariantFrobeniusRoots (θ.fin w) (Φs w) = InertiaInvariantFrobeniusRoots ((θ' ⟨0, Nat.one_pos⟩).fin w) (Φs w) := by
        rw [RF_eq_sum_of_isSum hsw]
        show ∑ i : Fin 1, ((InertiaInvariantFrobeniusRoots ((θ' i).fin w) (Φs w)).map (LocalCorrespondence.LF.nrm ((0 : ℝ) : ℂ) (Φs w) * ·)) = _
        simp [nrm_zero']
        rfl
      rw [← e1, RF_eq_of_isRes hT.llc e hd hq hI (hΨs _) (hΦs w), RF_cast_eq]
    · rw [ArtinGaloisProofs.EpsilonGammaBounds.aExp_eq hT hr gs hg w, ArtinGaloisProofs.EpsilonGammaBounds.aExp_eq hT hr f.2.1 hφ _]
      obtain ⟨hm, hiso⟩ := single_iso (A := fun i => (θ' i).fin w) (B := θ.fin w) hsw
      show ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((θ' (0 : Fin 1)).fin w) = _
      rw [← ArtinGaloisProofs.EpsilonGammaBounds.aW_cast_eq hm, ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_iso hiso, haw a ε r hr _ _ e hd _ _ _ hI, ArtinGaloisProofs.EpsilonGammaBounds.aW_cast_eq]
  have hθco : ∀ w hw, (θ' ⟨0, Nat.one_pos⟩).co w hw = θ.co w hw := fun w hw => by
    rw [hco]
    show _ = ∑ i : Fin 1, Multiset.map (fun c => (c.1, c.2 + ((0 : ℝ) : ℂ))) ((θ' i).co w hw)
    simp
    rfl
  have hconj : ∀ ρ : K →+* ℂ, ComplexEmbedding.conjugate (ρ.comp (algebraMap F K)) =
      (ComplexEmbedding.conjugate ρ).comp (algebraMap F K) := fun ρ => RingHom.ext fun _ => rfl
  have ginf : ∀ τ : K →+* ℂ, ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter g τ = ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f.1 (τ.comp (algebraMap F K)) := by
    intro τ
    set w := InfinitePlace.mk τ with hwdef
    have hw : w.IsComplex := IsTotallyComplex.isComplex _
    set ρ := w.embedding with hρ
    have hwρ : w = InfinitePlace.mk ρ := (InfinitePlace.mk_embedding w).symm
    have hv : (w.comap (algebraMap F K)).IsComplex := IsTotallyComplex.isComplex _
    have hvm : w.comap (algebraMap F K) = InfinitePlace.mk (ρ.comp (algebraMap F K)) := by
      rw [hwρ, InfinitePlace.comap_mk]
    have e1 := (hT.conductorInfCharCompat₂ K g gs).2.2 a ε r hr _ hg w hw
    have e2 := (hT.conductorInfCharCompat₂ F f.1 f.2.1).2.2 a ε r hr φ hφ _ hv
    rw [hθco, hRco w hw hv] at e1
    have main : ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter g ρ = ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f.1 (ρ.comp (algebraMap F K)) ∧
        ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter g (ComplexEmbedding.conjugate ρ) =
          ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f.1 ((ComplexEmbedding.conjugate ρ).comp (algebraMap F K)) := by
      rw [← hconj]
      unfold ArtinGalois.Aut.orient at e1
      by_cases hc : ρ.comp (algebraMap F K) = (w.comap (algebraMap F K)).embedding
      · rw [if_pos hc] at e1
        rw [e1.1, e1.2, hc, e2.1, e2.2]
        exact ⟨rfl, rfl⟩
      · rw [if_neg hc] at e1
        have hc' : (w.comap (algebraMap F K)).embedding = ComplexEmbedding.conjugate (ρ.comp (algebraMap F K)) := by
          rcases InfinitePlace.embedding_mk_eq (ρ.comp (algebraMap F K)) with h | h
          · rw [← hvm] at h; exact absurd h.symm hc
          · rw [← hvm] at h; exact h
        have hcc : ρ.comp (algebraMap F K) = ComplexEmbedding.conjugate (w.comap (algebraMap F K)).embedding := by
          rw [hc']; exact RingHom.ext fun _ => by simp [ComplexEmbedding.conjugate]
        rw [e1.1, e1.2, Multiset.map_map, Multiset.map_map]
        constructor
        · rw [hcc, e2.2]
          exact Multiset.map_congr rfl fun c _ => by simp; ring
        · rw [← hc', e2.1]
          exact Multiset.map_congr rfl fun c _ => by simp; ring
    rcases InfinitePlace.embedding_mk_eq τ with h | h
    · have : ρ = τ := h
      rw [← this]; exact main.1
    · have : τ = ComplexEmbedding.conjugate ρ := by
        rw [hρ, h]; exact RingHom.ext fun _ => by simp [ComplexEmbedding.conjugate]
      rw [this]; exact main.2
  let σe : K ≃+* F := (RingEquiv.ofBijective (algebraMap F K) ⟨(algebraMap F K).injective, hs⟩).symm
  let eτ : (K →+* ℂ) ≃ (F →+* ℂ) :=
    { toFun := fun τ => τ.comp (algebraMap F K)
      invFun := fun τ' => τ'.comp σe.toRingHom
      left_inv := fun τ => RingHom.ext fun z => by
        show τ (algebraMap F K (σe z)) = τ z
        rw [show algebraMap F K (σe z) = z from (RingEquiv.ofBijective (algebraMap F K) _).apply_symm_apply z]
      right_inv := fun τ' => RingHom.ext fun z => by
        show τ' (σe (algebraMap F K z)) = τ' z
        rw [show σe (algebraMap F K z) = z from (RingEquiv.ofBijective (algebraMap F K) _).symm_apply_apply z] }
  have hsum : ∑ τ : K →+* ℂ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter g τ).sum = 0 := by
    simp only [ginf]
    rw [Fintype.sum_equiv eτ (fun τ => (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f.1 (τ.comp (algebraMap F K))).sum)
      (fun τ' => (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f.1 τ').sum) (fun τ => rfl)]
    exact f.2.2
  have hq : ∀ w, RamanujanSelberg.q w = RamanujanSelberg.q (u w) := fun w => by
    obtain ⟨e, -, -, hq⟩ := loc_ext hs hT.llc w
    rw [← hu w]
    show ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) = ((Ideal.absNorm (w.under (𝓞 F)).asIdeal : ℕ) : ℝ)
    exact_mod_cast hq
  have hcond : ArtinGalois.AutomorphicAnalyticInputs.cond g = ArtinGalois.AutomorphicAnalyticInputs.cond f.1 := by
    unfold ArtinGalois.AutomorphicAnalyticInputs.cond
    congr 1
    · simp only [(key _).2, hq]
      exact finprod_comp_equiv (Equiv.ofBijective u hub) (f := fun v => RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.aExp f.1 v)
    · simp only [ginf]
      exact Fintype.prod_equiv eτ _ _ (fun τ => rfl)
  have hnn : g.n = f.1.n := by
    have := hbc.2.2.1
    rw [← this]
    show g.n = ∑ _i : Fin 1, g.n
    simp
  exact ⟨⟨g, gs, hsum⟩, hnn, hcond, fun w => (key w).1, gae.mono fun w hw m hm => (hw m hm).trans (by simp only [hu])⟩

end
end ArtinGaloisProofs.a12_b41
