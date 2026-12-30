import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.EmbeddingBijective
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedTraceFormula
open LocalCorrespondence (lf WD)
open CharactersWithLocalConditions

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem under_of_over {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) :
    w.under (𝓞 F) = v := by
  by_contra hne
  have hle : ¬ v.asIdeal ≤ (w.under (𝓞 F)).asIdeal := fun h =>
    hne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le (w.under (𝓞 F)).isPrime.ne_top h).symm)
  obtain ⟨a, hav, hau⟩ := SetLike.not_le_iff_exists.1 hle
  have h1 : ‖(algebraMap F (lf v).K (algebraMap (𝓞 F) F a))‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := F) v (algebraMap (𝓞 F) F a)
    erw [this]
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem v a).2 hav
  have h2 : ‖e.f (algebraMap F (lf v).K (algebraMap (𝓞 F) F a))‖ = 1 := by
    rw [he]
    have hb : algebraMap F K (algebraMap (𝓞 F) F a) = algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) a) := by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rw [hb]
    have hw : algebraMap (𝓞 F) (𝓞 K) a ∉ w.asIdeal := fun h => hau h
    apply le_antisymm
    · rw [Valued.toNormedField.norm_le_one_iff]
      have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := K) w (algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) a))
      erw [this, (HeightOneSpectrum.valuation_eq_one_iff_notMem w).2 hw]
    · rw [Valued.toNormedField.one_le_norm_iff]
      have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := K) w (algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) a))
      erw [this, (HeightOneSpectrum.valuation_eq_one_iff_notMem w).2 hw]
  have ht : Tendsto (fun n : ℕ => e.f ((algebraMap F (lf v).K (algebraMap (𝓞 F) F a)) ^ n)) atTop (𝓝 0) := by
    have := (e.cont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1)
    rwa [map_zero] at this
  have hn := ht.norm
  simp only [map_pow, norm_pow, h2, one_pow, norm_zero] at hn
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn)

theorem over_of_def {v : RamanujanSelberg.Pl F} {u : RamanujanSelberg.Pl K} (σ : K →+* (lf v).Kb) (hov : ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ)
    (e : LocalCorrespondence.Ext (lf v) (lf u)) (hd : ArtinGalois.InducedFamilyCharacter.Def σ e) : e.Over := by
  intro a
  apply (algebraMap (lf u).K (lf u).Kb).injective
  rw [← e.comm, ← hov a, hd]

theorem tr_wd (φ' : ArtinGalois.Par.Fam K) {v : RamanujanSelberg.Pl F} (σ : K →+* (lf v).Kb) (hov : ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v σ) (g : (lf v).W)
    {u₁ u₂ : RamanujanSelberg.Pl K} (e₁ : LocalCorrespondence.Ext (lf v) (lf u₁)) (e₂ : LocalCorrespondence.Ext (lf v) (lf u₂)) (g₁ : (lf u₁).W) (g₂ : (lf u₂).W)
    (hd₁ : ArtinGalois.InducedFamilyCharacter.Def σ e₁) (hi₁ : e₁.Im g₁ g) (hd₂ : ArtinGalois.InducedFamilyCharacter.Def σ e₂) (hi₂ : e₂.Im g₂ g) :
    (φ'.fin u₁).tr g₁ = (φ'.fin u₂).tr g₂ := by
  have he₁ := over_of_def σ hov e₁ hd₁
  have he₂ := over_of_def σ hov e₂ hd₂
  have hu := place_unique ⟨u₁, under_of_over e₁ he₁⟩ ⟨u₂, under_of_over e₂ he₂⟩ e₁ e₂ he₁ he₂ σ hd₁ hd₂
  have hu' : u₁ = u₂ := congrArg Subtype.val hu
  subst hu'
  have hf : e₁.f = e₂.f := RingHom.ext fun a => by
    have h1 := congrFun (f_eq ⟨u₁, under_of_over e₁ he₁⟩ e₁ he₁) a
    have h2 := congrFun (f_eq ⟨u₁, under_of_over e₁ he₁⟩ e₂ he₂) a
    exact h1.trans h2.symm
  have hc := gen_ext ⟨u₁, under_of_over e₁ he₁⟩ e₁ he₁
    ((e₂.b.toRingHom.comp e₁.b.symm.toRingHom).comp (algebraMap (lf u₁).K (lf u₁).Kb))
    (algebraMap (lf u₁).K (lf u₁).Kb) (fun y => ?_) (fun a => ?_)
  rotate_left
  · show e₂.b (e₁.b.symm (algebraMap _ _ (algebraMap K _ y))) = _
    rw [← hd₁ y, RingEquiv.symm_apply_apply, hd₂ y, hd₁ y]
  · show e₂.b (e₁.b.symm (algebraMap _ _ (e₁.f a))) = _
    rw [← e₁.comm, RingEquiv.symm_apply_apply, e₂.comm, e₁.comm, hf]
  let c : (lf u₁).Kb ≃ₐ[(lf u₁).K] (lf u₁).Kb :=
    { e₁.b.symm.trans e₂.b with commutes' := fun a => congrArg (fun φ => φ a) hc }
  have hcg : ∀ t, c (g₁.1.1 (c.symm t)) = g₂.1.1 t := by
    intro t
    show e₂.b (e₁.b.symm (g₁.1.1 (e₁.b (e₂.b.symm t)))) = _
    rw [← hi₁, RingEquiv.symm_apply_apply, hi₂, RingEquiv.apply_symm_apply]
  obtain ⟨M'⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (lf u₁)
  obtain ⟨s, hs, hsz⟩ := exists_D M' c
  have hsz' : ∀ z, M'.ι (s⁻¹ z) = c.symm (M'.ι z) := by
    intro z
    have := hsz (s⁻¹ z)
    rw [show s (s⁻¹ z) = z from by simp] at this
    rw [this, AlgEquiv.symm_apply_apply]
  have hθ : (M'.θ g₂ : G) = s * M'.θ g₁ * s⁻¹ := by
    apply G_ext M'
    intro z
    rw [M'.eq, ← hcg]
    show _ = M'.ι (s ((M'.θ g₁ : G) (s⁻¹ z)))
    rw [hsz, M'.eq, hsz']
  rw [← model_ch_theta_apply M' (φ'.fin u₁).tr g₁, ← model_ch_theta_apply M' (φ'.fin u₁).tr g₂, hθ]
  have := character_conj_decompositionGroup M' (φ'.fin u₁) (inv_mem hs) (M'.θ g₁).2
  rw [inv_inv] at this
  exact this.symm

end ArtinGaloisProofs.InducedTraceFormula
