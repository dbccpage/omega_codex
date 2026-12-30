import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.ConjugateDualSatake
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.LocalStarTransfer
open ArtinGaloisProofs.SplitTateLocalConstantDuality (transposeInverseTwist cjI transposeInverseTwist_isDual)

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem part_b (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (φg : RamanujanSelberg.G k f.n → ℂ) (hg : ArtinGalois.Aut.Sph φg)
    (rel : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φg a →
      RamanujanSelberg.Sat (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv v) f.φ (a.map (·⁻¹)))
    (w' : RamanujanSelberg.Pl k) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') f.n) (hσ' : ArtinGalois.Aut.Loc w' φg σ')
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv w')) f.n)
    (hσ : ArtinGalois.Aut.Loc (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv w') f.φ σ) :
    ∃ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv w')) f.n,
      σ.IsDual τ ∧ ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σ' τ :=
  ⟨cjI _ σ', ArtinGaloisProofs.LocalConjugateSelfDuality.iso_dual
    (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.loc_uniq f.pos f.φ f.cusp _ σ _ hσ (loc_move _ φg f.φ f.cusp hg hf rel w' σ' hσ'))
    (transposeInverseTwist_isDual _), Trp_cjI_complexConj w' σ'⟩

theorem core (f g : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (hg : ArtinGalois.Aut.Sph g.φ) (h : g.n = f.n)
    (hd : ∀ᶠ u in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum g u m = star (ArtinGalois.Pair.cuspFormDatum f (ArtinGalois.PW.conjOf u) m))
    (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (hσ : ArtinGalois.Aut.Loc w f.φ σ) :
    (∃ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) g.n, ArtinGalois.Aut.Loc (ArtinGalois.PW.conjOf w) g.φ σ') ∧
    ∀ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) g.n, ArtinGalois.Aut.Loc (ArtinGalois.PW.conjOf w) g.φ σ' →
      ∃ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n, σ.IsDual τ ∧ ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport (h ▸ σ') τ := by
  have hr := sat_rel f g hd
  have hinj := ArtinGaloisProofs.LocalFactorLogarithmicSeries.conjOf_inj (k := k)
  have hfc : ∀ᶠ v in cofinite, ∃ b, RamanujanSelberg.Sat (ArtinGalois.PW.conjOf v) f.φ b := hinj.tendsto_cofinite.eventually hf
  have hgc : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat (ArtinGalois.PW.conjOf v) g.φ a := hinj.tendsto_cofinite.eventually hg
  have hrc := hinj.tendsto_cofinite.eventually hr
  have rel2 : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v g.φ a →
      RamanujanSelberg.Sat (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv v) f.φ (a.map (·⁻¹)) := by
    filter_upwards [hr, hfc] with v hv hb a ha
    obtain ⟨b, hb⟩ := hb
    have e : a = b.map (·⁻¹) := (hv a b ha hb).trans (unit_sat f hf hb)
    rw [placeMap_complexConj_eq_conjOf, e, Multiset.map_map, show ((·⁻¹) ∘ (·⁻¹) : ℂ → ℂ) = id from funext fun z => inv_inv z,
      Multiset.map_id]
    exact hb
  have rel1 : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v f.φ a →
      RamanujanSelberg.Sat (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv v) g.φ (a.map (·⁻¹)) := by
    filter_upwards [hrc, hgc] with v hv ha' a ha
    obtain ⟨a', ha'⟩ := ha'
    rw [ArtinGaloisProofs.g1true.conjOf_conjOf] at hv
    have e : a' = a.map (·⁻¹) := (hv a' a ha' ha).trans (unit_sat f hf ha)
    rw [placeMap_complexConj_eq_conjOf, ← e]
    exact ha'
  obtain ⟨n', pos', φg, cg⟩ := g
  simp only at h hg rel1 rel2 ⊢
  subst h
  refine ⟨?_, ?_⟩
  · rw [← placeMap_complexConj_eq_conjOf w]
    exact ⟨_, loc_move _ f.φ φg cg hf hg rel1 w σ hσ⟩
  · obtain ⟨w', rfl⟩ : ∃ w', w = AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv w' :=
      ⟨ArtinGalois.PW.conjOf w, (ArtinGaloisProofs.LocalConjugateSelfDuality.placeMap_complexConj_conjOf w).symm⟩
    rw [show ArtinGalois.PW.conjOf (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv w') = w' by
      rw [placeMap_complexConj_eq_conjOf, ArtinGaloisProofs.g1true.conjOf_conjOf]]
    intro σ' hσ'
    exact part_b f hf φg hg rel2 w' σ' hσ' σ hσ

theorem main (π : ArtinGalois.PW.Form k)
    (hex : ∃ g : ArtinGalois.PW.NormalizedSphericalForm k, ∀ᶠ w in cofinite, ∀ m, 0 < m →
      ArtinGalois.Pair.cuspFormDatum g.1 w m = star (ArtinGalois.Pair.cuspFormDatum π.out.1 (ArtinGalois.PW.conjOf w) m))
    (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) π.out.1.n) (hσ : ArtinGalois.Aut.Loc w π.out.1.φ σ) :
    ∃ h : (ArtinGalois.PW.conjugateDualForm π).out.1.n = π.out.1.n,
      (∃ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (ArtinGalois.PW.conjugateDualForm π).out.1.n,
        ArtinGalois.Aut.Loc (ArtinGalois.PW.conjOf w) (ArtinGalois.PW.conjugateDualForm π).out.1.φ σ') ∧
      ∀ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (ArtinGalois.PW.conjugateDualForm π).out.1.n,
        ArtinGalois.Aut.Loc (ArtinGalois.PW.conjOf w) (ArtinGalois.PW.conjugateDualForm π).out.1.φ σ' →
        ∃ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) π.out.1.n, σ.IsDual τ ∧ ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport (h ▸ σ') τ := by
  refine ⟨ArtinGaloisProofs.LocalFactorLogarithmicSeries.dim_conjugateDual π, ?_⟩
  have hs : ArtinGalois.PW.conjugateDualForm π = ⟦hex.choose⟧ := by unfold ArtinGalois.PW.conjugateDualForm; rw [dif_pos hex]
  have hng : ArtinGalois.Pair.Near (ArtinGalois.PW.conjugateDualForm π).out.1 hex.choose.1 := by
    rw [hs]; exact Quotient.mk_out (s := ArtinGalois.PW.near) hex.choose
  have hd : ∀ᶠ u in cofinite, ∀ m, 0 < m →
      ArtinGalois.Pair.cuspFormDatum (ArtinGalois.PW.conjugateDualForm π).out.1 u m = star (ArtinGalois.Pair.cuspFormDatum π.out.1 (ArtinGalois.PW.conjOf u) m) :=
    (hng.and hex.choose_spec).mono fun _ hu m hm => (hu.1 m hm).trans (hu.2 m hm)
  exact core π.out.1 (ArtinGalois.PW.conjugateDualForm π).out.1 π.out.2.1 (ArtinGalois.PW.conjugateDualForm π).out.2.1 _ hd w σ hσ

end ArtinGaloisProofs.LocalStarTransfer
