import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.CharacterProduct
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.InverseCharacter
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.UnitsAndInertia
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalUnramified ArtinGaloisProofs.ConjugateHodgeTateWeights ArtinGaloisProofs.SmallPlaceUnits

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.CharacterUnramifiedAtP.smallUnits_holds : ArtinGalois.Fam.CharacterUnramifiedAtP.SmallUnits := by
  unfold ArtinGalois.Fam.CharacterUnramifiedAtP.SmallUnits
  intro _ hIns _ _ B D A η hA _ _ hNF χ hχ hBel a ε r hIsL w' P' hpw' hPar K1 _ h w e U _ hFC hRes hSmall j0 χa hJ
    hμ v _ hOvw' e1 hOver x u hnm g0 hg0
  obtain ⟨Pz, ⟨hPmax, hPL⟩, hSP⟩ := hSmall
  have hp : (B.p : Zb) ∈ Pz := by
    have h0 : ((B.p : ℕ) : 𝓞 ↥(D.kF ⊔ A.M)) ∈ Pz.under (𝓞 ↥(D.kF ⊔ A.M)) := hPL ▸ hpw'
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at h0
    exact h0
  have hO : ArtinGalois.Data.Over B.p Pz := ⟨hPmax, hp⟩
  have hv : Pz.under (𝓞 D.F) = v.1.asIdeal := by
    obtain ⟨Q, -, hQL, hQF⟩ := hOvw'
    have e0 : ArtinGalois.Data.LieOverSamePlace (D.kF ⊔ A.M) Pz Q := hPL.trans hQL.symm
    rw [← hQF]; exact same_mono (hF0 D A) e0
  obtain ⟨j, hj⟩ := (PadicHodge.trans B.p).ex Pz hPmax hp
  let pt' : WeilDeligneTheory.Pt := WeilDeligneTheory.Pt.mk (D.kF ⊔ A.M) inferInstance w' Pz hPmax hPL
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (RingEquiv.refl (LocalCorrespondence.lf w').K : pt'.K ≃+* (LocalCorrespondence.lf w').K) :=
    LocalCorrespondence.model_aux_statement_holds (LocalCorrespondence.lf w') (LocalCorrespondence.lf w') (RingEquiv.refl _) continuous_id
  obtain ⟨ι, hι⟩ := LocalCorrespondence.dw4.1 (LocalCorrespondence.lf w') pt' (RingEquiv.refl _) tp
  let M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf w') := hι.toModel₂ LocalCorrespondence.Fin0.dw3
  have ag := LocalCorrespondence.Fin0.artin_reciprocity_aux_holds WeilDeligneDictionary.Fin1.ovFact a hIsL.1 (LocalCorrespondence.lf w') M
  have ov : RegularReciprocity.St.Over w' ι := fun b => hι.alg b
  have sp : RegularReciprocity.St.InduceSamePrime ι j Pz := ⟨hj, hι.ind⟩
  have llc := hIns.llc
  obtain ⟨h', hh'⟩ := (llc.2.1.2.1 (LocalCorrespondence.lf w') (LocalCorrespondence.lf w) e g0).exists
  have nat := ((llc.2.2.2.2.2.2 a ε r hIsL).2 (LocalCorrespondence.lf w') (LocalCorrespondence.lf w) e).1 g0 h' hh'
  rw [hg0] at nat
  have hag := ag h'
  have img : RegularReciprocity.St.IsWeilGroupImage ι h' ((M.θ h' : WeilDeligneTheory.WW (D.kF ⊔ A.M) Pz) : AbsGaloisRat) := fun z => M.eq h' z
  let pt : WeilDeligneTheory.Pt := WeilDeligneTheory.Pt.mk D.F inferInstance v.1 Pz hPmax hv
  have le : pt.IsLocalExtension pt' := ⟨hF0 D A, rfl⟩
  obtain ⟨hsub, -⟩ := WeilDeligneTheory.weil.sub pt pt' le
  set g : AbsGaloisRat := ((M.θ h' : WeilDeligneTheory.WW (D.kF ⊔ A.M) Pz) : AbsGaloisRat) with hgdef
  have m' : g ∈ pt'.W := (M.θ h').2
  have gW : g ∈ pt.W := by rw [hsub] at m'; exact m'.1
  have rn := congrArg (fun z : pt.Kˣ => (z : pt.K)) (BaseChangeAndInduction.SupportCharacterSeparation.localNorm_reciprocity le ⟨g, m'⟩ gW)
  simp only at rn
  rw [LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm le] at rn
  obtain ⟨f, hf⟩ := WeilDeligneTheory.F.PlaceLiesOverAlong₂.ex (WeilDeligneTheory.F.liesOver_inclusion_of_le le)
  rw [WeilDeligneTheory.F.localNorm_eq₂ le.1 hf] at rn
  have e2 : ((WeilDeligneTheory.weilReciprocityMap pt' ⟨g, m'⟩ : pt'.Kˣ) : pt'.K) = e.nm u := by
    rw [← nat, hag]; rfl
  rw [e2] at rn
  have hc : ∀ b : D.F, e.f (f (algebraMap D.F (WeilDeligneTheory.F.FinitePlaceCompletion v.1) b)) = e1.f (algebraMap D.F (LocalCorrespondence.lf v.1).K b) := by
    intro b
    rw [hf.2 b]
    exact (hFC b).trans (hOver b).symm
  rw [norm_factors_through_tower (WeilDeligneTheory.F.inc le.1) f hf e e1 hc u, hnm] at rn
  have gI : g ∈ WeilDeligneTheory.LocalInertiaGroup D.F Pz := mem_inertia_of_reciprocity_unit pt ⟨g, gW⟩ x rn
  have hm : g ∈ (PadicHodge.res j).range := by
    have e3 := (PadicHodge.trans B.p).range Pz j hj
    rw [e3]; exact ((WeilDeligneTheory.weil.le pt).2 gW).1
  obtain ⟨γ, hγ⟩ := MonoidHom.mem_range.1 hm
  have γL : γ ∈ DworkFamily.St.localGaloisSubgroup j (D.kF ⊔ A.M) Pz :=
    RegularReciprocity.PadicHodgeComparison.mem_locR.2 ⟨hγ ▸ ((WeilDeligneTheory.weil.le pt).2 gW).1, hγ ▸ ((WeilDeligneTheory.weil.le pt').2 m').2⟩
  have dγ : PadicHodge.Deg γ 0 0 := ((PadicHodge.trans B.p).ine Pz j γ hj).1 (hγ ▸ gI.1)
  obtain ⟨σ, hLoc, hIso⟩ := hPar
  have hW := (hBel.2.2.2 a ε r hIsL w' σ ι hLoc ov).2 hpw'
  obtain ⟨rB, NB, hWD, -, hfull⟩ := hW j Pz sp
  obtain ⟨uu, X, hu1, -, -, -, hX⟩ := hfull trivial
  have key1 := congrArg (· 0 0) (hX γ γL h' (hγ ▸ img))
  rw [u11 uu hu1] at key1
  simp [Matrix.mul_apply, LocalCorrespondence.LF.nrm] at key1
  have k1 : B.iC (rB γ 0 0) = (r (LocalCorrespondence.lf w') 1 σ).ρ h' 0 0 := mul_right_cancel₀ (gl_fin_one_entry_ne_zero X) (key1.trans (mul_comm _ _))
  obtain ⟨Y, -, hY⟩ := hIso
  have k2 := congrArg (· 0 0) (hY h')
  simp [Matrix.mul_apply] at k2
  obtain ⟨Z, -, hZ⟩ := hRes
  have k3 := congrArg (· 0 0) (hZ g0 h' hh')
  simp [Matrix.mul_apply] at k3
  obtain ⟨ρ2, r2, hW2, hρ2, hr2⟩ := eta_inv hIns A η hA K1 h.1.1 j0 χa hJ hμ v Pz hPmax hv hp hSP j hj
  rw [← loc_eq A hO j] at hW2
  have hcr := A.crys Pz hO j hj
  have hWψ := wd_mul hWD hW2 hcr.1 (fun g' _ => by
    rw [hρ2 g']
    simp [DworkFamily.St.pullbackToLocalGalois, F0.psiEta, Matrix.mul_apply])
  have k4 := congrArg (· 0 0) (PadicHodge.Z.isWD_eq_one_of_sSt_of_deg_zero hWψ (PadicHodge.semistable_of_crystalline hcr) γL dγ)
  simp [Matrix.mul_apply] at k4
  have hu' : ((x : HeightOneSpectrum.adicCompletionIntegers D.F v.1) : HeightOneSpectrum.adicCompletion D.F v.1) =
      (WeilDeligneTheory.weilReciprocityMap pt ⟨PadicHodge.res j γ, hγ ▸ gW⟩ : pt.K) := by
    rw [rn]; congr 2; exact Subtype.ext hγ.symm
  have k5 := hr2 γ (hγ ▸ gW) (hγ ▸ gI) x hu'
  rw [k5] at k4
  have k6 : rB γ 0 0 = (χa.χ v x : Ql B.p) := by
    have hn : ((χa.χ v x : (Ql B.p)ˣ) : Ql B.p) ≠ 0 := Units.ne_zero _
    field_simp at k4
    exact k4
  calc U.ρ g0 0 0 = P'.ρ h' 0 0 := mul_right_cancel₀ (gl_fin_one_entry_ne_zero Z) (k3.trans (mul_comm _ _))
    _ = (r (LocalCorrespondence.lf w') 1 σ).ρ h' 0 0 := mul_right_cancel₀ (gl_fin_one_entry_ne_zero Y) (k2.trans (mul_comm _ _))
    _ = B.iC (rB γ 0 0) := k1.symm
    _ = B.iC (χa.χ v x) := by rw [k6]
