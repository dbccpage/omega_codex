import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.IsInduced
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

namespace ArtinGaloisProofs.LocalInductionOfCharacter

theorem ext_exists (hsan : LocalCorrespondence.LocalDataNonempty) {K L : Fld} [NumberField K] [NumberField L] [Algebra K L] {v : RamanujanSelberg.Pl K}
    (w : RamanujanSelberg.Pl L) (hw : w.under (𝓞 K) = v) : ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over := by
  subst hw
  exact hsan.2.2 K L w

theorem p_notin {K L : Fld} [NumberField K] [NumberField L] [Algebra K L] {v : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl L}
    (hw : w.under (𝓞 K) = v) {n : ℕ} (hv : (n : 𝓞 K) ∉ v.asIdeal) : (n : 𝓞 L) ∉ w.asIdeal := by
  intro h
  apply hv
  rw [← hw, HeightOneSpectrum.under_asIdeal, Ideal.under, Ideal.mem_comap, map_natCast]
  exact h

end ArtinGaloisProofs.LocalInductionOfCharacter

open ArtinGaloisProofs.LocalInductionOfCharacter in
theorem ArtinGalois.Fam.LocalInductionOfCharacter.n_join_holds : ArtinGalois.Fam.LocalInductionOfCharacter.N_join := by
  unfold ArtinGalois.Fam.LocalInductionOfCharacter.N_join
  intro hW hE hD
  unfold ArtinGalois.Fam.InductionLocalCompatibility.LocInd
  intro hIns B D A η hAri K _ hMid L _ h hL χ hχ hwdl v hv ar ε r hIL
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hk : D.kF ≤ K := hMid.1.1
  have hfin : Module.finrank K L = B.p := by
    rw [finrank_rel h, hL]
    exact relIndex_p A hMid.1
  haveI hfd : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [hfin]; exact B.fp.out.pos)
  obtain ⟨⟨i, hi⟩, hall⟩ := hW K v
  obtain ⟨hex, P, hP, hine⟩ := hall i hi
  obtain ⟨hfinite, hsum⟩ := hD K L h hfd v
  obtain ⟨hemb1, hemb2⟩ := hE K L h hfd v i hi
  letI : Fintype {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v} := hfinite.fintype
  have hsan : LocalCorrespondence.LocalDataNonempty := hIns.llc.2.1
  choose e he using fun w : {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v} => ext_exists hsan w.1 w.2
  choose Pw hPw using fun w : {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v} => ((hIns.smo L 1 χ one_pos hχ).1 ar ε r hIL w.1).1
  choose s hsK hsO using fun w : {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v} => hemb1 w.1 w.2 (e w) (he w)
  have hsum' : ∑ w, (e w).deg = B.p := by
    rw [← finsum_eq_sum_of_fintype, hsum (fun w => e w) he, hfin]
  have hmatch : ∀ (w : {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v}) (u' : (lf w.1).W) (g' : AbsGaloisRat),
      RegularReciprocity.St.IsWeilGroupImage ((e w).b.toRingHom.comp (i.comp (s w : Qb →+* Qb))) u' g' →
      B.iC ((A.psiEta η g').val 0 0) = (Pw w).ρ u' 0 0 := fun w u' g' hg' =>
    isWeilDeligne_rank_one_apply B.iC (A.psiEta η) _ (Pw w)
      (hwdl ar ε r hIL w.1 (Pw w) _ (p_notin w.2 hv) (hPw w) (hsO w)) u' g' hg'
  have hcover : ∀ s0 ∈ Gal K, ∃ (w : {w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v}) (u : (lf v).W) (g : AbsGaloisRat),
      RegularReciprocity.St.IsWeilGroupImage i u g ∧ RegularReciprocity.St.Over w.1 ((e w).b.toRingHom.comp (i.comp ((g⁻¹ * s0 : AbsGaloisRat) : Qb →+* Qb))) := by
    intro s0 hs0
    obtain ⟨w, hw, H⟩ := hemb2 s0 hs0
    obtain ⟨u, g, hg, hO⟩ := H (e ⟨w, hw⟩) (he ⟨w, hw⟩)
    exact ⟨⟨w, hw⟩, u, g, hg, hO⟩
  exact ⟨{w : RamanujanSelberg.Pl L // w.under (𝓞 K) = v}, inferInstance, Equiv.refl _, e, Pw, InducedWeilDeligneRep A η i hex hi hMid.1.1 hP hv hine,
    he, hPw, isInd_main A η hMid h hL i hex hi hP hv hine Subtype.val e Pw s hsK hsO hmatch hsum' hcover,
    Vw_unramified A η i hex hi hMid.1.1 hP hv hine, i, hi,
    fun Φ g _ hg => charpoly_Vw_eq_map_charpoly_indRep A η i hex hi hMid.1.1 hP hv hine Φ g hg⟩
