import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.UnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.GaloisConjugation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.UnramifiedWeilDeligne
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.CharacterSumTransport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.TwistsAndInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Conjugate
set_option autoImplicit false
open Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.rk_fam
open ArtinGalois.Fam (Base Datum Coef Loci FamilyThroughAnchor CanP IsAlmostSphericalCuspForm Lies SatAt HasSatakeParameters₂ UnrAt GalK MapsPlaceTo₅ IsInv)
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)
open LocalCorrespondence (lf WD)

theorem res_unr {x y : LocalCorrespondence.LF} {n : ℕ} (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) {V : WD x n} {U : WD y n}
    (hr : WD.IsRes e V U) (hV : V.Unr) : U.Unr :=
  ArtinGaloisProofs.QuadraticDescentOffP.unr_of_res (ArtinGaloisProofs.DescentAtP.extInv e h)
    (fun u hu => ArtinGaloisProofs.e_s3.lift_inertia _ (ArtinGaloisProofs.DescentAtP.extInv_deg e h) (ArtinGaloisProofs.a5_l5s.q_eq e h) u hu)
    (ArtinGaloisProofs.DescentAtP.isRes_inv e h hr) hV

theorem sph_of_unr {K : Fld} [NumberField K] {n : ℕ} {w : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} (h : UnrAt w φ) :
    ArtinGalois.Aut.Sph φ := by
  obtain ⟨a, ψ, hψ, hne, -⟩ := h
  by_contra hs
  apply hne
  have e : {ψ : RamanujanSelberg.G K n → ℂ | ArtinGalois.Aut.Sph φ ∧ RamanujanSelberg.IsCuspForm ψ ∧
      ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => hs h.1
  unfold ArtinGalois.Aut.SatakeSpan at hψ
  rw [e, Submodule.span_empty, Submodule.mem_bot] at hψ
  exact hψ

theorem formSpace_le_of_eqv {K : Fld} [NumberField K] {n : ℕ} {φ ψ : RamanujanSelberg.G K n → ℂ} (cφ : IsAlmostSphericalCuspForm φ) (cψ : IsAlmostSphericalCuspForm ψ)
    (e : ArtinGaloisProofs.InvariantCyclicDescent.Eqv ψ φ) : ArtinGalois.Aut.SatakeSpan ψ ≤ ArtinGalois.Aut.SatakeSpan φ := by
  refine Submodule.span_le.2 ?_
  rintro ξ ⟨-, hc, hξ⟩
  refine Submodule.subset_span ⟨cφ.2, hc, ?_⟩
  filter_upwards [hξ, e, ArtinGaloisProofs.InvariantCyclicDescent.eventually_satake_pr cψ] with u h1 h2 h3 a ha
  rw [← ArtinGaloisProofs.InvariantCyclicDescent.satakeParameter_eq cφ ha, ← h2]
  exact h1 _ h3

theorem ac_inv [CanP] {B : Base} {D : Datum B} (hI : ArtinGalois.Fam.AutomorphicInputs) {φ : RamanujanSelberg.G D.K D.N → ℂ} (c : IsAlmostSphericalCuspForm φ)
    (h : IsInv φ) {g : AbsGaloisRat} (hg : GalK D g) : ArtinGaloisProofs.InvariantCyclicDescent.HasConjugateParameters B.E g φ φ := by
  obtain ⟨ψ, -, hψ, hs⟩ := (hI.smo D.K D.N φ (show 0 < D.N from B.fp.out.pos) c).2.2
  filter_upwards [h g hg, ArtinGaloisProofs.InvariantCyclicDescent.eventually_satake_pr c, ArtinGaloisProofs.F8_pol.cof_image hg.2 (ArtinGaloisProofs.InvariantCyclicDescent.eventually_satake_pr c)]
    with w h1 h2 h3 P w' hP hP'
  have hR : HasSatakeParameters₂ w φ (ArtinGaloisProofs.InvariantCyclicDescent.pr φ w) := ⟨φ, ArtinGaloisProofs.F8_pol.mem_span_self_of_isCuspForm c.2 c.1, c.1.ne, h2⟩
  have e := h1 w' _ ⟨P, hP.1, hP.2, hP'.2⟩ hR
  have e' : SatAt w' φ (ArtinGaloisProofs.InvariantCyclicDescent.pr φ w') := ⟨φ, ArtinGaloisProofs.F8_pol.mem_span_self_of_isCuspForm c.2 c.1, c.1.ne, h3 P w' hP hP'⟩
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne (hs w' _ e') (hs w' _ e)

set_option maxHeartbeats 800000 in
theorem invUnr : InvUnr := by
  intro _ B D c 𝔊 φ 𝓕 hF g w w' hg hmv hu
  have hI := hF.ins
  have hn : 0 < D.N := B.fp.out.pos
  have cφ : IsAlmostSphericalCuspForm φ := ⟨𝓕.anc.2.1.1.1, sph_of_unr hu⟩
  obtain ⟨a0, ε0, r0, hL⟩ := hI.llc.2.2.1
  obtain ⟨⟨V, hV⟩, -, hiff⟩ := (hI.smo D.K D.N φ hn cφ).1 a0 ε0 r0 hL w
  obtain ⟨a, ha⟩ := hu
  have hVu : V.Unr := ((hiff V a hV).1 ha).1
  obtain ⟨P, hPm, hP1, hP2⟩ := hmv
  have hP : Lies P w := ⟨hPm, hP1⟩
  have hP' : Lies (g • P) w' := ⟨ArtinGaloisProofs.F8_pol.smul_max g hPm, hP2⟩
  obtain ⟨s, hs⟩ := ArtinGaloisProofs.F8B_tw.ex_aut hg.2
  obtain ⟨φ', cφ', hcj⟩ := (hI.tw D.K D.N φ cφ).2.1 g hg.2
  obtain ⟨e, V', hdeg, -, hV', hres⟩ :=
    ((hI.tw D.K D.N φ cφ).2.2.2.2.2 g s φ' hs cφ' hcj).2 a0 ε0 r0 hL w w' P V hP hP' hV
  have hV'u : V'.Unr := res_unr e hdeg hres hVu
  have hW := ArtinGaloisProofs.DescentLocalUnramified.weilDeligne_unramified_iff_sum hI.llc
  have hinv : ArtinGaloisProofs.InvariantCyclicDescent.HasConjugateParameters B.E g φ φ := ac_inv hI cφ 𝓕.anc.1 hg
  suffices key : ∃ ψ : RamanujanSelberg.G D.K D.N → ℂ, IsAlmostSphericalCuspForm ψ ∧ ArtinGaloisProofs.InvariantCyclicDescent.Eqv ψ φ ∧
      ∃ U : WD (lf w') D.N, ArtinGalois.Aut.HasFiniteLocalParameter r0 w' ψ U ∧ U.Unr by
    obtain ⟨ψ, cψ, he, U, hU, hUu⟩ := key
    obtain ⟨b, hb⟩ := (hW _ _ U).2.2 hUu
    obtain ⟨ξ, hξ, hne, hsat⟩ := (((hI.smo D.K D.N ψ hn cψ).1 a0 ε0 r0 hL w').2.2 U b hU).2 ⟨hUu, hb⟩
    exact ⟨b, ξ, formSpace_le_of_eqv cφ cψ he hξ, hne, hsat⟩
  by_cases hgE : g ∈ Gal B.E
  · exact ⟨φ', cφ', ArtinGaloisProofs.InvariantCyclicDescent.ac_det hg.2 (ArtinGaloisProofs.InvariantCyclicDescent.hasConjugateParameters_of_conjugate hgE cφ cφ' hcj) hinv, V', hV', hV'u⟩
  · obtain ⟨ξ, cξ, hdu⟩ := (hI.tw D.K D.N φ' cφ').2.2.1
    obtain ⟨V'', hV'', hdual⟩ := ((hI.tw D.K D.N φ' cφ').2.2.2.2.1 ξ cξ hdu).2 a0 ε0 r0 hL w' V' hV'
    have hac : ArtinGaloisProofs.InvariantCyclicDescent.HasConjugateParameters B.E g φ ξ := by
      filter_upwards [hcj, ArtinGaloisProofs.InvariantCyclicDescent.eventually_satake_pr cφ, ArtinGaloisProofs.F8_pol.cof_image hg.2 hdu] with u h1 h2 h3 Q u' hQ hQ'
      rw [ArtinGaloisProofs.InvariantCyclicDescent.ee, if_neg hgE]
      exact ArtinGaloisProofs.InvariantCyclicDescent.satakeParameter_eq cξ (h3 Q u' hQ hQ' _ (h1 Q u' _ hQ hQ' h2))
    exact ⟨ξ, cξ, ArtinGaloisProofs.InvariantCyclicDescent.ac_det hg.2 hac hinv, V'', hV'',
      (hW _ _ V'').2.1 V' (ArtinGaloisProofs.F8f_ord.dual_symm' hdual) hV'u⟩

end ArtinGaloisProofs.rk_fam
