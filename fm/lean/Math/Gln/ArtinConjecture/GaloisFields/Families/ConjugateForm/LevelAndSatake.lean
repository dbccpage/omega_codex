import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.ConjugateIdeals
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.CharacterSumTransport
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Level
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ConjugateFormLevel
open ArtinGalois.Fam ArtinGalois.Fam.ConjugateForm
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf)

variable [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} {Y : Cyc A A' f}
  {n : ℕ} {χ χ' : Arith D'} {φ φ' : RamanujanSelberg.G D'.K D'.N → ℂ}

theorem npos (D : Datum B) : 0 < D.N := by have := B.h7; show 0 < B.p; omega

theorem cu (h : IsConjugateToralFormPair Y n χ χ' φ φ') : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ ∧ ArtinGalois.Fam.IsAlmostSphericalCuspForm φ' := ⟨⟨h.2.2.1.1, h.2.2.2.1⟩, h.2.2.2.2.2.1⟩

theorem conj_par (hI : AutomorphicInputs) (h : IsConjugateToralFormPair Y n χ χ' φ φ') {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    {P : Ideal Zb} {w w' : RamanujanSelberg.Pl D'.K} (hw : Lies P w) (hw' : Lies (Y.γ⁻¹ • P) w') :
    ∃ (e : LocalCorrespondence.Ext (lf w) (lf w')) (V : LocalCorrespondence.WD (lf w) D'.N) (V' : LocalCorrespondence.WD (lf w') D'.N), e.deg = 1 ∧
      (∀ (x : D'.K), (x : Qb) = Y.γ⁻¹ (x : Qb) → e.f (algebraMap D'.K _ x) = algebraMap D'.K _ x) ∧
      ArtinGalois.Aut.HasFiniteLocalParameter r w φ V ∧ ArtinGalois.Aut.HasFiniteLocalParameter r w' φ' V' ∧ LocalCorrespondence.WD.IsRes e V V' := by
  obtain ⟨hc, hc'⟩ := cu h
  obtain ⟨-, -, -, -, -, -, hcj, ⟨s, hs⟩, -⟩ := h
  obtain ⟨V, hV⟩ := ((hI.smo D'.K D'.N φ (npos D') hc).1 ar ε r hL w).1
  obtain ⟨e, V', hd, hef, hV', hr⟩ :=
    ((hI.tw D'.K D'.N φ hc).2.2.2.2.2 Y.γ⁻¹ s φ' hs hc' hcj).2 ar ε r hL w w' P V hw hw' hV
  refine ⟨e, V, V', hd, fun x hx => ?_, hV, hV', hr⟩
  rw [hef, show s x = x from Subtype.ext ((hs x).trans hx.symm)]

theorem over_ex (Y : Cyc A A' f) (w' : RamanujanSelberg.Pl D'.K) :
    ∃ (P : Ideal Zb) (w : RamanujanSelberg.Pl D'.K), Lies P w ∧ Lies (Y.γ⁻¹ • P) w' := by
  obtain ⟨Q, hQ⟩ := ArtinGaloisProofs.F8T_form.ex_lies w'
  obtain ⟨w, hw⟩ := exists_place_under_isMaximal D'.K (smul_max Y.γ hQ.1)
  exact ⟨Y.γ • Q, w, hw, (inv_smul_smul Y.γ Q).symm ▸ hQ⟩

theorem toral (hI : AutomorphicInputs) (h : IsConjugateToralFormPair Y n χ χ' φ φ') (w' : RamanujanSelberg.Pl D'.K) : Toral w' φ' := by
  intro ar ε r hL V'' hV''
  obtain ⟨P, w, hw, hw'⟩ := over_ex Y w'
  obtain ⟨e, V, V', hd, -, hV, hV', hr⟩ := conj_par hI h hL hw hw'
  obtain ⟨U, hU⟩ := h.2.2.2.2.1 w ar ε r hL V hV
  obtain ⟨U', hU', -⟩ := ArtinGaloisProofs.F8f_ord.sum_res (fun g' => ((im_all e hd).2 g').imp fun _ h => h.1) hU hr
  exact ⟨U', ArtinGaloisProofs.F8f_ord.sum_iso hU' (((hI.smo D'.K D'.N φ' (npos D') (cu h).2).1 ar ε r hL w').2.1 V'' V' hV'' hV')⟩

theorem sat_iff (hI : AutomorphicInputs) (h : IsConjugateToralFormPair Y n χ χ' φ φ') {P : Ideal Zb} {w w' : RamanujanSelberg.Pl D'.K} (hw : Lies P w)
    (hw' : Lies (Y.γ⁻¹ • P) w') (a : Multiset ℂ) : HasSatakeParameters₂ w φ a ↔ HasSatakeParameters₂ w' φ' a := by
  obtain ⟨ar, ε, r, hL⟩ : ∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r := hI.llc.2.2.1
  obtain ⟨e, V, V', hd, -, hV, hV', hr⟩ := conj_par hI h hL hw hw'
  exact (((hI.smo D'.K D'.N φ (npos D') (cu h).1).1 ar ε r hL w).2.2 V a hV).trans
    ((par_iff e hd hr a).trans
      (((hI.smo D'.K D'.N φ' (npos D') (cu h).2).1 ar ε r hL w').2.2 V' a hV').symm)

theorem conjugateForm_hasFixedVector (hI : AutomorphicInputs) {c : Coef B} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (hS : Seed A' c φ0') (h : IsConjugateToralFormPair Y n χ χ' φ φ') :
    HasLevelFixedVector D' φ' := by
  refine (hI.lev B D' φ' (cu h).2 hS.1.1 (toral hI h)).2 ?_
  intro ar ε r hL w' hIn V'' U'' hV'' hU'' u' j hu hdeg
  obtain ⟨x, hx, hxu⟩ := hu
  obtain ⟨P, w, hw, hw'⟩ := over_ex Y w'
  obtain ⟨e, V, V', hd, hef, hV, hV', hr⟩ := conj_par hI h hL hw hw'
  obtain ⟨U, hU⟩ := h.2.2.2.2.1 w ar ε r hL V hV
  obtain ⟨u, hi, hdu⟩ := (im_all e hd).2 u'
  have hxm : (x : 𝓞 D'.F) ∈ D.nn.map (ArtinGaloisProofs.F8f_lev.io Y.L.hF) := by
    have h1 := hx; rw [Y.lev] at h1; exact h1
  obtain ⟨y, hy, hyx⟩ := ArtinGaloisProofs.F8f_lev.bound D' Y.L.hF D.nn w' hxm
  have hy' : ArtinGaloisProofs.F8f_lev.io Y.L.hF y ∈ D'.nn := Y.lev ▸ Ideal.mem_map_of_mem _ hy
  have hfix : e.f (baseToCompletion w ((ArtinGaloisProofs.F8f_lev.io Y.L.hF y : 𝓞 D'.F) : D'.F)) =
      baseToCompletion w' ((ArtinGaloisProofs.F8f_lev.io Y.L.hF y : 𝓞 D'.F) : D'.F) :=
    hef _ (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 (fixF Y) _ (y : D.F).2).symm
  have ha := ((hI.llc.2.2.2.2.2.2 ar ε r hL).2 _ _ e).1 u' u hi
  have hf : e.f ((ar (lf w) u : (lf w).Kˣ) : (lf w).K) = ((ar (lf w') u' : (lf w').Kˣ) : (lf w').K) := by
    rw [ha, ArtinGaloisProofs.F8f_blk.embedding_localNorm_of_deg_one e hd]
  have hval : Valued.v (((ar (lf w) u : (lf w).Kˣ) : (lf w).K) - 1) ≤
      Valued.v (baseToCompletion w ((ArtinGaloisProofs.F8f_lev.io Y.L.hF y : 𝓞 D'.F) : D'.F)) := by
    refine val_le e ?_
    rw [map_sub, map_one, hf, hfix]
    exact hxu.trans hyx
  have hone : V.ρ u = 1 := (ArtinGaloisProofs.F8f_lev.sum_iff hU u).2 fun k =>
    (hI.lev B D' φ (cu h).1 hS.1.1 h.2.2.2.2.1).1 h.2.2.1.2.2.2.2.1 ar ε r hL w
      ((in_sdiff_iff_of_conjugate Y hS.2.1 hw hw').2 hIn) V U hV hU u k ⟨_, hy', hval⟩ (hdu.trans hdeg)
  have hiso := ((hI.smo D'.K D'.N φ' (npos D') (cu h).2).1 ar ε r hL w').2.1 V' V'' hV' hV''
  exact (ArtinGaloisProofs.F8f_lev.sum_iff hU'' u').1 (ArtinGaloisProofs.F8f_lev.iso_one hiso (ArtinGaloisProofs.F8f_lev.res_one hr hi hone)) j

theorem out_iff (hI : AutomorphicInputs) (hS0 : D'.S0p) (h1 : ∀ i', PlaceLiesAbove (D'.q i' n) (D.q (Y.L.ρ i') n))
    (h2 : ∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', v' = D'.q i' n) (h : IsConjugateToralFormPair Y n χ χ' φ φ') :
    (∀ w, ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w → ArtinGalois.Aut.Unr w φ') ∧
      ∀ w w' : RamanujanSelberg.Pl D'.K, MvP Y.γ w w' → ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w → ∀ a, HasSatakeParameters₂ w φ' a → HasSatakeParameters₂ w' φ a := by
  refine ⟨fun w' hout => ?_, ?_⟩
  · obtain ⟨P, w, hw, hw'⟩ := over_ex Y w'
    obtain ⟨-, ψ, hψ, hψ0, a, ha⟩ := h.2.2.1.2.2.2.1 w fun hc => hout ((in_union_iff_of_conjugate Y hS0 h1 h2 hw hw').1 hc)
    obtain ⟨ψ', hψ', hψ0', ha'⟩ := (sat_iff hI h hw hw' a).1 ⟨ψ, hψ, hψ0, ha⟩
    exact ⟨(cu h).2.2, ψ', hψ', hψ0', a, ha'⟩
  · rintro w' w ⟨Q, hQ, hQ'⟩ - a ha
    exact (sat_iff hI h (P := Y.γ • Q) hQ' ((inv_smul_smul Y.γ Q).symm ▸ hQ) a).2 ha

end ArtinGaloisProofs.ConjugateFormLevel

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.ConjugateForm.pLev_holds : ArtinGalois.Fam.ConjugateForm.ConjugateFormLevel₂ := by
  unfold ArtinGalois.Fam.ConjugateForm.ConjugateFormLevel₂
  intro _ hI _ _ B D D' c A A' f Y φ0' hS
  exact Filter.Eventually.of_forall fun n χ χ' φ φ' h => ⟨ArtinGaloisProofs.ConjugateFormLevel.toral hI h, ArtinGaloisProofs.ConjugateFormLevel.conjugateForm_hasFixedVector hI hS h⟩

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.ConjugateForm.pSat_holds : ArtinGalois.Fam.ConjugateForm.ConjugateFormSatake := by
  unfold ArtinGalois.Fam.ConjugateForm.ConjugateFormSatake
  intro _ hI _ _ B D D' c A A' f Y φ0' hS
  filter_upwards [Y.L.hR] with n hn χ χ' φ φ' h
  exact ArtinGaloisProofs.ConjugateFormLevel.out_iff hI hS.2.1 (fun i' => (hn.1 i').1) (fun i v' hv => (hn.2.1 i v' hv).imp fun _ e => e.2) h
