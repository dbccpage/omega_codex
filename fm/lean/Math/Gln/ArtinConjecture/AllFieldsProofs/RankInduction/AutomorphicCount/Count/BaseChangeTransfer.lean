import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.DefiniteTransfer.LocalComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GeneralLinearCount.ConjugatePlaceMultiplicity
import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.ConditionalLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open scoped Classical UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem transferH_holds : TransferH := by
  intro hU hAD hE1 p _ C k _ _ w ι P W F hP hW hF e ϖ ψ₀ β θ N σ he hϖ hψ₀ hβ hθm hθ1 hθσ hC hSA hm hSph
  obtain ⟨hup, -, inp, hp, -, ida, cnt⟩ := hU
  have hb : 1 ≤ C.b := by
    have h1 := W.Tower₅.prime.two_le
    rw [hW.tw.rank] at h1
    change 2 ≤ 2 * C.b + 1 at h1
    omega
  let Z := UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame C.b P.unr P.so
  have hS : ∀ v, v ∉ Z.SB := fun v => Finset.notMem_empty v
  have hc₁ : UnitaryLift.cP P.w₁ ≠ P.w₁ := (hP.pw _ hP.pw₁).1
  have l₁ := hC.2 P.w₁ (hS _) hc₁
  have g₁ : (σ P.w₁).Good := ArtinAllFieldsProofs.DefiniteFrameTransfer.good_isoOfPullbackFstId Z (hS _) ⟨l₁.1, l₁.2.1⟩
  have hsc : AutomorphicRepresentationsGL.SC (σ P.w₁) := ArtinAllFieldsProofs.DefiniteFrameTransfer.sc_of_mult hE1 (Nat.succ_pos _) g₁ (show 2 ≤ e by omega) hϖ hψ₀ hβ
    (by rw [hθσ]; exact hm)
  have hon : UnitaryBaseChange.ScOn Z {P.w₁} F.M N := fun v hv => by
    obtain rfl := Finset.mem_singleton.1 hv
    exact ⟨hS _, σ _, hsc, l₁⟩
  let q := UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeMatrixFrame (n := C.b) P.unr P.so
  have cs : UnitaryBaseChange.Case Z (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) {P.w₁} := .inl ⟨⟨q⟩, by simp⟩
  obtain ⟨MH, I, m, s, pk, -, tH⟩ := hp k C.b _ (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) Z W.l P.unr hb
  have hid := ida cnt inp.2.1 inp.2.2.1 inp.1 k C.b _ (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) Z W.l P.unr hb
    (UnitaryBaseChange.landM k _ _ (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) (Nat.succ_pos _) P.unr ⟨q.α⟩) {P.w₁} F.M MH I 1 (by simp)
    (fun v hv => by obtain rfl := Finset.mem_singleton.1 hv; exact ⟨hc₁, by simpa using hc₁, hS _⟩) (hF.tr _ cs) (tH _ cs)
  obtain ⟨Pi, R⟩ := hup inp k C.b _ (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) Z {P.w₁} W.l.a F.M MH I _ m s P.unr hb hid pk N hC.1 hon (.inl rfl)
  have L := (UnitaryBaseChange.loc inp.1 k C.b _ (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k C.b) Z P.unr hb).1 F.M N hF.hm hC.1
  have hloc : ∀ v, UnitaryLift.cP v ≠ v → AutomorphicRepresentationsGL.IsIsomorphicRep (σ v) (Pi.loc v) := fun v hc =>
    UnitaryBaseChange.UnitaryLiftFromAscent.pull_iso Z (hS v) ((L.1 v hc).2 _ _ (hC.2 v (hS v) hc) (R.split v (hS v) hc))
  have hsv : ∀ v, v ≠ P.w₁ → v ≠ UnitaryLift.cP P.w₁ → (Pi.loc v).Sph := by
    intro v h1 h2
    by_cases hc : UnitaryLift.cP v = v
    · obtain ⟨hv, e0⟩ := ArtinAllFieldsProofs.DefiniteFrameTransfer.inert_orb hc
      obtain ⟨σv, li, fx⟩ := hSA _ hv
      obtain ⟨z, -, hz⟩ := R.unr _ hv σv li fx
      exact e0 ▸ (hz _ rfl).1
    · exact ArtinGaloisProofs.CuspidalIsomorphismTransfer.sph_iso (hloc v hc) (hSph v hc h1 h2)
  have h0 : 0 < C.N := Nat.succ_pos _
  obtain ⟨eG, φ, heG, hcusp, hsph, hrel, hsat, hinf, hopen⟩ := ArtinGaloisProofs.CuspidalIsomorphismTransfer.formOf hAD.2.2.2.2 h0 Pi R.coh.1
  obtain ⟨σ', hσ'⟩ := hAD.2.1 k C.N φ P.w₁ hcusp hsph
  have hriso : AutomorphicRepresentationsGL.IsIsomorphicRep (ArtinGalois.GL.localGeneralLinearRep σ') (σ P.w₁) :=
    ArtinGaloisProofs.CuspidalIsomorphismTransfer.repIso_trans₇ (UnitarySimilitudeShimura.HeckePolynomialTransfer.loc_iso (ArtinGaloisProofs.CuspidalIsomorphismTransfer.isLoc_of_loc heG hrel hσ'))
      (ArtinGaloisProofs.CuspidalIsomorphismTransfer.repIso_symm_of_repIso (hloc _ hc₁))
  let f : RamanujanSelberg.Form k := ⟨C.N, h0, φ, hcusp⟩
  have hI : ArtinGalois.FieldTowers.HasWeight W.Tower₅.l f := fun τ => by
    have hh := hinf τ
    rw [ArtinAllFieldsProofs.DefiniteFrameTransfer.inf_wt R.coh.2.2 τ] at hh
    rw [hW.lw τ]
    exact hh
  have polarization_condition : ArtinGalois.Aut.Polarised f := by
    refine ⟨hsph, fun τ => ⟨_, hI τ, (W.Tower₅.nodup τ).map Int.cast_injective, fun z hz => ?_⟩, ?_⟩
    · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hz
      refine ⟨x - (C.b : ℤ), ?_⟩
      show (x : ℂ) = _ + (((2 * C.b + 1 : ℕ) : ℂ) - 1) / 2
      push_cast
      ring
    · refine ArtinGaloisProofs.CuspidalIsomorphismTransfer.eventually_satake_conj_place_inv h0 R.coh.1 R.coh.2.1 hsat {P.w₁, UnitaryLift.cP P.w₁} fun v hv => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hsv v hv.1 hv.2
  have hspan := ArtinGalois.GL.f_span_holds hAD.2.2.2.2
  have hell : ArtinGalois.FieldTowers.Elliptic e P.w₁ f := by
    have hm' : ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β σ' ≠ 0 := by
      rw [hθσ σ', ArtinGaloisProofs.CuspidalIsomorphismTransfer.multiplicity_eq_of_repIso (e - 1) θ hriso]; exact hm
    unfold ArtinGalois.EllipticPrimeRank.mult at hm'
    obtain ⟨a, ha, ha0⟩ := ArtinGaloisProofs.CuspidalIsomorphismTransfer.ex_of_finrank hm'
    exact ArtinGaloisProofs.CuspidalIsomorphismTransfer.ell_of hspan f hsph (hopen P.w₁) hσ' (show 2 ≤ e by omega) hϖ hψ₀ hβ ha0 ha
  refine ⟨φ, hcusp, σ', fun v => AutomorphicTensorProduct.sat (Pi.loc v), Pi, R, hon, polarization_condition, hsph, hI, hσ', hriso, hell, ?_, ?_⟩
  · exact ArtinGalois.GL.f_conj_holds hAD.2.2.2.2 hspan k f e P.w₁ (UnitaryLift.cP P.w₁) polarization_condition (hopen _) (ArtinGaloisProofs.ConjugatePlaceMultiplicity.conjPl_cPl P.w₁) hell
  · intro v hv
    rw [show W.Tower₅.S = W.Tower₅.Sd ∪ W.Tower₅.Sf from rfl, hW.tw.sf, Finset.union_empty, hW.sd] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have h := hsv v hv.1 hv.2
    exact ⟨hsat v h, h, rfl, fun hc => (ArtinGaloisProofs.CuspidalIsomorphismTransfer.sat_iso (hloc v hc)).symm⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
