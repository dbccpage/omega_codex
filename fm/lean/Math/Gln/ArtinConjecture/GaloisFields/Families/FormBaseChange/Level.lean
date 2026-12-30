import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.NormsOfDeepUnits
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8f_lev
open ArtinGalois.Fam ArtinGalois.Fam.F8T_form ArtinGaloisProofs.F8T_form
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf)

variable {B : Base}

def io {F F' : Fld} (h : F ≤ F') : 𝓞 F →+* 𝓞 F' :=
  RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom

theorem fieldInclusionMap_injective {F F' : Fld} (h : F ≤ F') : Function.Injective (io h) := fun a b e =>
  RingOfIntegers.ext ((IntermediateField.inclusion h).toRingHom.injective
    (congrArg (fun z : 𝓞 F' => (z : F')) e))

theorem comap_io_eq_und_asIdeal {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') (v : RamanujanSelberg.Pl F') :
    v.asIdeal.comap (io h) = (AutomorphicTensorProduct.und h v).asIdeal := by
  rw [AutomorphicTensorProduct.placeBelow_asIdeal_eq]; rfl

theorem bound (D' : Datum B) {F : Fld} [NumberField F] (h : F ≤ D'.F) (I : Ideal (𝓞 F)) (w : RamanujanSelberg.Pl D'.K)
    {x : 𝓞 D'.F} (hx : x ∈ I.map (io h)) :
    ∃ y ∈ I, Valued.v (baseToCompletion w (x : D'.F)) ≤ Valued.v (baseToCompletion w ((io h y : 𝓞 D'.F) : D'.F)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, le_rfl⟩
  · exact ⟨0, I.zero_mem, by simp⟩
  · rintro a b - - ⟨y, hy, ha⟩ ⟨z, hz, hb⟩
    rw [show baseToCompletion w ((a + b : 𝓞 D'.F) : D'.F) = baseToCompletion w (a : D'.F) + baseToCompletion w (b : D'.F) by simp [baseToCompletion]]
    rcases le_total (Valued.v (baseToCompletion w ((io h y : 𝓞 D'.F) : D'.F)))
      (Valued.v (baseToCompletion w ((io h z : 𝓞 D'.F) : D'.F))) with c | c
    · exact ⟨z, hz, Valuation.map_add_le _ (ha.trans c) hb⟩
    · exact ⟨y, hy, Valuation.map_add_le _ ha (hb.trans c)⟩
  · rintro a b - ⟨y, hy, hb⟩
    refine ⟨y, hy, ?_⟩
    rw [smul_eq_mul, show baseToCompletion w ((a * b : 𝓞 D'.F) : D'.F) = baseToCompletion w (a : D'.F) * baseToCompletion w (b : D'.F) by
      simp [baseToCompletion], map_mul]
    refine le_trans (mul_le_of_le_one_left zero_le ?_) hb
    exact WeilDeligneTheory.F.int_le (isIntegral_of_isIntegralElem_intCast (isIntegralElem_map₂ ((algebraMap D'.K (w.adicCompletion D'.K)).comp
      (IntermediateField.inclusion D'.hFK).toRingHom) a.isIntegral_coe))

theorem triv {D D' : Datum B} (L : DatumLiesOver D D') (hI : AutomorphicInputs) (hT : BaseChangeTowerProperties) (n : ℕ)
    (hR : n ≠ 0 → ∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', v' = D'.q i' n) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hD : D.LevelSupportedAwayFromP) (hSit : ToralFormBaseChangeSetting n χ φ φ') {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (w' : RamanujanSelberg.Pl D'.K) (hw' : D'.LiesAbovePlaceSet₂ (↑D'.S0 \ D'.P) w')
    (V' : LocalCorrespondence.WD (lf w') D'.N) (hV' : ArtinGalois.Aut.HasFiniteLocalParameter r w' φ' V') (u' : (lf w').W) (y : 𝓞 D.F) (hy : y ∈ D.nn)
    (hu : Valued.v (((ar (lf w') u' : (lf w').Kˣ) : (lf w').K) - 1) ≤
      Valued.v (baseToCompletion w' ((io L.hF y : 𝓞 D'.F) : D'.F))) (hd : LocalCorrespondence.LF.deg u' = 0) : V'.ρ u' = 1 := by
  obtain ⟨-, hF, htor, hbc⟩ := hSit
  have hc : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ := ⟨hbc.1, hbc.2.2.1⟩
  have hc' : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ' := ⟨hbc.2.1, hbc.2.2.2.1⟩
  have hn : 0 < D.N := by have := B.h7; show 0 < B.p; omega
  have := tcK D
  have hK := reach_le L.reach
  let _ : Algebra D.K D'.K := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  have llc := hI.llc
  obtain ⟨e, he⟩ := llc.2.1.2.2 D.K D'.K w'
  have hund : w'.under (𝓞 D.K) = AutomorphicTensorProduct.und hK w' := HeightOneSpectrum.ext (AutomorphicTensorProduct.placeBelow_asIdeal_eq hK w').symm
  have hov : PlaceLiesAbove w' (w'.under (𝓞 D.K)) := hund ▸ place_liesOver_placeBelow hK w'
  have hw : w'.under (𝓞 D.K) = AutomorphicTensorProduct.und hK w' := hund
  obtain ⟨⟨V, hV⟩, -, hsat⟩ := (hI.smo D.K D.N φ hn hc).1 ar ε r hL (w'.under (𝓞 D.K))
  obtain ⟨U, hU⟩ := htor _ ar ε r hL V hV
  obtain ⟨Vr, hVr⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex e V
  have hpar := ((hT B D.K D'.K D.N hn L.reach φ φ' hbc).2.2.1 hK w' _ hov (htor _)).2 ar ε r hL e V Vr he hV hVr
  have hiso := (((hI.smo D'.K D'.N φ' hn hc').1 ar ε r hL w').2.1 Vr V' hpar hV')
  obtain ⟨f, -, hf⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex e
  obtain ⟨u, hi, hdu⟩ := hf u'
  rw [hd, mul_zero] at hdu
  refine iso_one hiso (res_one hVr hi ?_)
  have ha := ((llc.2.2.2.2.2.2 ar ε r hL).2 _ _ e).1 u' u hi
  have hyF : e.f (algebraMap D.K _ (IntermediateField.inclusion D.hFK (y : D.F))) =
      baseToCompletion w' ((io L.hF y : 𝓞 D'.F) : D'.F) :=
    (he _).trans (congrArg (algebraMap D'.K _) (Subtype.ext rfl))
  let yK : 𝓞 D.K := io D.hFK y
  have hdeep := deep w' e he yK ((ar (lf w') u' : (lf w').Kˣ) : (lf w').K) (hu.trans_eq (congrArg _ hyF.symm))
  rw [← ha] at hdeep
  obtain ⟨v', hv', hov'⟩ := hw'
  have hv : PlaceLiesAbove (w'.under (𝓞 D.K)) (AutomorphicTensorProduct.und L.hF v') ∧ PlaceLiesAbove v' (AutomorphicTensorProduct.und L.hF v') := by
    refine ⟨?_, place_liesOver_placeBelow L.hF v'⟩
    obtain ⟨P, hP, h1, h2⟩ := hov'
    exact ⟨P, hP, hund ▸ AutomorphicTensorProduct.under_eq_placeUnder_of_under h1, AutomorphicTensorProduct.under_eq_placeUnder_of_under h2⟩
  have hnP : AutomorphicTensorProduct.und L.hF v' ∉ D.P := fun h => hv'.2 ((L.hP v').2 ⟨_, h, hv.2⟩)
  by_cases h0 : AutomorphicTensorProduct.und L.hF v' ∈ D.S0
  · refine (sum_iff hU u).2 fun j => ?_
    exact (hI.lev B D φ hc hD htor).1 hF.2.2.2.2.1 ar ε r hL _ ⟨_, ⟨h0, hnP⟩, hv.1⟩ V U hV hU u j
      ⟨y, hy, hdeep⟩ hdu
  · have hout : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w'.under (𝓞 D.K)) := by
      rintro ⟨v, hv1, hv2⟩
      have e1 : v = AutomorphicTensorProduct.und L.hF v' := (eq_placeBelow_of_liesOver D.hFK hv2).trans (eq_placeBelow_of_liesOver D.hFK hv.1).symm
      subst e1
      rcases hv1 with hv1 | hv1
      · exact h0 hv1
      · by_cases hn0 : n = 0
        · simp [Datum.AuxiliaryPlaceSet₂, hn0] at hv1
        · simp only [Datum.AuxiliaryPlaceSet₂, hn0, if_false, Set.mem_range] at hv1
          obtain ⟨i, hi'⟩ := hv1
          obtain ⟨i', e'⟩ := hR hn0 i v' (hi' ▸ hv.2)
          exact D'.qS i' n (e' ▸ hv'.1)
    obtain ⟨-, ψ, hψ, hψ0, a, ha'⟩ := hF.2.2.2.1 _ hout
    exact unr_one ((hsat V a hV).1 ⟨ψ, hψ, hψ0, ha'⟩).1 hdu

end ArtinGaloisProofs.F8f_lev

open ArtinGalois.Fam ArtinGalois.Fam.F8T_form in
set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.F8T_form.pLev_holds : ArtinGalois.Fam.F8T_form.BaseChangeUniformLevel := by
  unfold ArtinGalois.Fam.F8T_form.BaseChangeUniformLevel
  intro B D D' L hS hOK hyp227 hI hS' hT
  have hnn : D'.nn * D.nn.map (ArtinGaloisProofs.F8f_lev.io L.hF) ≠ ⊥ :=
    mul_ne_zero D'.hnn fun h => D.hnn ((Ideal.map_eq_bot_iff_of_injective (ArtinGaloisProofs.F8f_lev.fieldInclusionMap_injective L.hF)).1 h)
  have hle : D'.nn * D.nn.map (ArtinGaloisProofs.F8f_lev.io L.hF) ≤ D'.nn := Ideal.mul_le_left
  have hle2 : D'.nn * D.nn.map (ArtinGaloisProofs.F8f_lev.io L.hF) ≤ D.nn.map (ArtinGaloisProofs.F8f_lev.io L.hF) := Ideal.mul_le_right
  have hN : (D'.lv _ hnn).LevelSupportedAwayFromP := by
    intro v hv
    rcases (Ideal.IsPrime.mul_le v.isPrime).1 hv with h | h
    · exact hyp227.1 v h
    · rw [Ideal.map_le_iff_le_comap, ArtinGaloisProofs.F8f_lev.comap_io_eq_und_asIdeal] at h
      obtain ⟨h1, h2⟩ := hOK.1 _ h
      refine ⟨hS v _ (ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow L.hF v) h1, fun hP => h2 ?_⟩
      obtain ⟨u, hu, huv⟩ := (L.hP v).1 hP
      exact ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver L.hF huv ▸ hu
  refine ⟨_, hnn, hle, ⟨hN, ?_⟩, ?_⟩
  · obtain ⟨w, hw, hk⟩ := hyp227.2
    refine ⟨w, hw, fun k hkU => hk k ⟨hkU.1, hkU.2.1, fun i j => ?_⟩⟩
    obtain ⟨x, hx, h⟩ := hkU.2.2 i j
    exact ⟨x, hle hx, h⟩
  have key : ∀ n, (n ≠ 0 → ∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', v' = D'.q i' n) → ∀ (χ : Arith D) φ φ',
      ToralFormBaseChangeSetting n χ φ φ' → HasLevelFixedVector (D'.lv _ hnn) φ' := by
    intro n hR χ φ φ' hSit
    have hbc := hSit.2.2.2
    have htor := hSit.2.2.1
    refine (hI.lev B (D'.lv _ hnn) φ' ⟨hbc.2.1, hbc.2.2.2.1⟩ hN (fun w' => ?_)).2 ?_
    · have := ArtinGaloisProofs.F8T_form.tcK D
      have hK := ArtinGaloisProofs.F8T_form.reach_le L.reach
      exact ((hT B D.K D'.K D.N (by have := B.h7; show 0 < B.p; omega) L.reach φ φ' hbc).2.2.1 hK w'
        (AutomorphicTensorProduct.und hK w') (ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow hK w') (htor _)).1
    intro ar ε r hL w' hw' V' U' hV' hU' u' j hu hd
    obtain ⟨x, hx, hxu⟩ := hu
    change (x : 𝓞 D'.F) ∈ D'.nn * D.nn.map (ArtinGaloisProofs.F8f_lev.io L.hF) at hx
    have hm := hle2 hx
    have hb := ArtinGaloisProofs.F8f_lev.bound (x := x) D' L.hF D.nn w'
    have hb' := hb hm
    obtain ⟨y, hy, hyx⟩ := hb'
    exact (ArtinGaloisProofs.F8f_lev.sum_iff hU' u').1
      (ArtinGaloisProofs.F8f_lev.triv L hI hT n hR hOK.1 hSit hL w' hw' V' hV' u' y hy (hxu.trans hyx) hd) j
  refine Filter.eventually_sup.2 ⟨?_, Filter.eventually_pure.2 (key 0 fun h => absurd rfl h)⟩
  filter_upwards [L.hR] with n hn
  exact key n fun _ i v' h => (hn.2.1 i v' h).imp fun _ e => e.2
