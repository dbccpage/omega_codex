import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.NormsInCompletionTowers
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8f_ord
open ArtinGalois.Fam ArtinGalois.Fam.F8T_form ArtinGalois.Fam.F8f_ord
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.F13_zero (cval)

variable {B : Base}

theorem fs_const {α : Type} (c : ℤ) : ∑ᶠ _ : α, c = (Nat.card α : ℤ) * c := by
  rcases finite_or_infinite α with h | h
  · haveI := Fintype.ofFinite α
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, zero_mul]
    by_cases hc : c = 0
    · simp [hc]
    · refine finsum_of_infinite_support ?_
      rw [Function.support_const hc]
      exact Set.infinite_univ

theorem a_last {D : Datum B} (χ : Arith D) (hm : ∀ τ, χ.m τ = 0) (τ : D.F →+* Ql B.p) :
    (lamOf χ).a τ (lastIndex₂ D) = (B.κ : ℤ) * ((B.b : ℤ) - ((B.p - 1 : ℕ) : ℤ)) := by
  simp only [RegularWeightTuple.a, lamOf, basic, hm, Nat.cast_zero, ite_self, add_zero, lastIndex₂]
  ring

theorem aboveResiduePrime_iff_placeBelow {D D' : Datum B} (hK : D.K ≤ D'.K) (w' : RamanujanSelberg.Pl D'.K) : D'.AbP w' ↔ D.AbP (AutomorphicTensorProduct.und hK w') := by
  unfold Datum.AbP
  have e1 : ∀ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w' e ↔ PlaceLiesAbove (AutomorphicTensorProduct.und hK w') e := fun e => by
    rw [ov_iff_eq_und D'.hEK, ov_iff_eq_und D.hEK, ← und_trans₂ D.hEK hK]
  simp only [e1]

theorem main (hC : EmbCount) : BaseChangeOrdinary := by
  intro B D D' L hS0 hOK hyp227 hI hS hT
  refine Filter.Eventually.of_forall fun n => ?_
  intro χ φ φ' χ' hSit hSourceGaloisDataForLargePrimes v' w' hw'
  obtain ⟨hfin, hF, htor, hbc⟩ := hSit
  have hK : D.K ≤ D'.K := ArtinGaloisProofs.F8R_T.hK L
  haveI := ArtinGaloisProofs.F8T_form.tcK D
  have hLLC : LocalCorrespondence.LLC := hI.llc
  have hww : PlaceLiesAbove w' (AutomorphicTensorProduct.und hK w') := ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow hK w'
  obtain ⟨v, hvP, hv'v⟩ := (L.hP v'.1).1 v'.2
  have hwv : PlaceLiesAbove (AutomorphicTensorProduct.und hK w') v := liesOver_under_of_liesOver L.hF D'.hFK hK hw' hv'v
  have hOrd := hF.2.2.2.2.2.1 ⟨v, hvP⟩ (AutomorphicTensorProduct.und hK w') hwv
  have hm : ∀ τ, χ.m τ = 0 := ArtinGaloisProofs.F8T_form.m_zero hS χ hfin
  have hm' : ∀ τ, χ'.m τ = 0 := hSourceGaloisDataForLargePrimes.2
  intro a ε r hL V0 V1' hV0 hAb hNAb
  obtain ⟨e, he⟩ := ArtinGaloisProofs.F8R_T.ext_exists hK _ w' hww
  have hex : ∀ g' : (lf w').W, ∃ g, e.Im g' g := fun g' => (ArtinGaloisProofs.F8R_T.local_data_consistent.2.1 _ _ e g').exists
  have hn0 : 0 < D.N := ArtinGaloisProofs.F8T_form.n_pos B
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hF.1, hbc.2.2.1⟩
  have hCu' : IsAlmostSphericalCuspForm φ' := ⟨hbc.2.1, hbc.2.2.2.1⟩
  obtain ⟨V, hV⟩ := ((hI.smo D.K D.N φ hn0 hCu).1 a ε r hL (AutomorphicTensorProduct.und hK w')).1
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex e V
  have hRpar : ArtinGalois.Aut.HasFiniteLocalParameter r w' φ' R :=
    ((hT B D.K D'.K D.N hn0 L.reach φ φ' hbc).2.2.1 hK w' _ hww (htor _)).2 a ε r hL e V R he hV hR
  have hiso : V0.Iso R := ((hI.smo D'.K D'.N φ' hn0 hCu').1 a ε r hL w').2.1 V0 R hV0 hRpar
  obtain ⟨U0, hU0⟩ := htor _ a ε r hL V hV
  have hVN : V.N = 0 := sum_N hU0
  obtain ⟨V1, hV1⟩ : ∃ V1 : WD (lf (AutomorphicTensorProduct.und hK w')) D.N,
      (D.AbP (AutomorphicTensorProduct.und hK w') → V1 = V) ∧ (¬ D.AbP (AutomorphicTensorProduct.und hK w') → V.IsDual V1) := by
    by_cases hb : D.AbP (AutomorphicTensorProduct.und hK w')
    · exact ⟨V, fun _ => rfl, fun h => absurd hb h⟩
    · obtain ⟨V1, h1⟩ := ArtinGaloisProofs.F13_zero.ex_dual hVN
      exact ⟨V1, fun h => absurd h hb, fun _ => h1⟩
  obtain ⟨U, hUs, hUunr, hUneb, hUval⟩ := hOrd a ε r hL V V1 hV hV1.1 hV1.2
  have hAbP := aboveResiduePrime_iff_placeBelow hK w'
  obtain ⟨U', hU's, hU'c⟩ := transport hex (D'.AbP w') hR hiso
    ⟨fun h => hV1.1 (hAbP.1 h), fun h => hV1.2 fun h' => h (hAbP.2 h')⟩ ⟨hAb, hNAb⟩ hUs
  obtain ⟨e0, he0⟩ := ArtinGaloisProofs.F8R_T.ext_exists D.hFK v _ hwv
  have hker : ∀ g, a (lf (AutomorphicTensorProduct.und hK w')) g = 1 → cval (U (lastIndex₂ D)) g = 1 := by
    intro g hg
    have h1 := hUneb e0 he0 1 1 (by simp [LocalCorrespondence.Ext.nm]) g hg
    show (U (lastIndex₂ D)).ρ g 0 0 = 1
    rw [h1, map_one, Units.val_one, map_one]
  refine ⟨U', hU's, ?_, ?_, ?_⟩
  · intro i hi
    refine ArtinGaloisProofs.F13_zero.unr_of (n1_zero _) fun g' hg' => ?_
    obtain ⟨g, hg⟩ := hex g'
    have hdeg := ArtinGaloisProofs.DegreeOneTowerBaseChange.im_deg0 hLLC e hg hg'
    apply rho_eq_one_of_characterValue_eq_one
    rw [hU'c i g' g hg]
    show (U i).ρ g 0 0 = 1
    rw [ArtinGaloisProofs.F13_zero.rho_one (hUunr i hi) hdeg]
    rfl
  · intro e' he' x' u' hu' g' hg'
    obtain ⟨g, hg⟩ := hex g'
    obtain ⟨ev, hev⟩ := ArtinGaloisProofs.F8R_T.ext_exists L.hF v v'.1 hv'v
    obtain ⟨x, hx⟩ := exists_unit_eq_norm_unit ev x'
    have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ e).1 g' g hg
    have h0 : ∀ c : D.F, e0.f (algebraMap D.F (lf v).K c) =
        algebraMap D.K (lf (AutomorphicTensorProduct.und hK w')).K (IntermediateField.inclusion D.hFK c) := he0
    have h1 : ∀ c : D.K, e.f (algebraMap D.K (lf (AutomorphicTensorProduct.und hK w')).K c) =
        algebraMap D'.K (lf w').K (IntermediateField.inclusion hK c) := he
    have h2 : ∀ c : D.F, ev.f (algebraMap D.F (lf v).K c) =
        algebraMap D'.F (lf v'.1).K (IntermediateField.inclusion L.hF c) := hev
    have h3 : ∀ c : D'.F, e'.f (algebraMap D'.F (lf v'.1).K c) =
        algebraMap D'.K (lf w').K (IntermediateField.inclusion D'.hFK c) := he'
    have hcomp : e.f.comp e0.f = e'.f.comp ev.f :=
      hom_ext_dense v _ _ (e.cont.comp e0.cont) (e'.cont.comp ev.cont) fun c => by
        simp only [RingHom.comp_apply]
        rw [h0, h1, h2, h3]
        rfl
    have hN : e0.nm ((a (lf (AutomorphicTensorProduct.und hK w')) g : (lf (AutomorphicTensorProduct.und hK w')).Kˣ) : (lf (AutomorphicTensorProduct.und hK w')).K) =
        ((x : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) := by
      rw [hnat, hg', localNorm_comp, hcomp, ← localNorm_comp, hu', hx]
    have key := hUneb e0 he0 x _ hN g rfl
    have hνW := L.νW v' ⟨v, hvP⟩ ev hev x' x hx.symm
    have hp := hSourceGaloisDataForLargePrimes.1 (QuotientGroup.mk (atv v' x'), 1)
    rw [hνW] at hp
    have q1 := χ'.eq v' x'
    have q2 := χ.eq ⟨v, hvP⟩ x
    simp only [hm, hm', Nat.cast_zero, neg_zero, zpow_zero, finprod_one, mul_one] at q1 q2
    simp only [map_one, Units.val_one, mul_one] at hp
    have hχ : ((χ.χ ⟨v, hvP⟩ x : (Ql B.p)ˣ) : Ql B.p) = χ'.χ v' x' := by rw [← q1, ← q2]; exact hp.symm
    show cval (U' (lastIndex₂ D)) g' = _
    rw [hU'c _ g' g hg]
    show (U (lastIndex₂ D)).ρ g 0 0 = _
    rw [key, hχ]
  · intro x0 z hx0 hz
    obtain ⟨g', hg'⟩ := (hL.1 (lf w')).1 x0
    obtain ⟨g, hg⟩ := hex g'
    have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ e).1 g' g hg
    have hpK : (B.p : (lf (AutomorphicTensorProduct.und hK w')).K) ≠ 0 := by
      rw [← map_natCast (algebraMap D.K (lf (AutomorphicTensorProduct.und hK w')).K)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn0.ne')
    obtain ⟨g0, hg0⟩ := (hL.1 (lf (AutomorphicTensorProduct.und hK w'))).1 (Units.mk0 _ hpK)
    have exists_place_above₆ : a (lf (AutomorphicTensorProduct.und hK w')) g = a (lf (AutomorphicTensorProduct.und hK w')) (g0 ^ e.deg) := by
      apply Units.ext
      rw [hnat, hg', hx0, map_pow, hg0, Units.val_pow_eq_pow_val, Units.val_mk0, localNorm_natCast]
    have hz' : z = cval (U (lastIndex₂ D)) g0 ^ e.deg := by
      rw [← hz g' hg']
      show cval (U' (lastIndex₂ D)) g' = _
      rw [hU'c _ g' g hg, cval_eq_of_artin_eq a hker exists_place_above₆, map_pow]
    have hval0 := hUval (Units.mk0 _ hpK) (cval (U (lastIndex₂ D)) g0) rfl
      (fun g1 hg1 => cval_eq_of_artin_eq a hker (hg1.trans hg0.symm))
    have hcnt := hC hLLC B.p D.K D'.K hK _ w' e hww he
    rw [hz', map_pow, norm_pow, hval0]
    simp only [a_last χ hm, a_last χ' hm', fs_const]
    rw [hcnt, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring

end ArtinGaloisProofs.F8f_ord

theorem ArtinGalois.Fam.F8f_ord.n_join_holds : ArtinGalois.Fam.F8f_ord.N_join := by
  unfold ArtinGalois.Fam.F8f_ord.N_join
  exact ArtinGaloisProofs.F8f_ord.main
