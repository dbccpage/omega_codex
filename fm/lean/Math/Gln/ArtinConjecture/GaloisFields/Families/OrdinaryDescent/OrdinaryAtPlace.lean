import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.Nebentypus
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.EmbeddingCount
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceOrdinarity
open ArtinGalois.Fam ArtinGalois.Fam.CyclicDescentOldform
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ql)
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.F13_zero (cval)

theorem eq_map_of_norm_eq_of_deg_eq_one {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) {c : y.K} {z : x.K} (h : e.nm c = z) : c = e.f z := by
  obtain ⟨t, rfl⟩ := ArtinGaloisProofs.DescentAtP.ext_surj e hd c
  have e1 : e.nm (e.f t) = t := by
    letI := e.f.toAlgebra
    have hf : Module.finrank x.K y.K = 1 := hd
    show Algebra.norm x.K (algebraMap x.K y.K t) = t
    rw [Algebra.norm_algebraMap, hf, pow_one]
  rw [← h, e1]

theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : V.Iso V :=
  ⟨1, by simp, fun _ => by simp⟩

theorem basic_last {B : Base} (D : Datum B) (τ : D.F →+* Ql B.p) :
    (basic D).a τ (lastIndex₂ D) = (B.κ : ℤ) * ((B.b : ℤ) - ((B.p - 1 : ℕ) : ℤ)) := by
  simp only [RegularWeightTuple.a, basic, lastIndex₂]
  ring

variable [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ}

theorem ord_at (hI : AutomorphicInputs) (hTow : BaseChangeTowerProperties) (Y : Cyc A A' f) (hspl : Y.Spl) (χ' : Arith D') (hm : ∀ τ, χ'.m τ = 0)
    (φ' : RamanujanSelberg.G D'.K D'.N → ℂ) (hOrd' : ∀ (v : D'.P) (w : RamanujanSelberg.Pl D'.K), PlaceLiesAbove w v.1 → Ord (lamOf χ') v.1 (χ'.χ v) w φ')
    (φ : RamanujanSelberg.G D.K D.N → ℂ) (hbc : IsCuspidalBaseChange₃ φ φ') (htor : ∀ w, Toral w φ) (hd : ∀ v, (eF Y.L v).deg = 1)
    (v : D.P) (w : RamanujanSelberg.Pl D.K) (hw : PlaceLiesAbove w v.1) : Ord (basic D) v.1 (atP (mu Y.L hd χ') v) w φ := by
  have hK : D.K ≤ D'.K := Y.cK.1
  haveI := ArtinGaloisProofs.F8T_form.tcK D
  have hLLC : LocalCorrespondence.LLC := hI.llc
  have hn0 : 0 < D.N := ArtinGaloisProofs.F8T_form.n_pos B
  obtain ⟨w', hw'w, hw'v'⟩ := exists_top Y hspl v.2 (ov_sel Y.L v) hw
  obtain ⟨eK, heK⟩ := ArtinGaloisProofs.F8R_T.ext_exists hK w w' hw'w
  have hdK : eK.deg = 1 := deg_one hK hw'w (decomposition_inf_gal_le_of_over_split Y hspl v.2 hw) eK heK
  have hT3 := (hTow B D.K D'.K D.N hn0 Y.L.reach φ φ' hbc).2.2.1 hK w' w hw'w (htor w)
  intro a ε r hL V V1 hV hAb hNAb
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex eK V
  have hRpar : ArtinGalois.Aut.HasFiniteLocalParameter r w' φ' R := hT3.2 a ε r hL eK V R heK hV hR
  obtain ⟨U0, hU0⟩ := hT3.1 a ε r hL R hRpar
  have hRN : R.N = 0 := ArtinGaloisProofs.F8f_ord.sum_N hU0
  have hAbP : D'.AbP w' ↔ D.AbP w := by
    rw [ArtinGaloisProofs.F8f_ord.aboveResiduePrime_iff_placeBelow hK w', ← ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver hK hw'w]
  obtain ⟨R1, hR1⟩ : ∃ R1 : WD (lf w') D'.N, (D'.AbP w' → R1 = R) ∧ (¬ D'.AbP w' → R.IsDual R1) := by
    by_cases hb : D'.AbP w'
    · exact ⟨R, fun _ => rfl, fun h => absurd hb h⟩
    · obtain ⟨R1, h1⟩ := ArtinGaloisProofs.F13_zero.ex_dual hRN
      exact ⟨R1, fun h => absurd h hb, fun _ => h1⟩
  obtain ⟨U', hU's, hU'unr, hU'neb, hU'val⟩ := hOrd' (sel Y.L v) w' hw'v' a ε r hL R R1 hRpar hR1.1 hR1.2
  let eI := ArtinGaloisProofs.DescentAtP.extInv eK hdK
  have hex : ∀ g : (lf w).W, ∃ g' : (lf w').W, eI.Im g g' := fun g => (ArtinGaloisProofs.F8R_T.local_data_consistent.2.1 _ _ eI g).exists
  obtain ⟨U, hUs, hUc⟩ := ArtinGaloisProofs.F8f_ord.transport (e := eI) hex (D.AbP w) (ArtinGaloisProofs.DescentAtP.isRes_inv eK hdK hR)
    (iso_refl V) ⟨fun h => hR1.1 (hAbP.2 h), fun h => hR1.2 fun h' => h (hAbP.1 h')⟩ ⟨hAb, hNAb⟩ hU's
  obtain ⟨e'', he''⟩ := ArtinGaloisProofs.F8R_T.ext_exists D'.hFK (sel Y.L v).1 w' hw'v'
  have hker' : ∀ g1, a (lf w') g1 = 1 → cval (U' (lastIndex₂ D')) g1 = 1 := by
    intro g1 hg1
    have h1 := hU'neb e'' he'' 1 1 (by simp [LocalCorrespondence.Ext.nm]) g1 hg1
    show (U' (lastIndex₂ D')).ρ g1 0 0 = 1
    rw [h1, map_one, Units.val_one, map_one]
  refine ⟨U, hUs, ?_, ?_, ?_⟩
  · intro i hi
    refine ArtinGaloisProofs.F13_zero.unr_of (ArtinGaloisProofs.F8f_ord.n1_zero _) fun g hg => ?_
    obtain ⟨g', hg'⟩ := hex g
    have hdeg := ArtinGaloisProofs.DegreeOneTowerBaseChange.im_deg0 hLLC eI hg' hg
    apply ArtinGaloisProofs.F8f_ord.rho_eq_one_of_characterValue_eq_one
    rw [hUc i g g' hg']
    show (U' i).ρ g' 0 0 = 1
    rw [ArtinGaloisProofs.F13_zero.rho_one (hU'unr i hi) hdeg]
    rfl
  · intro e he x u hu g hg
    obtain ⟨g', hg'⟩ := hex g
    have himK : eK.Im g' g := ArtinGaloisProofs.DescentAtP.im_of_inv eK hdK hg'
    have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ eK).1 g' g himK
    have h0 : ∀ c : D.F, e.f (algebraMap D.F (lf v.1).K c) =
        algebraMap D.K (lf w).K (IntermediateField.inclusion D.hFK c) := he
    have h1 : ∀ c : D.K, eK.f (algebraMap D.K (lf w).K c) =
        algebraMap D'.K (lf w').K (IntermediateField.inclusion hK c) := heK
    have h2 : ∀ c : D.F, (eF Y.L v).f (algebraMap D.F (lf v.1).K c) =
        algebraMap D'.F (lf (sel Y.L v).1).K (IntermediateField.inclusion Y.L.hF c) := eOv_eF Y.L v
    have h3 : ∀ c : D'.F, e''.f (algebraMap D'.F (lf (sel Y.L v).1).K c) =
        algebraMap D'.K (lf w').K (IntermediateField.inclusion D'.hFK c) := he''
    have hcomp : eK.f.comp e.f = e''.f.comp (eF Y.L v).f :=
      ArtinGaloisProofs.F8f_ord.hom_ext_dense v.1 _ _ (eK.cont.comp e.cont) (e''.cont.comp (eF Y.L v).cont) fun c => by
        simp only [RingHom.comp_apply]
        rw [h0, h1, h2, h3]
        rfl
    have hN : (eF Y.L v).nm (e''.nm ((a (lf w') g' : (lf w').Kˣ) : (lf w').K)) =
        ((x : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) := by
      rw [ArtinGaloisProofs.F8f_ord.localNorm_comp, ← hcomp, ← ArtinGaloisProofs.F8f_ord.localNorm_comp, ← hnat, hg, hu]
    have hx' : e''.nm ((a (lf w') g' : (lf w').Kˣ) : (lf w').K) =
        ((iU (eF Y.L v) (hd v) x : ((sel Y.L v).1.adicCompletionIntegers D'.F)ˣ) :
          (sel Y.L v).1.adicCompletionIntegers D'.F) := eq_map_of_norm_eq_of_deg_eq_one _ (hd v) hN
    have key := hU'neb e'' he'' _ _ hx' g' rfl
    show cval (U (lastIndex₂ D)) g = _
    rw [hUc _ g g' hg', atP_mu_eq_character Y.L hd χ' hm v x]
    exact key
  · intro x0 z hx0 hz
    have hpK : (B.p : (lf w').K) ≠ 0 := by
      rw [← map_natCast (algebraMap D'.K (lf w').K)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn0.ne')
    obtain ⟨g', hg'⟩ := (hL.1 (lf w')).1 (Units.mk0 _ hpK)
    obtain ⟨g, hg⟩ := (ArtinGaloisProofs.F8R_T.local_data_consistent.2.1 _ _ eK g').exists
    have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ eK).1 g' g hg
    have hag : a (lf w) g = x0 := by
      apply Units.ext
      rw [hnat, hg', Units.val_mk0, ArtinGaloisProofs.F8f_ord.localNorm_natCast, hdK, pow_one, hx0]
    have hz' : z = cval (U' (lastIndex₂ D')) g' := by
      rw [← hz g hag]
      show cval (U (lastIndex₂ D)) g = _
      rw [hUc _ g g' (ArtinGaloisProofs.DescentAtP.extInv_im eK hdK hg)]
      rfl
    have hval := hU'val (Units.mk0 _ hpK) (cval (U' (lastIndex₂ D')) g') rfl
      (fun g1 hg1 => ArtinGaloisProofs.F8f_ord.cval_eq_of_artin_eq a hker' (hg1.trans hg'.symm))
    have hcnt := ArtinGalois.Fam.F8f_ord.embCount_holds hLLC B.p D.K D'.K hK w w' eK hw'w heK
    rw [hz', hval]
    simp only [ArtinGaloisProofs.F8f_ord.a_last χ' hm, basic_last, ArtinGaloisProofs.F8f_ord.fs_const]
    rw [hcnt, hdK, one_mul]

end ArtinGaloisProofs.SplitPlaceOrdinarity
