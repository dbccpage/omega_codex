import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.SplitStepStatement
import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.EmbeddingSums
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.NormsInCompletionTowers
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.BlocksAtLimitPrime
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)
open ArtinGaloisProofs.F13_zero (cval)

theorem ArtinGalois.Fam.DescendedForm.ordDown1_holds : ArtinGalois.Fam.DescendedForm.OrdDown1 := by
  unfold ArtinGalois.Fam.DescendedForm.OrdDown1
  intro _ hI hT B D K1 K2 _ _ h1 h12 h2 l _ hc χ φ Φ hbc v w _ hdec htor hOrd a ε r hL V V' hV hAb hNAb
  haveI : IsTotallyComplex K1 := ArtinGaloisProofs.F13_zero.isTotallyComplex_of_le (D.sub K1 h1 (h12.trans h2)).hEK
  have hLLC : LocalCorrespondence.LLC := hI.llc
  have hS : LocalCorrespondence.LocalDataNonempty := hLLC.2.1
  obtain ⟨P, hP, hPw⟩ := ArtinGaloisProofs.F13_zero.lies_ex w
  haveI := hP
  obtain ⟨w2, hPw2⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le h12 w P hP hPw
  have hov : PlaceLiesAbove w2 w := ⟨P, hP, hPw2, hPw⟩
  have hD : DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2 := hdec P ⟨hP, hPw⟩
  obtain ⟨-, ⟨e, he⟩, -⟩ := ArtinGaloisProofs.F13_zero.deg_one h12 P hPw2 hPw hD
  obtain ⟨hd, -, hvK⟩ := ArtinGaloisProofs.F8f_blk.deg1 h12 P hPw2 hPw hD e he
  have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ e).1
  have hdeg : ∀ g2 g, e.Im g2 g → LocalCorrespondence.LF.deg g2 = LocalCorrespondence.LF.deg g := fun g2 g hg => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v ((a (lf w) g : (lf w).Kˣ) : (lf w).K) = WithZero.exp m :=
      ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))).symm⟩
    rw [ArtinGaloisProofs.F13_zero.deg_of_val hL.1 rfl hm]
    refine ArtinGaloisProofs.F13_zero.deg_of_val hL.1 rfl ?_
    rw [← hm, hnat g2 g hg, ← hvK, ArtinGaloisProofs.F8f_blk.embedding_localNorm_of_deg_one e hd]
  have hreach : Reach K1 K2 := Relation.ReflTransGen.single ⟨l, hc⟩
  have hap := (hT B K1 K2 D.N (ArtinGaloisProofs.F13_zero.n_pos B D) hreach φ Φ hbc).2.2.1 h12 w2 w hov htor
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex e V
  have hRpar : ArtinGalois.Aut.HasFiniteLocalParameter r w2 Φ R := hap.2 a ε r hL e V R he hV hR
  obtain ⟨U0, hU0⟩ := hap.1 a ε r hL R hRpar
  have hRN : R.N = 0 := ArtinGaloisProofs.F8f_ord.sum_N hU0
  have hAbP : (D.sub K2 (h1.trans h12) h2).AbP w2 ↔ (D.sub K1 h1 (h12.trans h2)).AbP w := by
    unfold Datum.AbP
    have hE1 := (D.sub K1 h1 (h12.trans h2)).hEK
    have hE2 := (D.sub K2 (h1.trans h12) h2).hEK
    have key : ∀ u : RamanujanSelberg.Pl B.E, PlaceLiesAbove w2 u ↔ PlaceLiesAbove w u := fun u =>
      ⟨fun h => ⟨P, hP, hPw, ArtinGaloisProofs.F13_zero.under_eq_of_over hE2 h P hP hPw2⟩,
        fun h => ⟨P, hP, hPw2, ArtinGaloisProofs.F13_zero.under_eq_of_over hE1 h P hP hPw⟩⟩
    simp only [key]
  obtain ⟨R', hR'⟩ : ∃ R' : LocalCorrespondence.WD (lf w2) D.N, ((D.sub K1 h1 (h12.trans h2)).AbP w → R' = R) ∧
      (¬ (D.sub K1 h1 (h12.trans h2)).AbP w → R.IsDual R') := by
    by_cases hb : (D.sub K1 h1 (h12.trans h2)).AbP w
    · exact ⟨R, fun _ => rfl, fun h => absurd hb h⟩
    · obtain ⟨R1, hR1⟩ := ArtinGaloisProofs.F13_zero.ex_dual hRN
      exact ⟨R1, fun h => absurd h hb, fun _ => hR1⟩
  obtain ⟨U2, hU2s, hyp314, hyp313, hyp315⟩ := hOrd w2 hov a ε r hL R R' hRpar
    (fun h => hR'.1 (hAbP.1 h)) (fun h => hR'.2 fun h' => h (hAbP.2 h'))
  have hex : ∀ g : (lf w).W, ∃ g2, (ArtinGaloisProofs.DescentAtP.extInv e hd).Im g g2 := fun g =>
    (hS.2.1 _ _ (ArtinGaloisProofs.DescentAtP.extInv e hd) g).exists
  obtain ⟨U, hUs, hUc⟩ := ArtinGaloisProofs.F8f_ord.transport hex ((D.sub K1 h1 (h12.trans h2)).AbP w)
    (ArtinGaloisProofs.DescentAtP.isRes_inv e hd hR) (⟨1, by simp, fun _ => by simp⟩ : V.Iso V) hR' ⟨hAb, hNAb⟩ hU2s
  refine ⟨U, hUs, ?_, ?_, ?_⟩
  · intro i hi
    refine ArtinGaloisProofs.F13_zero.unr_of (ArtinGaloisProofs.F8f_ord.n1_zero _) fun g hg => ?_
    obtain ⟨g2, hg2⟩ := hex g
    have hdg : LocalCorrespondence.LF.deg g2 = 0 := (hdeg g2 g (ArtinGaloisProofs.DescentAtP.im_of_inv e hd hg2)).trans hg
    apply ArtinGaloisProofs.F8f_ord.rho_eq_one_of_characterValue_eq_one
    rw [hUc i g g2 hg2]
    show (U2 i).ρ g2 0 0 = 1
    rw [ArtinGaloisProofs.F13_zero.rho_one (hyp314 i hi) hdg]
    rfl
  · intro e1 he1 x u hu g hg
    obtain ⟨g2, hg2⟩ := hex g
    have hi := ArtinGaloisProofs.DescentAtP.im_of_inv e hd hg2
    have he' : ∀ c : K1, e.f (algebraMap K1 (lf w).K c) =
        algebraMap K2 (lf w2).K (IntermediateField.inclusion h12 c) := he
    have he1' : ∀ c : D.F, e1.f (algebraMap D.F (lf v.1).K c) =
        algebraMap K1 (lf w).K (IntermediateField.inclusion (D.sub K1 h1 (h12.trans h2)).hFK c) := he1
    have he2 : ∀ c : D.F, (ArtinGaloisProofs.DescentAtP.extComp e1 e).f (algebraMap D.F (lf v.1).K c) =
        algebraMap K2 (lf w2).K (IntermediateField.inclusion (D.sub K2 (h1.trans h12) h2).hFK c) := by
      intro c
      show e.f (e1.f _) = _
      rw [he1' c]
      exact he' _
    have hnm : (ArtinGaloisProofs.DescentAtP.extComp e1 e).nm ((a (lf w2) g2 : (lf w2).Kˣ) : (lf w2).K) =
        ((x : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) := by
      have h3 : (ArtinGaloisProofs.DescentAtP.extComp e1 e).nm ((a (lf w2) g2 : (lf w2).Kˣ) : (lf w2).K) =
          e1.nm (e.nm ((a (lf w2) g2 : (lf w2).Kˣ) : (lf w2).K)) :=
        (ArtinGaloisProofs.F8f_ord.localNorm_comp e1 e _).symm
      rw [h3, ← hnat g2 g hi, hg, hu]
    have key := hyp313 (ArtinGaloisProofs.DescentAtP.extComp e1 e) he2 x _ hnm g2 rfl
    show cval (U _) g = _
    rw [hUc _ g g2 hg2]
    exact key
  · intro x0 z hx0 hz
    let x2 : (lf w2).Kˣ := Units.map e.f.toMonoidHom x0
    have hx2 : (x2 : (lf w2).K) = (B.p : (lf w2).K) := by
      show e.f x0 = _
      rw [hx0, map_natCast]
    have hz2 : ChV (D := D.sub K2 (h1.trans h12) h2) a (U2 (lastIndex₂ _)) x2 z := by
      intro g2 hg2
      obtain ⟨g, hg⟩ := (hS.2.1 _ _ e g2).exists
      have ha : a (lf w) g = x0 := by
        apply Units.ext
        rw [hnat g2 g hg, hg2]
        show e.nm (e.f x0) = x0
        apply e.f.injective
        rw [ArtinGaloisProofs.F8f_blk.embedding_localNorm_of_deg_one e hd]
      rw [← hz g ha]
      exact (hUc _ g g2 (ArtinGaloisProofs.DescentAtP.extInv_im e hd hg)).symm
    rw [hyp315 x2 z hx2 hz2]
    congr 1
    have hrs : ∀ ι : K2 →+* Ql B.p, rs (D.sub K2 (h1.trans h12) h2).hFK ι =
        rs (D.sub K1 h1 (h12.trans h2)).hFK (rs h12 ι) := fun ι => RingHom.ext fun _ => rfl
    simp only [hrs]
    exact ArtinGaloisProofs.SplitStepOrdinaryDescent.fs_eq h12 e he hd
      (fun τ => (lamOf (ArtinGalois.Fam.DescendedFormExistence.arithCharTransfer D K1 K2 h1 h12 h2 χ)).a (rs (D.sub K1 h1 (h12.trans h2)).hFK τ) (lastIndex₂ _))
