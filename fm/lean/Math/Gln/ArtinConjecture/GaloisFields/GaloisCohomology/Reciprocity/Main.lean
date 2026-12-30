import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Reciprocity.LocalOrthogonality
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinGaloisProofs.TamePoitouTateOrthogonality

namespace ArtinGaloisProofs.AuxiliaryPrimeReciprocity
theorem out_off {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {ι κ : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι} (hQ : Q.Ok p m F)
    (vp : κ → QPlace) (hv : ArtinGalois.Newton.NumberFieldLevel p (Gal F) (Sum.elim vp (chosenPlace hQ))) {j : GQ}
    (hj : j ∈ InertiaOutsidePlaces (Gal F) (Sum.elim vp (chosenPlace hQ))) :
    ∃ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal ∧ ¬ Q.S p F P ∧ j ∈ Ine P ⊓ Gal F := by
  obtain ⟨hjU, w, hw, hI⟩ := hj
  refine ⟨w.ideal, w.isMaximal, ?_, ⟨hI, hjU⟩⟩
  rintro (h | ⟨i, g, hg, e⟩)
  · obtain ⟨i, g, hg, e⟩ := hv.over_p w (QPlace.char_eq_of_mem (Fact.out) h)
    exact hw i g hg e
  · exact hw (.inr i) g hg (QPlace.ext e.symm)
end ArtinGaloisProofs.AuxiliaryPrimeReciprocity

theorem ArtinGalois.Sel.s_rec_holds : ArtinGalois.Sel.S_rec := by
  unfold ArtinGalois.Sel.S_rec ArtinGalois.Sel.AuxiliaryPlaceReciprocity
  intro hI p _ m F X _ a V Q E y hM hR hQ hE hy hyc hz x hx
  classical
  obtain ⟨hfin, hp2, hF, hX, ha1, hmul, hac⟩ := hM
  have := hfin
  obtain ⟨inv, hsys, hglob⟩ := hI p hp2
  have hU : IsOpen ((Gal F : Subgroup GQ) : Set GQ) := isOpen_gal hF
  obtain ⟨κ, _, vp, hvc, hvi, hvo, hvV⟩ := exists_reps p F hF V hR.1
  have hv := isLevel_sumElim hF hQ vp hvc hvi hvo (chosenPlace hQ) (fun _ => rfl)
  have gd := hglob (Gal F) (κ ⊕ Unit) (Sum.elim vp (chosenPlace hQ)) hv
  have d := isDual (m := m) hF hX ha1 hmul hac
  have hy' := ArtinGaloisProofs.AuxiliaryPrimeReciprocity.y_z1 hF hy hyc
  have hy1 : ArtinGalois.Sel.cut (Gal F) y 1 = 0 := ArtinGaloisProofs.AuxiliaryPrimeReciprocity.cyc_one hy'.2 (twistedDualAction_one ha1)
  have hyI : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (p : CharactersWithLocalConditions.Zb) ∉ P → ∀ j ∈ Ine P ⊓ Gal F,
      ArtinGalois.Sel.cut (Gal F) y j = 0 := by
    intro P hP hp j hj
    rw [← hy1]
    simp only [ArtinGalois.Sel.cut, if_pos (Subgroup.mem_inf.1 hj).2, if_pos (one_mem (Gal F))]
    exact ArtinGaloisProofs.AuxiliaryPrimeReciprocity.cochain_apply_inertia_eq_apply_one y hyc P hP hp j hj
  have hkV : ∀ k, (vp k).ideal ∈ V := by
    intro k
    have hpk : (p : CharactersWithLocalConditions.Zb) ∈ (vp k).ideal := by have := (vp k).char_mem; rwa [hvc k] at this
    obtain ⟨P', hP'V, g, hg, e⟩ := hR.2 _ (vp k).isMaximal hpk
    obtain ⟨k', hk'⟩ := hvV P' hP'V
    have hgk : g • vp k = vp k' := QPlace.ext (by rw [QPlace.smul_ideal, hk', e])
    rw [hvi k k' g hg hgk, hk']
    exact hP'V
  have horth : ∀ w ∈ TameLocalCocycles (a := a) hQ () E,
      inv (Gal F) (chosenPlace hQ ()) _ (cupOneOne (pair p m X) w (ArtinGalois.Sel.cut (Gal F) y)) = 0 := by
    intro w hw
    obtain ⟨z, hzZ, hzc, hzτ, hzo⟩ := hz _ hw.2
    have hz' := ArtinGaloisProofs.AuxiliaryPrimeReciprocity.z_z1 hF hzZ hzc
    have hz1 : ArtinGalois.Sel.cut (Gal F) z 1 = 0 :=
      ArtinGaloisProofs.AuxiliaryPrimeReciprocity.cyc_one hz'.2 (fun v => by rw [ext1_of_mem (one_mem _), ha1])
    have hτF : Q.τ () ∈ Gal F := (hQ.tame ()).1.2
    have lev : IsRightInvariantTwoCochainOn (Gal F) (InertiaOutsidePlaces (Gal F) (Sum.elim vp (chosenPlace hQ)))
        (cupOneOne (pair p m X) (ArtinGalois.Sel.cut (Gal F) z) (ArtinGalois.Sel.cut (Gal F) y)) := by
      refine ArtinGaloisProofs.AuxiliaryPrimeReciprocity.cup_inflated_of_vanishing hz'.2 hy'.2 (fun j hj => hj.1) (fun j hj v => ?_) (fun j hj => ?_)
        (fun j hj => ?_)
      · obtain ⟨P, hP, hS, hjP⟩ := ArtinGaloisProofs.AuxiliaryPrimeReciprocity.out_off hQ vp hv hj
        exact twistedDualAction_eq_self_on_inertia hac ha1 P hP (fun h => hS (Or.inl h)) hjP v
      · obtain ⟨P, hP, hS, hjP⟩ := ArtinGaloisProofs.AuxiliaryPrimeReciprocity.out_off hQ vp hv hj
        rw [← hz1]
        simp only [ArtinGalois.Sel.cut, if_pos (Subgroup.mem_inf.1 hjP).2, if_pos (one_mem (Gal F))]
        exact ArtinGaloisProofs.AuxiliaryPrimeReciprocity.cochain_apply_inertia_eq_apply_one z hzc P hP hS j hjP
      · obtain ⟨P, hP, hS, hjP⟩ := ArtinGaloisProofs.AuxiliaryPrimeReciprocity.out_off hQ vp hv hj
        exact hyI P hP (fun h => hS (Or.inl h)) j hjP
    have s := gd.sum (IsTorsionKilledByPow.zmod m) (hz'.cup hy' d.equiv) lev
    have hp0 : ∀ k, inv (Gal F) (vp k) (ZMod (p ^ m))
        (cupOneOne (pair p m X) (ArtinGalois.Sel.cut (Gal F) z) (ArtinGalois.Sel.cut (Gal F) y)) = 0 := fun k =>
      ((hsys.loc _ hU (vp k)).eq_zero d.tors ((hz'.mono inf_le_right).cup (hy'.mono inf_le_right)
        (d.mono inf_le_right).equiv)).2 (ArtinGaloisProofs.AuxiliaryPrimeReciprocity.orth_bd2 (vp k) hy (hzo _ (hkV k)))
    rw [Fintype.sum_sum_type] at s
    simp only [Sum.elim_inl, Sum.elim_inr, hp0, Finset.sum_const_zero, zero_add, Fintype.sum_unique] at s
    refine ArtinGaloisProofs.AuxiliaryPrimeReciprocity.loc_q hF hX ha1 hmul hac hQ () E _ (hsys.loc _ hU _) hw hz'
      (by simp only [ArtinGalois.Sel.cut, if_pos hτF]; exact hzτ) hy' (fun j hj => ?_) s
    by_cases hjF : j ∈ Gal F
    · exact hyI (Q.P ()) (hQ.max ()).1 (hQ.max ()).2 j ⟨hj, hjF⟩
    · simp only [ArtinGalois.Sel.cut, if_neg hjF]
  have pq := perp_q hF hp2 hX ha1 hmul hac hQ () E hE (inv (Gal F) (chosenPlace hQ ())) (hsys.loc _ hU _) _ hy' horth
  have hφF : Q.φ () ∈ Gal F := (frob_D' hF hQ ()).2
  have := pq.2 x hx
  simpa only [ArtinGalois.Sel.cut, if_pos hφF] using this
