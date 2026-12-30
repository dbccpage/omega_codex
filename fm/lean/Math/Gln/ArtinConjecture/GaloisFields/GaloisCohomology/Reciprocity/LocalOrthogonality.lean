import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Reciprocity.CupProductInflation
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinGaloisProofs.TamePoitouTateOrthogonality
namespace ArtinGaloisProofs.AuxiliaryPrimeReciprocity

section cut
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {X : Type} [AddCommGroup X] {a : GQ → X →+ X}

theorem y_z1 (hF : FiniteDimensional ℚ F) {y : GQ → X →+ ZMod (p ^ m)}
    (hy : ArtinGalois.Newton.Z1d p m (Gal F) (fun g => a g) y) (hyc : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) y) :
    ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) (ArtinGalois.Sel.cut (Gal F) y) := by
  refine ⟨smooth_extendByZero_of_cochain hF y hyc, fun g hg h hh => ?_⟩
  simp only [ArtinGalois.Sel.cut, if_pos hg, if_pos hh, if_pos (mul_mem hg hh)]
  ext x
  rw [hy g hg h hh x]
  simp [twistedDualAction, ext1_of_mem (inv_mem hg)]

theorem z_z1 (hF : FiniteDimensional ℚ F) {S : Ideal CharactersWithLocalConditions.Zb → Prop} {z : GQ → X}
    (hz : ArtinGalois.Newton.Z1 (Gal F) (fun g => a g) z) (hzc : ArtinGalois.Newton.C1S F S z) :
    ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) (Gal F) (ArtinGalois.Sel.cut (Gal F) z) := by
  refine ⟨smooth_extendByZero_of_cochain hF z hzc, fun g hg h hh => ?_⟩
  simp only [ArtinGalois.Sel.cut, if_pos hg, if_pos hh, if_pos (mul_mem hg hh)]
  rw [hz g hg h hh, ext1_of_mem hg]

theorem orth_bd2 (w : QPlace) {z : GQ → X} {y : GQ → X →+ ZMod (p ^ m)}
    (hy : ArtinGalois.Newton.Z1d p m (Gal F) (fun g => a g) y) (ho : ArtinGalois.Sel.Orth p m a (loc F w.ideal) z y) :
    ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2 (tw (ratCyclotomicCharacter p) (ZMod (p ^ m))) (w.D ⊓ Gal F)
      (cupOneOne (pair p m X) (ArtinGalois.Sel.cut (Gal F) z) (ArtinGalois.Sel.cut (Gal F) y)) := by
  obtain ⟨u, ⟨N0, hN0, hf⟩, hu⟩ := ho
  obtain ⟨N, hN⟩ := exists_on (isOpen_gal hN0)
  obtain ⟨U, hUs, hU⟩ := PoitouTate₃.GreenbergWiles₃.exists_ext (H := w.D ⊓ Gal F) (J := ∅) (f := fun g => u g)
    (PoitouTate₃.GreenbergWiles₃.ev_fil.2 ⟨⟨N, fun j hj b => hf b.1 (mem_loc_iff.2 b.2) j.1 ⟨mem_loc_iff.2 j.2, hN hj⟩⟩,
      fun g hg => absurd hg (by simp)⟩)
  have e : ∀ g ∈ w.D ⊓ Gal F, U g = u g := fun g hg => congrFun hU ⟨g, hg⟩
  refine ⟨U, hUs, fun g hg h hh => ?_⟩
  have hgh := mul_mem hg hh
  have hgF : g ∈ Gal F := (Subgroup.mem_inf.1 hg).2
  have hhF : h ∈ Gal F := (Subgroup.mem_inf.1 hh).2
  have hghF : g * h ∈ Gal F := (Subgroup.mem_inf.1 hgh).2
  have k := hu g (mem_loc_iff.2 hg) h (mem_loc_iff.2 hh)
  have lhs : cupOneOne (pair p m X) (ArtinGalois.Sel.cut (Gal F) z) (ArtinGalois.Sel.cut (Gal F) y) g h = ArtinGalois.Sel.cup p m a z y g h := by
    simp only [cupOneOne, ArtinGalois.Sel.cut, if_pos hgF, if_pos hghF]
    show (y (g * h) - y g) (z g) = _
    rw [AddMonoidHom.sub_apply, hy g hgF h hhF (z g)]
    simp [ArtinGalois.Sel.cup]
  rw [lhs, k]
  show _ = tw (ratCyclotomicCharacter p) (ZMod (p ^ m)) g (U h) - U (g * h) + U g
  rw [e h hh, e _ hgh, e g hg]
  simp only [tw, ArtinGalois.Newton.d1]
  rw [pmul_zmod, ← cyclotomicModPow_eq_toZModPow]
end cut

section locq
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {X : Type} [AddCommGroup X] {a : GQ → X →+ X}
  {ι : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι}

theorem loc_q [Finite X] (hF : FiniteDimensional ℚ F) (hX : ∀ x : X, p ^ m • x = 0) (ha1 : ∀ x, a 1 x = x)
    (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x))
    (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (hQ : Q.Ok p m F) (i : ι) (E : AddSubgroup X)
    (inv : InvMap GQ) (l : LocalDuality (ratCyclotomicCharacter p) ((chosenPlace hQ i).D ⊓ Gal F) inv)
    {w z' : GQ → X} {y' : GQ → X →+ ZMod (p ^ m)} (hw : w ∈ TameLocalCocycles (a := a) hQ i E)
    (hz : ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) (Gal F) z') (hzτ : z' (Q.τ i) = w (Q.τ i))
    (hy : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) y') (hy0 : ∀ j ∈ (chosenPlace hQ i).I, y' j = 0)
    (h0 : inv _ (cupOneOne (pair p m X) z' y') = 0) : inv _ (cupOneOne (pair p m X) w y') = 0 := by
  have d := isDual (m := m) hF hX ha1 hmul hac
  have le : (chosenPlace hQ i).D ⊓ Gal F ≤ Gal F := inf_le_right
  have dD := d.mono le
  have hzD := hz.mono le
  have hyD := hy.mono le
  have hρ1 : ∀ v, ext1 (Gal F) a 1 v = v := fun v => by rw [ext1_of_mem (one_mem _), ha1]
  have hρI : ∀ g ∈ Ine (Q.P i) ⊓ Gal F, ∀ v, ext1 (Gal F) a g v = v :=
    action_trivial_on_inertia hac ha1 _ (hQ.max i).1 (hQ.max i).2
  have hu : ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) ((chosenPlace hQ i).D ⊓ Gal F) (w - z') := hw.1.sub hzD
  have hxu := unr_of_tau hF hX hQ i (ext1 (Gal F) a) hρ1 hρI
    ⟨PoitouTate₃.GreenbergWiles₃.res _ (w - z'), PoitouTate₃.GreenbergWiles₃.res_mem (J := ∅) hρ1 hu (fun j hj => absurd hj (by simp))⟩
    (by show w (Q.τ i) - z' (Q.τ i) = 0; rw [hzτ, sub_self])
  have hX' : ∀ f : X →+ ZMod (p ^ m), p ^ m • f = 0 := fun f => by ext; simp
  have hyu := PoitouTate₃.GreenbergWiles₃.res_mem (J := ((chosenPlace hQ i).I : Set GQ)) (twistedDualAction_one ha1) hyD hy0
  have m' := PoitouTate₃.GreenbergWiles₃.mod_res dD.right (triv_I' hac ha1 hQ i) hX'
  have hb1 := PoitouTate₃.GreenbergWiles₃.bd2_of_unram (F := w - z') (isOpen_gal hF) (char_ne hQ i) dD m' hxu hyu
  have hb0 := (l.eq_zero d.tors (hzD.cup hyD dD.equiv)).1 h0
  refine (l.eq_zero d.tors (hw.1.cup hyD dD.equiv)).2 ?_
  have e : w = z' + (w - z') := (add_sub_cancel z' w).symm
  rw [e, cup_add_left]
  exact hb0.add hb1
end locq

end ArtinGaloisProofs.AuxiliaryPrimeReciprocity
