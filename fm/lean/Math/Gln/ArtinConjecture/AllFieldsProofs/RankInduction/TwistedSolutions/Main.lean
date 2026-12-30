import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistedSolutions.Twist
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistedSolutions.Coordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RankOneTwistCoordinates
open ArtinAllFieldsProofs.TwoBlockLinking ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient

section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {m : ℕ} {R R' : Type} [CommRing R] [CommRing R']

theorem isSol_update_w {P : Sol F m R} (h : IsSol S P) (w : R) : IsSol S { P with w := w } :=
  { toIsLoc := { chr := h.chr, comp := h.comp, tors := h.tors }, rep := h.rep, unr := h.unr, chart := h.chart,
    η_zero := h.η_zero, frame := h.frame }

def locSol (L : Loc F m R) : Sol F m R := ⟨L, fun _ => 1, fun _ _ => 0, fun _ => 1⟩

theorem locSol_mem [IsLocalRing R] {L : Loc F m R} (h : ∀ a, L.co a ∈ maximalIdeal R) (a : SCo F m) :
    (locSol L).co a ∈ maximalIdeal R := by
  rcases a with a | ⟨g, e⟩ | ⟨v, i⟩ | ⟨v, e⟩
  · exact h a
  · cases e <;> simp [locSol, Sol.co, ElementCoordinate.val]
  · simp [locSol, Sol.co]
  · cases e <;> simp [locSol, Sol.co, ElementCoordinate.val]

theorem loc_sub_map {H : Type} [FunLike H R R'] [RingHomClass H R R'] (f : H) [IsLocalHom f] (L : Loc F m R) (c k : ℕ) :
    (L.sub c k).map f = (L.map f).sub c k :=
  congrArg Sol.toLoc (Summands₂.sub_map f (locSol L) (c := c) (k := k))

theorem loc_sub_mem [IsLocalRing R] {L : Loc F m R} (h : ∀ a, L.co a ∈ maximalIdeal R) {c k : ℕ} (hk : c + k ≤ m)
    (a : LCo F k) : (L.sub c k).co a ∈ maximalIdeal R :=
  Summands₂.sub_mem (locSol_mem h) hk (.loc a)
end

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem uL_map_comp_toLoc {B : Type} [CommRing B] [Algebra O B] {m : ℕ} (f : 𝒰 O D.K m →ₐ[O] B) :
    (uL O D.K m).map (f.comp (toLoc O D.K m)) = ((uS O D.K m).map f).toLoc := by
  rw [Sol.map_toLoc, ← map_toLoc]; rfl

theorem uL_coord_mem_maximalIdeal {m : ℕ} (a : LCo D.K m) : (uL O D.K m).co a ∈ maximalIdeal (𝕃 O D.K m) := by
  rw [uL, Rep.loc_co_of]; exact Ser.X_mem a

theorem toLoc_t {m : ℕ} (j : Fin m) : toLoc O D.K m ((uL O D.K m).t j) = (uS O D.K m).t j :=
  congrArg (fun P => P.t j) (map_toLoc (O := O) (F := D.K) (n := m))

theorem ends_edge (C : Cut n) (j : Fin n) (h : j.1 ∈ ends C.c C.k) : j.1 = C.edge := by
  obtain ⟨k, k', b, hs⟩ := C
  have := j.2
  cases b <;> simp [ends, Cut.c, Cut.edge] at h ⊢ <;> omega

theorem ends_edge' (C : Cut n) (j : Fin n) (h : j.1 ∈ ends C.c' C.k') : j.1 = C.edge := by
  obtain ⟨k, k', b, hs⟩ := C
  have := j.2
  cases b <;> simp [ends, Cut.c', Cut.edge] at h ⊢ <;> omega

omit [IsScal p O] in
theorem tIdeal_ends (C : Cut n) : tIdeal O D n (ends C.c C.k) ≤ tIdeal O D n {C.edge} :=
  Ideal.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact Ideal.subset_span ⟨j, ends_edge C j hj, rfl⟩)

omit [IsScal p O] in
theorem sols_le_twists (S : D.K.Lev) (X : Finset D.K.Prime) : sols O 0 S ≤ twists O D S X := by
  intro r hr
  simp only [sols, twists, Ser.cut, Ideal.mem_iInf] at hr ⊢
  intro B _ _ _ f _ h
  exact hr B _ _ ‹_› f ‹_› h.1


omit [IsScal p O] in
theorem mem_twists_of {S : D.K.Lev} {X : Finset D.K.Prime} (a : SCo D.K 0)
    (h : ∀ (B : Type) [CommRing B] (x : SCo D.K 0 → B), (IsSol S (Sol.of x) ∧ (Sol.of x).w = 0 ∧
      (∀ v g, (Sol.of x).δ v g 0 = 1) ∧ (∀ v g, (Sol.of x).c v g = 1) ∧ ∀ v ∈ X, ∀ g ∈ Dec v, (Sol.of x).x g = 1) → x a = 0) :
    Ser.X O a ∈ twists O D S X := by
  simp only [twists, Ser.cut, Ideal.mem_iInf, RingHom.mem_ker]
  intro B _ _ _ f _ hf
  exact h B _ hf

theorem src_le' (C : Cut n) (S : D.K.Lev) (X : Finset D.K.Prime) [IsCNL (Tgt O D n ⧸ tgtIdeal O D C S X)] :
    srcIdeal O D C S ≤ (tgtIdeal O D C S X).comap (Φ O D C) := by
  set I := tgtIdeal O D C S X with hI
  have hJ : sols O n S ⊔ tIdeal O D n {C.edge} ≤ I.comap (inS O D) := Ideal.map_le_iff_le_comap.1 le_sup_left
  have hT : twists O D S X ≤ I.comap (inQ O D n) := Ideal.map_le_iff_le_comap.1 le_sup_right
  have := IsCNL.isLocalRing (R := Tgt O D n ⧸ I)
  have ne : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have : IsLocalHom (mkₐ O I) := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk I) mk_surjective).1⟩
  set g : 𝒰 O D.K n →ₐ[O] Tgt O D n ⧸ I := (mkₐ O I).comp (inS O D) with hg
  have : IsLocalHom g := Rep.local_comp _ _
  have mk0 : ∀ x, inS O D x ∈ I → g x = 0 := fun x h => by
    rw [hg, AlgHom.comp_apply, mkₐ_eq_mk, eq_zero_iff_mem]; exact h
  set Pn := (uS O D.K n).map g with hPn
  have sPn : IsSol S Pn := (sols_le_ker g).1 fun r hr => RingHom.mem_ker.2 (mk0 r (hJ (Ideal.mem_sup_left hr)))
  have mPn : ∀ a, Pn.co a ∈ maximalIdeal _ := fun a => by rw [hPn, Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X]; exact map_max g a
  have tPn : ∀ j : Fin n, j.1 = C.edge → Pn.t j = 0 := fun j h => by
    show g ((uS O D.K n).t j) = 0
    exact mk0 _ (hJ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, h, rfl⟩)))
  have hmapCompEqSub : (uS O D.K C.k).map (g.comp (C.constituentSubMap O D.K)) = Pn.sub C.c C.k := by
    rw [show (uS O D.K C.k).map (g.comp (C.constituentSubMap O D.K)) = ((uS O D.K C.k).map (C.constituentSubMap O D.K)).map g from rfl,
      map_subMap (Summands₂.cut_le C), Summands₂.sub_map]
  have eOther : (uS O D.K C.k').map (g.comp (C.other O D.K)) = { Pn.sub C.c' C.k' with w := 0 } := by
    rw [show (uS O D.K C.k').map (g.comp (C.other O D.K)) = ((uS O D.K C.k').map (C.other O D.K)).map g from rfl,
      C.map_other]
    have e : Sol.map g { (uS O D.K n).sub C.c' C.k' with w := 0 } =
        { ((uS O D.K n).sub C.c' C.k').map g with w := g 0 } := rfl
    rw [e, map_zero, Summands₂.sub_map]
  set g0 : 𝒰 O D.K 0 →ₐ[O] Tgt O D n ⧸ I := (mkₐ O I).comp (inQ O D n) with hg0
  have : IsLocalHom g0 := Rep.local_comp _ _
  have z0 : ∀ x, x ∈ twists O D S X → g0 x = 0 := fun x h => by
    rw [hg0, AlgHom.comp_apply, mkₐ_eq_mk, eq_zero_iff_mem]; exact hT h
  set Q := (uS O D.K 0).map g0 with hQ
  have sQ : IsSol S Q := (sols_le_ker g0).1 fun r hr => RingHom.mem_ker.2 (z0 r (sols_le_twists S X hr))
  have Qco : ∀ a, Q.co a = g0 (Ser.X O a) := fun a => by rw [hQ, Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X]
  have Qδ : ∀ v g, Q.δ v g 0 = 1 := fun v γ => by
    have e : Q.δ v γ 0 = 1 + Q.co (.loc (.par (.δ v γ 0))) := by simp [Sol.co, Loc.co, Par.co]
    rw [e, Qco, z0 _ (mem_twists_of _ fun B _ x h => by simpa [Sol.of, Loc.of, Par.of] using h.2.2.1 v γ), add_zero]
  have Qc : ∀ v g, Q.c v g = 1 := fun v γ => by
    rw [← Summands₂.of_val (Q.c v γ)]
    have : ∀ e : ElementCoordinate 0, e.val (Q.c v γ) = 0 := fun e => by
      show Q.co (.loc (.c v γ e)) = 0
      rw [Qco]
      refine z0 _ (mem_twists_of _ fun B _ x h => ?_)
      have := congrArg (fun z => ElementCoordinate.val z e) (h.2.2.2.1 v γ)
      simp only [Sol.of, Loc.of, Summands₂.val_of] at this
      rw [this]; cases e <;> simp [ElementCoordinate.val]
    simp only [this]; exact coordOf_zero
  have hu : ∀ γ, IsUnit ((Q.x γ).y 0 0) := fun γ => by
    have hm : Q.co (.x γ (.y 0 0)) ∈ maximalIdeal _ := by rw [Qco]; exact map_max g0 _
    have e : (Q.x γ).y 0 0 = 1 + Q.co (.x γ (.y 0 0)) := by simp [Sol.co, ElementCoordinate.val]
    rw [e]
    by_contra hn
    have h2 := sub_mem ((mem_maximalIdeal _).2 hn) hm
    rw [add_sub_cancel_right] at h2
    exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h2)
  set f := (mkₐ O I).comp (otherTw O D C) with hf
  have : IsLocalHom f := Rep.local_comp _ _
  have eTw : (uS O D.K C.k').map f = twBy ((uS O D.K C.k').map (g.comp (C.other O D.K))) Q := by
    refine sol_ext_co fun a => ?_
    rw [Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X, hf, AlgHom.comp_apply, otherTw_X, ← Rep.sol_co_map (mkₐ O I), twSol, map_twBy]
    rfl
  have sB : IsSol S ((uS O D.K C.k').map f) := by
    rw [eTw, eOther]
    exact isSol_twBy (isSol_update_w (Summands₂.isSol_sub sPn mPn (Summands₂.cut_le' C) fun j h => tPn j (ends_edge' C j h)) 0) sQ Qδ Qc hu
  have hL : (locIdeal O D C).map (inL O D C) ≤ I.comap (Φ O D C) := by
    refine Ideal.map_le_iff_le_comap.2 (sup_le (fun r hr => ?_) (Ideal.span_le.2 ?_))
    · rw [Ideal.mem_comap, Ideal.mem_comap, phi_apply_inL]; exact hJ (Ideal.mem_sup_left (localIdeal_le_comap_solutionIdeal hr))
    · rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap, phi_apply_inL, toLoc_t]
      exact hJ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, hj, rfl⟩))
  have hA : (sols O C.k S).map (inA O D C) ≤ I.comap (Φ O D C) := by
    refine Ideal.map_le_iff_le_comap.2 fun r hr => ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, phi_apply_inA]
    have h2 : sols O n S ⊔ tIdeal O D n (ends C.c C.k) ≤ I.comap (inS O D) :=
      sup_le (le_sup_left.trans hJ) ((tIdeal_ends C).trans (le_sup_right.trans hJ))
    exact h2 (sols_le_summand (Summands₂.cut_le C) hr)
  have hB : (sols O C.k' S).map (inB O D C) ≤ I.comap (Φ O D C) := by
    refine Ideal.map_le_iff_le_comap.2 fun r hr => ?_
    have := RingHom.mem_ker.1 ((sols_le_ker f).2 sB hr)
    rw [hf, AlgHom.comp_apply, mkₐ_eq_mk, eq_zero_iff_mem] at this
    rw [Ideal.mem_comap, Ideal.mem_comap, phi_apply_inB]; exact this
  have : IsLocalHom (g.comp (toLoc O D.K n)) := Rep.local_comp _ _
  have hS1 : Ideal.span (Set.range fun a : LCo D.K C.k => inA O D C (toLoc O D.K C.k (Ser.X O a)) -
      inL O D C (((uL O D.K n).sub C.c C.k).hom O (Ser.X O a))) ≤ I.comap (Φ O D C) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    have key : (uL O D.K C.k).map (g.comp ((C.constituentSubMap O D.K).comp (toLoc O D.K C.k))) =
        (uL O D.K C.k).map (g.comp ((toLoc O D.K n).comp (((uL O D.K n).sub C.c C.k).hom O))) := by
      rw [← AlgHom.comp_assoc, uL_map_comp_toLoc, hmapCompEqSub]
      rw [show (uL O D.K C.k).map (g.comp ((toLoc O D.K n).comp (((uL O D.K n).sub C.c C.k).hom O))) =
        ((uL O D.K C.k).map (((uL O D.K n).sub C.c C.k).hom O)).map (g.comp (toLoc O D.K n)) from rfl,
        Loc.map_hom (loc_sub_mem uL_coord_mem_maximalIdeal (Summands₂.cut_le C)), loc_sub_map, uL_map_comp_toLoc]
      rfl
    have := congrArg (fun P => P.co a) key
    simp only [FlaggedLoci.co_map, AlgHom.comp_apply, hg, mkₐ_eq_mk] at this
    rw [SetLike.mem_coe, Ideal.mem_comap, ← eq_zero_iff_mem, map_sub, phi_apply_inA, phi_apply_inL, map_sub, sub_eq_zero]
    exact this
  have hS2 : Ideal.span (Set.range fun a : LCo D.K C.k' => inB O D C (toLoc O D.K C.k' (Ser.X O a)) -
      inL O D C (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O (Ser.X O a))) ≤
      I.comap (Φ O D C) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    have mL' : ∀ b, ({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).co b ∈ maximalIdeal _ := by
      rintro ((_ | ⟨v, γ, i⟩) | j | ⟨v, γ, e⟩)
      · exact zero_mem _
      · exact loc_sub_mem (F := D.K) (L := uL O D.K n) (fun b => uL_coord_mem_maximalIdeal b) (Summands₂.cut_le' C) (.par (.δ v γ i))
      · exact loc_sub_mem (F := D.K) (L := uL O D.K n) (fun b => uL_coord_mem_maximalIdeal b) (Summands₂.cut_le' C) (.t j)
      · exact loc_sub_mem (F := D.K) (L := uL O D.K n) (fun b => uL_coord_mem_maximalIdeal b) (Summands₂.cut_le' C) (.c v γ e)
    have key : (uL O D.K C.k').map (f.comp (toLoc O D.K C.k')) = (uL O D.K C.k').map
        (g.comp ((toLoc O D.K n).comp (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O))) := by
      rw [uL_map_comp_toLoc, eTw, eOther, twBy_toLoc _ _ Qδ Qc]
      rw [show (uL O D.K C.k').map
          (g.comp ((toLoc O D.K n).comp (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O))) =
        ((uL O D.K C.k').map (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O)).map
          (g.comp (toLoc O D.K n)) from rfl, Loc.map_hom mL']
      have e : Loc.map (g.comp (toLoc O D.K n)) ({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _) =
          { ((uL O D.K n).sub C.c' C.k').map (g.comp (toLoc O D.K n)) with w := (g.comp (toLoc O D.K n)) 0 } := rfl
      rw [e, map_zero, loc_sub_map, uL_map_comp_toLoc]
      rfl
    have := congrArg (fun P => P.co a) key
    simp only [FlaggedLoci.co_map, AlgHom.comp_apply, hf, hg, mkₐ_eq_mk] at this
    rw [SetLike.mem_coe, Ideal.mem_comap, ← eq_zero_iff_mem, map_sub, phi_apply_inB, phi_apply_inL, map_sub, sub_eq_zero]
    exact this
  unfold srcIdeal
  exact sup_le (sup_le (sup_le (sup_le hL hA) hB) hS1) hS2

end ArtinAllFieldsProofs.RankOneTwistCoordinates
