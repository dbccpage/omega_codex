import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Coordinates
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingTargetSmooth.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingTargetSmooth.LocalSummands
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TargetSmoothness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient ArtinAllFieldsProofs.TwoBlockLinking

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem coord_univLocal_mem_maximalIdeal (a : LCo D.K n) : (uL O D.K n).co a ∈ maximalIdeal _ := by
  rw [uL, Rep.loc_co_of]; exact Ser.X_mem a

theorem toLoc_local : IsLocalHom (toLoc O D.K n : 𝕃 O D.K n →+* 𝒰 O D.K n) := ⟨fun x u => (Ser.isLocalHom_ser (toLoc O D.K n)).1 x u⟩

theorem toLoc_comp_sub_eq_summand_comp_toLoc (C : Cut n) :
    (toLoc O D.K n).comp (((uL O D.K n).sub C.c C.k).hom O) = (C.constituentSubMap O D.K).comp (toLoc O D.K C.k) := by
  have : IsCNL O := IsScal.toIsCNL (p := p)
  rw [← Loc.hom_map ((toLoc O D.K n).comp (((uL O D.K n).sub C.c C.k).hom O)), ← Loc.hom_map ((C.constituentSubMap O D.K).comp (toLoc O D.K C.k))]
  congr 1
  have := toLoc_local (O := O) (D := D) (n := n)
  rw [AlgHom.coe_comp, AlgHom.coe_comp, ← loc_map_map, ← loc_map_map, Loc.map_hom (loc_sub_mem coord_univLocal_mem_maximalIdeal (Summands₂.cut_le C)), map_toLoc,
    ← Sol.map_toLoc, map_subMap (Summands₂.cut_le C)]
  refine (loc_sub_map (toLoc O D.K n : 𝕃 O D.K n →+* 𝒰 O D.K n) (uL O D.K n)).trans ?_
  show ((uL O D.K n).map (toLoc O D.K n)).sub C.c C.k = _
  rw [map_toLoc]; rfl

theorem sub_map_toLoc (c k : ℕ) :
    ((uL O D.K n).sub c k).map (toLoc O D.K n) = ((uS O D.K n).sub c k).toLoc := by
  have := toLoc_local (O := O) (D := D) (n := n)
  refine (loc_sub_map (toLoc O D.K n : 𝕃 O D.K n →+* 𝒰 O D.K n) (uL O D.K n)).trans ?_
  show ((uL O D.K n).map (toLoc O D.K n)).sub c k = _
  rw [map_toLoc]; rfl

theorem toLoc_other (C : Cut n) :
    (toLoc O D.K n).comp (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O) = (C.other O D.K).comp (toLoc O D.K C.k') := by
  have : IsCNL O := IsScal.toIsCNL (p := p)
  have mem : ∀ a, ({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).co a ∈ maximalIdeal _ := by
    rintro ((_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩)
    · simp [Loc.co, Par.co]
    · exact loc_sub_mem (coord_univLocal_mem_maximalIdeal (O := O) (D := D)) (Summands₂.cut_le' C) (.par (.δ v g i))
    · exact loc_sub_mem (coord_univLocal_mem_maximalIdeal (O := O) (D := D)) (Summands₂.cut_le' C) (.t j)
    · exact loc_sub_mem (coord_univLocal_mem_maximalIdeal (O := O) (D := D)) (Summands₂.cut_le' C) (.c v g a)
  rw [← Loc.hom_map ((toLoc O D.K n).comp _), ← Loc.hom_map ((C.other O D.K).comp (toLoc O D.K C.k'))]
  congr 1
  rw [AlgHom.coe_comp, AlgHom.coe_comp, ← loc_map_map, ← loc_map_map, Loc.map_hom mem, map_toLoc, ← Sol.map_toLoc, C.map_other]
  have E := sub_map_toLoc (O := O) (D := D) (n := n) C.c' C.k'
  exact Loc.ext (map_zero _) (congrArg (fun P => P.δ) E) (congrArg (fun P => P.t) E) (congrArg (fun P => P.c) E)

theorem other_mem (C : Cut n) : ∀ a, ({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).co a ∈ maximalIdeal _ := by
  rintro ((_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩)
  · simp [Loc.co, Par.co]
  · exact loc_sub_mem (coord_univLocal_mem_maximalIdeal (O := O) (D := D)) (Summands₂.cut_le' C) (.par (.δ v g i))
  · exact loc_sub_mem (coord_univLocal_mem_maximalIdeal (O := O) (D := D)) (Summands₂.cut_le' C) (.t j)
  · exact loc_sub_mem (coord_univLocal_mem_maximalIdeal (O := O) (D := D)) (Summands₂.cut_le' C) (.c v g a)

section
variable (C : Cut n) [IsCNL (𝕃 O D.K n ⧸ locIdeal O D C)]
include C

theorem isLoc_uL_map_mk : IsLoc ((uL O D.K n).map (Ideal.Quotient.mk (locIdeal O D C))) := by
  have : IsCNL O := IsScal.toIsCNL (p := p)
  have Lne : locIdeal O D C ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have mkl := mk_local Lne
  have : IsLocalHom (mkₐ O (locIdeal O D C)) := ⟨fun x u => mkl.1 x u⟩
  have := (locs_le_ker_iff_isLoc (mkₐ O (locIdeal O D C))).1 fun y hy => by
    rw [RingHom.mem_ker, mkₐ_eq_mk, eq_zero_iff_mem]; exact Ideal.mem_sup_left hy
  exact this

theorem uL_map_mk_coord_mem_maximalIdeal (a : LCo D.K n) : ((uL O D.K n).map (Ideal.Quotient.mk (locIdeal O D C))).co a ∈ maximalIdeal _ := by
  have : IsCNL O := IsScal.toIsCNL (p := p)
  have mkl := mk_local (Ideal.Quotient.nontrivial_iff.1 inferInstance : locIdeal O D C ≠ ⊤)
  rw [Rep.loc_co_map]; exact map_nonunit _ _ (coord_univLocal_mem_maximalIdeal a)

theorem locs_le_comap_first_summand : locs O D.K C.k ≤ (locIdeal O D C).comap (((uL O D.K n).sub C.c C.k).hom O) := by
  have : IsCNL O := IsScal.toIsCNL (p := p)
  have Lne : locIdeal O D C ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have mkl := mk_local Lne
  have : IsLocalHom (mkₐ O (locIdeal O D C)) := ⟨fun x u => mkl.1 x u⟩
  have : IsLocalHom ((mkₐ O (locIdeal O D C)).comp (((uL O D.K n).sub C.c C.k).hom O)) := Rep.local_comp _ _
  intro x hx
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← mkₐ_eq_mk O, ← AlgHom.comp_apply]
  refine (locs_le_ker_iff_isLoc _).2 ?_ hx
  show IsLoc (((uL O D.K C.k).map (((uL O D.K n).sub C.c C.k).hom O)).map (Ideal.Quotient.mk (locIdeal O D C)))
  rw [Loc.map_hom (loc_sub_mem (coord_univLocal_mem_maximalIdeal (O := O) (D := D)) (Summands₂.cut_le C)), loc_sub_map]
  refine isLoc_sub (isLoc_uL_map_mk C) (uL_map_mk_coord_mem_maximalIdeal C) (Summands₂.cut_le C) fun j hj => ?_
  show Ideal.Quotient.mk _ ((uL O D.K n).t j) = 0
  rw [eq_zero_iff_mem]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, val_eq_edge_of_mem_ends C j hj, rfl⟩)

theorem locs_le_comap_second_summand :
    locs O D.K C.k' ≤ (locIdeal O D C).comap (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O) := by
  have : IsCNL O := IsScal.toIsCNL (p := p)
  have Lne : locIdeal O D C ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have mkl := mk_local Lne
  have : IsLocalHom (mkₐ O (locIdeal O D C)) := ⟨fun x u => mkl.1 x u⟩
  have : IsLocalHom ((mkₐ O (locIdeal O D C)).comp (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O)) :=
    Rep.local_comp _ _
  intro x hx
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← mkₐ_eq_mk O, ← AlgHom.comp_apply]
  refine (locs_le_ker_iff_isLoc _).2 ?_ hx
  show IsLoc (((uL O D.K C.k').map (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O)).map
    (Ideal.Quotient.mk (locIdeal O D C)))
  rw [Loc.map_hom (other_mem C)]
  have H : IsLoc (((uL O D.K n).sub C.c' C.k').map (Ideal.Quotient.mk (locIdeal O D C))) := by
    rw [loc_sub_map]
    refine isLoc_sub (isLoc_uL_map_mk C) (uL_map_mk_coord_mem_maximalIdeal C) (Summands₂.cut_le' C) fun j hj => ?_
    show Ideal.Quotient.mk _ ((uL O D.K n).t j) = 0
    rw [eq_zero_iff_mem]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, ends_other C j hj, rfl⟩)
  exact ⟨H.chr, H.comp, H.tors⟩
end

variable {A : D.Cls} {𝔶 : Ideal (𝒰 O D.K n)}

theorem smooth_tgt (h : IsBase A 𝔶) (C : Cut n) (_X : Finset D.K.Prime) : ∀ᶠ S in far A,
    SmoothAt (inL O D C) (locIdeal O D C) (srcIdeal O D C S) ((pt O D 𝔶).comap (Φ O D C)) := by
  have : IsCNL O := IsScal.toIsCNL (p := p)
  filter_upwards [h.eventually_isUnobstructed, (h.summand (Summands₂.cut_le C)).eventually_isUnobstructed, (h.summand (Summands₂.cut_le' C)).eventually_isUnobstructed] with S U UA UB
  have := h.prime
  set 𝔭 : Ideal (Src O D C) := (pt O D 𝔶).comap (Φ O D C) with h𝔭
  have mem𝔭 : ∀ x, x ∈ 𝔭 ↔ triv O D (Φ O D C x) ∈ 𝔶 := fun x => Iff.rfl
  have pr : 𝔭.IsPrime := by rw [h𝔭, pt]; infer_instance
  have hA : 𝔭.comap (inA O D C) = summand 𝔶 C.c C.k := Ideal.ext fun x => by
    rw [Ideal.mem_comap, mem𝔭, phi_inA_apply, triv_inS_apply]; rfl
  have hw : (uS O D.K n).w ∈ 𝔶 := U.ge (FlaggedLoci.mem_core .w)
  have hB : 𝔭.comap (inB O D C) = summand 𝔶 C.c' C.k' := Ideal.ext fun x => by
    rw [Ideal.mem_comap, mem𝔭, phi_inB_apply, triv_otherTw_apply]
    obtain ⟨q, hq⟩ := C.other_sub (O := O) (D := D) x
    have d : C.other O D.K x - subMap O D.K n C.c' C.k' x ∈ 𝔶 := by rw [hq]; exact Ideal.mul_mem_right _ _ hw
    show _ ↔ subMap O D.K n C.c' C.k' x ∈ 𝔶
    exact ⟨fun m => (Submodule.sub_mem_iff_right _ m).1 d, fun m => (Submodule.sub_mem_iff_left _ m).1 d⟩
  have hL : locIdeal O D C ≤ 𝔭.comap (inL O D C) := by
    refine sup_le (fun x hx => ?_) (Ideal.span_le.2 ?_)
    · rw [Ideal.mem_comap, mem𝔭, phi_inL_apply, triv_inS_apply]
      exact U.smooth.mem (localIdeal_le_comap_solutionIdeal hx)
    · rintro _ ⟨j, -, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, mem𝔭, phi_inL_apply, triv_inS_apply]
      have e : toLoc O D.K n ((uL O D.K n).t j) = (uS O D.K n).t j := congrArg (fun P => P.t j) (map_toLoc (O := O) (F := D.K) (n := n))
      rw [e]; exact U.ge (FlaggedLoci.mem_core (.zero j trivial))
  have cnlL : IsCNL (𝕃 O D.K n ⧸ locIdeal O D C) := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left hL (Ideal.comap_isPrime _ _)
  have eA := toLoc_comp_sub_eq_summand_comp_toLoc (O := O) (D := D) C
  have eB := toLoc_other (O := O) (D := D) C
  have src𝔭 : srcIdeal O D C S ≤ 𝔭 := by
    refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
    · exact Ideal.map_le_iff_le_comap.2 hL
    · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      rw [hA]; exact UA.smooth.mem hx
    · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      rw [hB]; exact UB.smooth.mem hx
    · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
      rw [SetLike.mem_coe, mem𝔭, map_sub, phi_inA_apply, phi_inL_apply, map_sub, triv_inS_apply, triv_inS_apply,
        ← AlgHom.comp_apply (C.constituentSubMap O D.K), ← eA, AlgHom.comp_apply, sub_self]
      exact zero_mem _
    · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
      rw [SetLike.mem_coe, mem𝔭, map_sub, phi_inB_apply, phi_inL_apply, map_sub, triv_otherTw_apply, triv_inS_apply,
        ← AlgHom.comp_apply (C.other O D.K), ← eB, AlgHom.comp_apply, sub_self]
      exact zero_mem _
  set i₁A : 𝕃 O D.K n →ₐ[O] Ser O (LCo D.K n ⊕ SCo D.K C.k) := Ser.ev O fun a => Ser.X O (.inl a) with hi₁A
  set i₂A : 𝒰 O D.K C.k →ₐ[O] Ser O (LCo D.K n ⊕ SCo D.K C.k) := Ser.ev O fun a => Ser.X O (.inr a) with hi₂A
  have i₁AX : ∀ a, i₁A (Ser.X O a) = Ser.X O (.inl a) := Ser.ev_X fun _ => Ser.X_mem _
  have i₂AX : ∀ a, i₂A (Ser.X O a) = Ser.X O (.inr a) := Ser.ev_X fun _ => Ser.X_mem _
  have νmem : ∀ i, (Sum.elim (fun a => Ser.X O (.inl a)) fun b => Ser.X O (.inr (.inl b)) :
      LCo D.K n ⊕ SCo D.K C.k → Src O D C) i ∈ maximalIdeal _ := by
    rintro (a | b) <;> exact Ser.X_mem _
  set ν : Ser O (LCo D.K n ⊕ SCo D.K C.k) →ₐ[O] Src O D C :=
    Ser.ev O (Sum.elim (fun a => Ser.X O (.inl a)) fun b => Ser.X O (.inr (.inl b))) with hν
  have νX := Ser.ev_X (O := O) νmem
  have νi₁ : ν.comp i₁A = inL O D C := Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, i₁AX, νX, inL_X]; rfl
  have νi₂ : ν.comp i₂A = inA O D C := Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, i₂AX, νX, inA_X]; rfl
  have νi₁x : ∀ x, ν (i₁A x) = inL O D C x := fun x => DFunLike.congr_fun νi₁ x
  have νi₂x : ∀ x, ν (i₂A x) = inA O D C x := fun x => DFunLike.congr_fun νi₂ x
  set J₁ : Ideal (Ser O (LCo D.K n ⊕ SCo D.K C.k)) := (locIdeal O D C).map i₁A ⊔ (sols O C.k S).map i₂A ⊔
    .span (Set.range fun s => i₂A (toLoc O D.K C.k (Ser.X O s)) - i₁A (((uL O D.K n).sub C.c C.k).hom O (Ser.X O s))) with hJ₁
  have hJOneLeSource : J₁ ≤ (srcIdeal O D C S).comap ν := by
    refine sup_le (sup_le (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_))
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun s => ?_))
    · rw [Ideal.mem_comap, Ideal.mem_comap, νi₁x]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx))))
    · rw [Ideal.mem_comap, Ideal.mem_comap, νi₂x]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx))))
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, νi₂x, νi₁x]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨s, rfl⟩))
  have eA' : (𝔭.comap ν).comap i₂A = summand 𝔶 C.c C.k := by
    rw [← hA]; exact Ideal.ext fun x => by show ν (i₂A x) ∈ 𝔭 ↔ inA O D C x ∈ 𝔭; rw [νi₂x]
  have R1 := bc (p := p) (g := toLoc O D.K C.k) (𝔠 := locs O D.K C.k) (I := sols O C.k S) (((uL O D.K n).sub C.c C.k).hom O)
    (𝔡 := locIdeal O D C) (locs_le_comap_first_summand C) i₁A i₂A (Equiv.refl _) (fun r => i₁AX r) (fun t => i₂AX t) (𝔓 := 𝔭.comap ν)
    (hJOneLeSource.trans (Ideal.comap_mono src𝔭)) (by rw [eA']; exact UA.smooth)
  have cnlJ₁ : IsCNL (Ser O (LCo D.K n ⊕ SCo D.K C.k) ⧸ J₁) := R1.isCompleteNoetherianLocal_quotient₄
  have h₁' : ∀ r, ν (Ser.X O r) = Ser.X O (Equiv.sumAssoc _ _ _ (.inl r)) := by
    rintro (a | b) <;> rw [νX] <;> rfl
  have h₂' : ∀ t, inB O D C (Ser.X O t) = Ser.X O (Equiv.sumAssoc _ _ _ (.inr t)) := fun t => by rw [inB_X]; rfl
  set αB := ({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O with hαB
  have LB' : locs O D.K C.k' ≤ J₁.comap (i₁A.comp αB) :=
    fun x hx => Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (locs_le_comap_second_summand C hx)))
  set J₂ : Ideal (Src O D C) := J₁.map ν ⊔ (sols O C.k' S).map (inB O D C) ⊔
    .span (Set.range fun s => inB O D C (toLoc O D.K C.k' (Ser.X O s)) - ν ((i₁A.comp αB) (Ser.X O s))) with hJ₂
  have hJTwoLeSource : J₂ ≤ srcIdeal O D C S := by
    refine sup_le (sup_le (Ideal.map_le_iff_le_comap.2 hJOneLeSource)
      fun x hx => Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right hx))) (Ideal.span_le.2 (Set.range_subset_iff.2 fun s => ?_))
    rw [SetLike.mem_coe, AlgHom.comp_apply, νi₁x]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨s, rfl⟩)
  have R2 := bc (p := p) (g := toLoc O D.K C.k') (𝔠 := locs O D.K C.k') (I := sols O C.k' S) (i₁A.comp αB) (𝔡 := J₁) LB'
    ν (inB O D C) (Equiv.sumAssoc _ _ _) h₁' h₂' (𝔓 := 𝔭) (hJTwoLeSource.trans src𝔭) (by rw [hB]; exact UB.smooth)
  have R : SmoothAt (ν.comp i₁A) (locIdeal O D C) J₂ 𝔭 := R2.comp R1
  have srcJ2 : srcIdeal O D C S ≤ J₂ := by
    refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
    · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      rw [Ideal.mem_comap, ← νi₁x]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _
        (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)))))
    · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      rw [Ideal.mem_comap, ← νi₂x]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _
        (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx)))))
    · exact fun x hx => Ideal.mem_sup_left (Ideal.mem_sup_right hx)
    · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
      rw [SetLike.mem_coe, ← νi₂x, ← νi₁x, ← map_sub]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩))))
    · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
      rw [SetLike.mem_coe, ← νi₁x]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)
  rw [νi₁, le_antisymm hJTwoLeSource srcJ2] at R
  exact R

end ArtinAllFieldsProofs.TargetSmoothness
