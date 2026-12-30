import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part20
namespace ComplementsTheory
section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
theorem formAll : T.FormAll := fun _ E O =>
  { prime := E.prime
    surj := E.p_surj
    eqv := f_eqv E O
    r_surj := f_r_surj E O
    Φ_surj := f_Φ_surj E O
    projectionSmul := smul_placeProjection E O
    projectionIdempotent := placeProjection_idem E O
    projectionOrthogonal := placeProjection_placeProjection_of_ne E O
    sep := f_sep E O
    projection_on_subgroup := placeProjection_mem_unitSubmodule E O
    glue := f_glue E O
    full := f_full E O
    y_inj := f_y_inj E O
    stab := f_stab E O
    ρ_eqv := f_ρ_eqv E O
    ρ_range := f_ρ_range E O
    ρ_Φ := f_ρ_Φ E O
    unr := f_unr E O
    locS := exists_isTransferImage_of_local_invariant E O
    locI := mem_closure_commutators_of_local_transfer_zero E O
    globalRecSurjective := f_globalRecSurjective E O
    globalRecInjective := f_globalRecInjective E O
    c_sq := f_c_sq E O
    c_ne := f_c_ne E O
    ind := f_ind E O
    tfU := mem_unitSubmodule_of_nsmul_mem E O
    fin := f_fin E O
    inj := f_inj E O
    ker := f_ker E O
    div := f_div E O
    tf := mem_range_of_reciprocity_zero_of_nsmul E O
    divE := reciprocityKer_divisible_mod_range E O
    fgE := moduleFinite_sUnits_intGroupRing E O
    euler := f_euler E O (f_stab E O) (f_y_inj E O) }
theorem algebraicDualityBound_holds : T.AlgebraicGreenbergWilesBound := algebraicDualityBound_of_nakayamaRim_cartan_euler pDker cartan euler
end GaloisCohomology
end GaloisLiftingCohomology
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
theorem orbit_sum {Γ Y V : Type} [Group Γ] [Fintype Γ] [MulAction Γ Y] [AddCommMonoid V] (w : Y)
    (F : Y → V) : ∑ γ : Γ, F (γ • w) =
      Nat.card (MulAction.stabilizer Γ w) • ∑ y ∈ Finset.univ.image (fun γ : Γ => γ • w), F y := by
  rw [Finset.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨δ, -, rfl⟩ := Finset.mem_image.1 hy
  congr 1
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := MulAction.stabilizer Γ w)]
  refine Finset.card_bij (fun γ hγ => (⟨δ⁻¹ * γ, by
      rw [MulAction.mem_stabilizer_iff, mul_smul, (Finset.mem_filter.1 hγ).2, inv_smul_smul]⟩ :
        MulAction.stabilizer Γ w)) (fun _ _ => Finset.mem_univ _) (fun γ _ γ' _ e => ?_)
    (fun s _ => ⟨δ * s, ?_, ?_⟩)
  · simpa using congrArg Subtype.val e
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [mul_smul, MulAction.mem_stabilizer_iff.1 s.2]⟩
  · apply Subtype.ext; simp
variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  (h : Adm E a) (O : Obj E)
def LocalUnitsToModule (f₀ : ActionModule O.aX →ₗ[IntGroupRing E.Γ] AdmissibleModule E a h) (w : IdelicClassFields.Pl E.K) : Additive (AdicCompletionAt w)ˣ →+ AdmissibleModule E a h :=
  AddMonoidHom.mk' (fun b => f₀ (O.Φ (ActionModule.mk _ (atI w (Additive.toMul b)).2))) fun b c => by
    rw [← map_add, ← map_add, toMul_add, map_mul]; rfl
theorem locP [NeZero l] (f₀ : ActionModule O.aX →ₗ[IntGroupRing E.Γ] AdmissibleModule E a h) (w : IdelicClassFields.Pl E.K) (hl : ∀ m : AdmissibleModule E a h, l • m = 0)
    (χ : LocalUnitGroup w →* Multiplicative (ZMod l)) (hχ : ∀ u, χ u = 1 → ∃ z : (AdicCompletionAt w)ˣ, (u : (AdicCompletionAt w)ˣ) = z ^ l)
    (b₀ : LocalUnitGroup w) (hb₀ : χ b₀ = Multiplicative.ofAdd 1) (b : LocalUnitGroup w) :
    LocalUnitsToModule h O f₀ w (Additive.ofMul (b : (AdicCompletionAt w)ˣ)) =
      (Multiplicative.toAdd (χ b)).val • LocalUnitsToModule h O f₀ w (Additive.ofMul (b₀ : (AdicCompletionAt w)ˣ)) := by
  set t := Multiplicative.toAdd (χ b)
  have e1 : χ (b * (b₀ ^ t.val)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, hb₀, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    exact mul_inv_cancel _
  obtain ⟨z, hz⟩ := hχ _ e1
  have e2 : (b : (AdicCompletionAt w)ˣ) = z ^ l * (b₀ : (AdicCompletionAt w)ˣ) ^ t.val := by
    rw [← hz]; simp
  rw [e2, ofMul_mul, map_add, ofMul_pow, map_nsmul, hl, zero_add, ofMul_pow, map_nsmul]
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  {Q : Finset (Ideal AlgebraicIntegers₂)} (hQ : Reps E.F Q)
abbrev auxiliaryPlace (P : Q) : IdelicClassFields.Pl E.K := ProjectiveDimensionLeOneAt.ptK E P.1 (hQ.1 P.1 P.2)
theorem smul_place_ne_auxiliaryPlace (hQT : ∀ P ∈ Q, Out E.F E.T P) (P : Q) : ∀ i (γ : E.Γ), γ • E.y i ≠ auxiliaryPlace hQ P :=
  fun i γ => U.off (hQ.1 P.1 P.2) (hQT P.1 P.2) i γ
theorem eq_of_smul_auxiliaryPlace_eq {P P' : Q} {γ γ' : E.Γ} (e : γ • auxiliaryPlace hQ P = γ' • auxiliaryPlace hQ P') : P = P' := by
  obtain ⟨s, rfl⟩ := E.p_surj γ
  obtain ⟨s', rfl⟩ := E.p_surj γ'
  rw [ProjectiveDimensionLeOneAt.smul_pt, ProjectiveDimensionLeOneAt.smul_pt] at e
  obtain ⟨κ, hκ, e2⟩ := ProjectiveDimensionLeOneAt.pt_same E _ _ e
  refine Subtype.ext (hQ.2 P.1 P.2 P'.1 P'.2 ⟨(s' : G)⁻¹ * κ * s, ?_, ?_⟩)
  · exact mul_mem (mul_mem (inv_mem s'.2) (ProjectiveDimensionLeOneAt.gal_le hκ)) s.2
  · rw [mul_smul, mul_smul, ← e2, inv_smul_smul]
theorem out_of_notMem_auxiliaryPlace_orbits (v : IdelicClassFields.Pl E.K)
    (hv : v ∉ Finset.univ.biUnion fun P : Q => Finset.univ.image fun γ : E.Γ => γ • auxiliaryPlace hQ P) :
    Out E.F Q (ptV E.K v).P := by
  rintro P' hP' ⟨s, hs, e⟩
  refine hv (Finset.mem_biUnion.2 ⟨⟨P', hP'⟩, Finset.mem_univ _, Finset.mem_image.2 ⟨E.p ⟨s, hs⟩,
    Finset.mem_univ _, ?_⟩⟩)
  rw [ProjectiveDimensionLeOneAt.smul_pt]
  refine Eq.trans ?_ (ProjectiveDimensionLeOneAt.placeOfPrime_localPoint v)
  exact ProjectiveDimensionLeOneAt.pt_congr E _ _ e.symm
theorem stepB [NeZero l] (h : Adm E a) {O : Obj E} (hF : O.IsClassFormationData) (hQT : ∀ P ∈ Q, Out E.F E.T P)
    (hl : ∀ m : AdmissibleModule E a h, l • m = 0) {x : Gal E.F → M} (hx : Coc E a x)
    (f₀ : ActionModule O.aX →ₗ[IntGroupRing E.Γ] AdmissibleModule E a h) (hf₀ : ∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n))
    (hDK : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → E.p g = 1 → x g = 0)
    (hUnr : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Out E.F E.T P → Out E.F Q P → ∀ g : Gal E.F,
      (g : G) ∈ Ine P → x g = 0)
    (χ : ∀ P : Q, LocalUnitGroup (auxiliaryPlace hQ P) →* Multiplicative (ZMod l))
    (hχ : ∀ P u, χ P u = 1 → ∃ z : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ, (u : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ) = z ^ l)
    (b₀ : ∀ P : Q, LocalUnitGroup (auxiliaryPlace hQ P)) (hb₀ : ∀ P, χ P (b₀ P) = Multiplicative.ofAdd 1)
    (hst : ∀ P : Q, ((Nat.card (MulAction.stabilizer E.Γ (auxiliaryPlace hQ P)) : k) ≠ 0))
    (u : ActionModule O.aJ) (hu : u ∈ O.U) :
    f₀ (O.Φ u) = ∑ P : Q, ∑ γ : E.Γ, (idelePlaceCharacter O (χ P) (o γ⁻¹ • u)).val • o γ •
      ((Nat.card (MulAction.stabilizer E.Γ (auxiliaryPlace hQ P)) : k)⁻¹ •
        LocalUnitsToModule h O f₀ (auxiliaryPlace hQ P) (Additive.ofMul ((b₀ P : LocalUnitGroup _) : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ))) := by
  set W : Finset (IdelicClassFields.Pl E.K) := Finset.univ.biUnion fun P : Q => Finset.univ.image fun γ : E.Γ =>
    γ • auxiliaryPlace hQ P with hWdef
  set u' := u - ∑ v ∈ W, O.pr v u with hu'def
  have hu' : u' ∈ O.U := O.U.sub_mem hu (O.U.sum_mem fun v _ => hF.projection_on_subgroup v u hu)
  have hu0 : ∀ v ∈ W, O.pr v u' = 0 := fun v hv => by
    rw [hu'def, map_sub, map_sum, Finset.sum_eq_single_of_mem v hv fun v' _ ne => hF.projectionOrthogonal v v' u ne.symm,
      hF.projectionIdempotent, sub_self]
  have hdec := decomp O h hx f₀ hf₀ hDK W (fun v hv hT g hg => hUnr _ (ptV E.K v).max (ProjectiveDimensionLeOneAt.out_w hT)
    (out_of_notMem_auxiliaryPlace_orbits hQ v hv) g hg) u' hu' hu0
  have e1 : f₀ (O.Φ u) = ∑ v ∈ W, f₀ (O.Φ (O.pr v u)) := by
    have : u = u' + ∑ v ∈ W, O.pr v u := by rw [hu'def, sub_add_cancel]
    conv_lhs => rw [this]
    rw [map_add, map_add, hdec, zero_add, map_sum, map_sum]
  rw [e1, hWdef, Finset.sum_biUnion (fun P _ P' _ hne => Finset.disjoint_left.2 fun v hv hv' => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨γ', -, e⟩ := Finset.mem_image.1 hv'
    exact hne (eq_of_smul_auxiliaryPlace_eq hQ e).symm)]
  refine Finset.sum_congr rfl fun P _ => ?_
  set w := auxiliaryPlace hQ P
  set c : k := (Nat.card (MulAction.stabilizer E.Γ w) : k)
  have hγ : ∀ γ : E.Γ, f₀ (O.Φ (O.pr (γ • w) u)) = (idelePlaceCharacter O (χ P) (o γ⁻¹ • u)).val • o γ •
      LocalUnitsToModule h O f₀ w (Additive.ofMul ((b₀ P : LocalUnitGroup _) : (AdicCompletionAt w)ˣ)) := fun γ => by
    have huγ : o γ⁻¹ • u ∈ O.U := O.U.smul_mem _ hu
    have e2 : O.pr (γ • w) u = o γ • O.pr w (o γ⁻¹ • u) := by
      rw [hF.projectionSmul, o_smul_smul, mul_inv_cancel, o_one_smul]
    have hb : evI w (1, (o γ⁻¹ • u).val) ∈ LocalUnitGroup w := (O.hU _).1 huγ w (smul_place_ne_auxiliaryPlace hQ hQT P)
    have e3 : O.pr w (o γ⁻¹ • u) = ActionModule.mk _ (atI w (⟨_, hb⟩ : LocalUnitGroup w)).2 := ActionModule.ext (O.hpr w _)
    have e4 : idelePlaceCharacter O (χ P) (o γ⁻¹ • u) = Multiplicative.toAdd (χ P ⟨_, hb⟩) :=
      congrArg Multiplicative.toAdd (extendUnitCharacter_unit₂ (χ P) ⟨_, hb⟩)
    rw [e2, map_smul, map_smul, e3, e4, ← smul_comm (o γ)]
    congr 1
    exact locP h O f₀ w hl (χ P) (hχ P) (b₀ P) (hb₀ P) ⟨_, hb⟩
  have ho := orbit_sum (Γ := E.Γ) w fun v => f₀ (O.Φ (O.pr v u))
  rw [Finset.sum_congr rfl fun γ _ => hγ γ] at ho
  have e5 : ∑ v ∈ Finset.univ.image fun γ : E.Γ => γ • w, f₀ (O.Φ (O.pr v u)) =
      c⁻¹ • ∑ γ : E.Γ, (idelePlaceCharacter O (χ P) (o γ⁻¹ • u)).val • o γ •
        LocalUnitsToModule h O f₀ w (Additive.ofMul ((b₀ P : LocalUnitGroup _) : (AdicCompletionAt w)ˣ)) := by
    rw [ho, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (hst P), one_smul]
  rw [e5, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [smul_comm c⁻¹, smul_comm (o γ) c⁻¹]
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
variable {l : ℕ} {E : Dat l} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
  {Q : Finset (Ideal AlgebraicIntegers₂)} (hQ : Reps E.F Q) {O : Obj E}
def auxiliaryPlaceCharacter (hF : O.IsClassFormationData) (hQT : ∀ P ∈ Q, Out E.F E.T P) (χ : ∀ P : Q, LocalUnitGroup (auxiliaryPlace hQ P) →* Multiplicative (ZMod l))
    (P : Q) : SpU E.p E.D O.ρ O.U →+ ZMod l :=
  (splittingModuleCharacter hF (smul_place_ne_auxiliaryPlace hQ hQT P) (χ P)).comp (SpU E.p E.D O.ρ O.U).subtype.toAddMonoidHom
set_option maxHeartbeats 1000000 in
theorem exists_hom_of_selmer_cocycle [NeZero l] (h : Adm E a) (hF : O.IsClassFormationData) (hQT : ∀ P ∈ Q, Out E.F E.T P)
    (hl : ∀ m : AdmissibleModule E a h, l • m = 0) (e : Ideal AlgebraicIntegers₂ → M)
    (χ : ∀ P : Q, LocalUnitGroup (auxiliaryPlace hQ P) →* Multiplicative (ZMod l))
    (hχ : ∀ P u, χ P u = 1 → ∃ z : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ, (u : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ) = z ^ l)
    (b₀ : ∀ P : Q, LocalUnitGroup (auxiliaryPlace hQ P)) (hb₀ : ∀ P, χ P (b₀ P) = Multiplicative.ofAdd 1)
    (hst : ∀ P : Q, ((Nat.card (MulAction.stabilizer E.Γ (auxiliaryPlace hQ P)) : k) ≠ 0))
    (z : (Gal E.F → M) × (E.T ⊕ InfinitePlace E.F → M))
    (hz : (z.1, fun P => z.2 (.inl P)) ∈ SelmerCocyclePairs₂ E.F a E.T Q e ∧
      ∀ v, z.1 (E.c v) = a (E.c v) (z.2 (.inr v)) - z.2 (.inr v)) :
    ∃ f : BoundaryModule O →ₗ[IntGroupRing E.Γ] AdmissibleModule E a h, dat h f = z ∧ ∃ m : Q → AdmissibleModule E a h,
      (∀ P, m P ∈ (Submodule.span k {(e P.1 : AdmissibleModule E a h)}).toAddSubgroup) ∧
      ∀ c : SpU E.p E.D O.ρ O.U, f (dm O hF c) =
        ∑ P, ∑ γ : E.Γ, (auxiliaryPlaceCharacter hQ hF hQT χ P (o γ⁻¹ • c)).val • o γ • m P := by
  obtain ⟨x, α⟩ := z
  obtain ⟨⟨hZ1, hDec, hUnr, hIne⟩, hc⟩ := hz
  simp only at hZ1 hDec hUnr hIne hc
  obtain ⟨f₀, f, hdat, hf₀, hfI, hfd⟩ := ofPair O h hF (x := x) hZ1 α hDec hc
  have hDK : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → E.p g = 1 → x g = 0 := fun P g hg hp => by
    rw [hDec P g hg, h.triv _ (E.p_one.1 hp)]; simp
  have hle : Gal E.K ≤ Gal E.F := ProjectiveDimensionLeOneAt.gal_le (E := E)
  have mem : ∀ P : Q, LocalUnitsToModule h O f₀ (auxiliaryPlace hQ P) (Additive.ofMul ((b₀ P : LocalUnitGroup _) : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ)) ∈
      Submodule.span k {(e P.1 : AdmissibleModule E a h)} := fun P => by
    obtain ⟨g, -, hgI, hg⟩ := phiLoc (auxiliaryPlace hQ P) (hQ.1 P.1 P.2) (ptP E.K E.fd P.1 (hQ.1 P.1 P.2)).ov
      ((b₀ P : LocalUnitGroup _) : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ)
    have e1 : O.Φ (ActionModule.mk _ (atI (auxiliaryPlace hQ P) ((b₀ P : LocalUnitGroup _) : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ)).2) = ActionModule.mk _ (toAb g) :=
      ActionModule.ext (by rw [O.hΦ, ActionModule.val_mk, ActionModule.val_mk, ProjectiveDimensionLeOneAt.one_at, hg])
    change f₀ (O.Φ (ActionModule.mk _ (atI (auxiliaryPlace hQ P) ((b₀ P : LocalUnitGroup _) : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ)).2)) ∈ _
    rw [e1]
    have e2 : f₀ (ActionModule.mk _ (toAb g)) = x ⟨g, hle g.2⟩ := by
      rw [hf₀ _ (E.p_one.2 g.2), ProjectiveDimensionLeOneAt.r_of O _ g.2]
    rw [e2]
    obtain ⟨t, ht⟩ := hIne P.1 P.2 ⟨g, hle g.2⟩ (hgI (mem_localUnitGroup_iff_ord.1 (b₀ P).2))
    rw [ht]
    exact (Submodule.span k {(e P.1 : AdmissibleModule E a h)}).smul_mem t (Submodule.subset_span (Set.mem_singleton _))
  let m : Q → AdmissibleModule E a h := fun P => ((Nat.card (MulAction.stabilizer E.Γ (auxiliaryPlace hQ P)) : k)⁻¹ : k) •
    LocalUnitsToModule h O f₀ (auxiliaryPlace hQ P) (Additive.ofMul ((b₀ P : LocalUnitGroup _) : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ))
  refine ⟨f, hdat, m, fun P => Submodule.smul_mem _ _ (mem P), fun c => ?_⟩
  obtain ⟨y, hy, s, hs, hys⟩ := Submodule.mem_sup.1 (mem_unitSplittingSubmodule_iff.1 c.2)
  obtain ⟨u, hu, rfl⟩ := hy
  have hs0 : f (dm O hF s) = 0 := by
    have : Submodule.span (IntGroupRing E.Γ) {w | ∃ i g, w = dd E.p E.D O.ρ i g} ≤ LinearMap.ker (f ∘ₗ dm O hF) :=
      Submodule.span_le.2 (by rintro _ ⟨i, g, rfl⟩; exact hfd i g)
    exact this hs
  let V : Submodule (IntGroupRing E.Γ) (SplittingModule O) := mkSub
    { carrier := {t | ∀ (δ : E.Γ) (P : Q), splittingModuleCharacter hF (smul_place_ne_auxiliaryPlace hQ hQT P) (χ P) (o δ • t) = 0}
      zero_mem' := fun δ P => by rw [smul_zero, map_zero]
      add_mem' := fun ha hb δ P => by rw [smul_add, map_add, ha, hb, add_zero]
      neg_mem' := fun ha δ P => by rw [smul_neg, map_neg, ha, neg_zero] }
    fun g t ht δ P => by rw [o_smul_smul]; exact ht _ P
  have hsψ : s ∈ V := (Submodule.span_le (p := V)).2 (by
    rintro _ ⟨i, g, rfl⟩ δ P; exact splittingModuleCharacter_smul_localCocycle hF _ _ δ i g) hs
  have e5 : f (dm O hF c.1) = f₀ (O.Φ u) := by
    have h1 := congrArg (fun t => f (dm O hF t)) hys
    refine h1.symm.trans ?_
    show f (dm O hF (inJ E.p E.D O.ρ u + s)) = _
    rw [map_add (dm O hF), map_add f, hs0, add_zero, hfI u]
  have e6 : ∀ (P : Q) (γ : E.Γ), auxiliaryPlaceCharacter hQ hF hQT χ P (o γ⁻¹ • c) = idelePlaceCharacter O (χ P) (o γ⁻¹ • u) := fun P γ => by
    have h1 := congrArg (fun t => splittingModuleCharacter hF (smul_place_ne_auxiliaryPlace hQ hQT P) (χ P) (o γ⁻¹ • t)) hys
    refine h1.symm.trans ?_
    show splittingModuleCharacter hF (smul_place_ne_auxiliaryPlace hQ hQT P) (χ P) (o γ⁻¹ • (inJ E.p E.D O.ρ u + s)) = _
    rw [smul_add, map_add, hsψ γ⁻¹ P, add_zero, ← map_smul, splittingModuleCharacter_inclusion]
  refine e5.trans ((stepB hQ h hF hQT hl hZ1 f₀ hf₀ hDK hUnr χ hχ b₀ hb₀ hst u hu).trans ?_)
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [e6]
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
local instance actO (F : Fld) : DistribMulAction (Gal F) (Additive Qbˣ) where
  smul g ω := Additive.ofMul (Units.map (g : G).toRingEquiv.toMonoidHom (Additive.toMul ω))
  one_smul _ := Units.ext rfl
  mul_smul _ _ _ := Units.ext rfl
  smul_zero g := Units.ext (map_one (g : G))
  smul_add g _ _ := Units.ext (map_mul (g : G) _ _)
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.AdmissibleGaloisModule.actO
theorem smul_val {F : Fld} (g : Gal F) (ω : Additive Qbˣ) :
    ((Additive.toMul (g • ω) : Qbˣ) : Qb) = (g : G) (Additive.toMul ω : Qbˣ) := rfl
variable {l : ℕ} (E : Dat l)
def kap : ActionModule E.aK →+ Additive Qbˣ :=
  AddMonoidHom.mk' (fun a => Additive.ofMul (Units.map (E.K.val : E.K →+* Qb) a.val)) fun _ _ => by
    rw [ActionModule.val_add, map_mul]; rfl
theorem kap_val (a : ActionModule E.aK) : ((Additive.toMul (kap E a) : Qbˣ) : Qb) = ((a.val : E.K) : Qb) := rfl
theorem kap_inj : Function.Injective (kap E) := fun _ _ e => ActionModule.ext (Units.ext (Subtype.ext
  (congrArg (fun ω : Additive Qbˣ => ((Additive.toMul ω : Qbˣ) : Qb)) e)))
theorem kap_eqv (g : Gal E.F) (a : ActionModule E.aK) : kap E (o (E.p g) • a) = g • kap E a := Units.ext (by
  change (((o (E.p g) • a).val : E.K) : Qb) = (g : G) ((a.val : E.K) : Qb)
  rw [ActionModule.val_smul]; exact E.p_val g _)
theorem kap_fix (ω : Additive Qbˣ) (hω : ∀ g : Gal E.F, E.p g = 1 → g • ω = ω) :
    ω ∈ (kap E).range := by
  have hle : Gal E.K ≤ Gal E.F := ProjectiveDimensionLeOneAt.gal_le (E := E)
  have hm : ∀ z : Qb, (∀ g : Gal E.F, E.p g = 1 → (g : G) z = z) → z ∈ E.K := fun z hz =>
    mem_of_fixed fun g hg => hz ⟨g, hle hg⟩ (E.p_one.2 hg)
  have h1 : ((Additive.toMul ω : Qbˣ) : Qb) ∈ E.K := hm _ fun g hg =>
    (congrArg (fun ω : Additive Qbˣ => ((Additive.toMul ω : Qbˣ) : Qb)) (hω g hg))
  have h2 : (((Additive.toMul ω)⁻¹ : Qbˣ) : Qb) ∈ E.K := hm _ fun g hg => by
    have := congrArg (fun ω : Additive Qbˣ => (((Additive.toMul ω)⁻¹ : Qbˣ) : Qb)) (hω g hg)
    simpa [smul_val] using this
  refine ⟨ActionModule.mk _ ⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, Units.ext rfl⟩
theorem kap_root (hl : 0 < l) (a : ActionModule E.aK) : ∃ ω : Additive Qbˣ, l • ω = kap E a := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul (kap E a) : Qbˣ) : Qb) hl
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [zero_pow hl.ne'] at hz; exact (Units.ne_zero _) hz.symm
  refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
  rw [← ofMul_pow]
  change Additive.ofMul _ = Additive.ofMul (Additive.toMul (kap E a))
  congr 1; apply Units.ext; simpa using hz
theorem card_mu (hl : l.Prime) : Nat.card {ω : Additive Qbˣ // l • ω = 0} = l := by
  have : NeZero l := ⟨hl.ne_zero⟩
  refine (Nat.card_congr (Equiv.subtypeEquiv Additive.toMul fun ω => ?_)).trans
    (IdelicClassFields.R.isPrimitiveRoot_zeta l).card_rootsOfUnity
  rw [mem_rootsOfUnity, ← toMul_nsmul, ← toMul_zero, Additive.toMul.injective.eq_iff]
theorem kap_mu (ω : Additive Qbˣ) (hω : l • ω = 0) : ω ∈ (kap E).range := by
  refine kap_fix E ω fun g hg => ?_
  have h1 : ((Additive.toMul ω : Qbˣ) : Qb) ^ (l ^ 2) = 1 := by
    rw [pow_two, pow_mul, ← Units.val_pow_eq_pow_val, ← toMul_nsmul, hω]; simp
  have h2 := E.mu _ h1
  apply Additive.toMul.injective; apply Units.ext
  rw [smul_val]
  exact mem_Gal.1 (E.p_one.1 hg) _ h2
theorem a_pow {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M} {F : Fld}
    (h : IsHom (Gal F) a) (g : Gal F) (n : ℕ) : a ((g ^ n : Gal F) : G) = a g ^ n := by
  induction n with
  | zero => simpa using a_one h
  | succ n ih => rw [pow_succ, Subgroup.coe_mul, h _ (g ^ n).2 _ g.2, ih, pow_succ]
theorem not_dvd_card_place_stabilizer {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
    (hl : l.Prime) (hA : IsHom (Gal E.F) a)
    (hK : ∀ g : Gal E.F, a g = 1 → (g : G) ∈ Gal (cyc (l ^ 2)) → (g : G) ∈ Gal E.K)
    {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (hcyc : TC9.loc E.F P ≤ Gal (cyc (l ^ 2)))
    (hord : ∀ g ∈ TC9.loc E.F P, ∃ n : ℕ, ¬ l ∣ n ∧ a g ^ n = 1) :
    ¬ l ∣ Nat.card (MulAction.stabilizer E.Γ (ProjectiveDimensionLeOneAt.ptK E P hP)) := by
  intro hd
  have : Fact l.Prime := ⟨hl⟩
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨δ, hδ⟩ := exists_prime_orderOf_dvd_card l hd
  obtain ⟨s, hs⟩ := E.p_surj δ.1
  have e1 := MulAction.mem_stabilizer_iff.1 δ.2
  rw [← hs, ProjectiveDimensionLeOneAt.smul_pt] at e1
  obtain ⟨κ, hκ, e2⟩ := ProjectiveDimensionLeOneAt.pt_same E _ _ e1
  let t : Gal E.F := ⟨κ, ProjectiveDimensionLeOneAt.gal_le hκ⟩ * s
  have htD : (t : G) ∈ TC9.loc E.F P := ⟨by
    change ((κ * s : G)) • P = P
    rw [mul_smul]; exact e2.symm, t.2⟩
  have hpt : E.p t = δ.1 := by
    rw [map_mul, (E.p_one (g := ⟨κ, ProjectiveDimensionLeOneAt.gal_le hκ⟩)).2 hκ, one_mul, hs]
  obtain ⟨n, hn, han⟩ := hord t htD
  have h3 : ((t ^ n : Gal E.F) : G) ∈ Gal E.K :=
    hK _ (by rw [a_pow hA, han]) (by rw [Subgroup.coe_pow]; exact pow_mem (hcyc htD) n)
  have h4 : δ ^ n = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow, ← hpt, ← map_pow, E.p_one.2 h3]; rfl)
  exact hn (hδ ▸ orderOf_dvd_of_pow_eq_one h4)
theorem exChiQ (hl : l.Prime) {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (hlP : (l : AlgebraicIntegers₂) ∉ P) :
    ∃ χ : LocalUnitGroup (ProjectiveDimensionLeOneAt.ptK E P hP) →* Multiplicative (ZMod l), Function.Surjective χ ∧
      ∀ u, χ u = 1 ↔ ∃ z : (AdicCompletionAt (ProjectiveDimensionLeOneAt.ptK E P hP))ˣ, (u : (AdicCompletionAt (ProjectiveDimensionLeOneAt.ptK E P hP))ˣ) = z ^ l := by
  have hmu : IdelicClassFields.ContainsRootsOfUnity E.K l := fun z hz => E.mu z (by rw [pow_two, pow_mul, hz, one_pow])
  obtain ⟨ζ, hζ⟩ := IdelicClassFields.K.ex_prim hl.pos hmu
  have hζ' := hζ.map_of_injective (f := algebraMap E.K (AdicCompletionAt (ProjectiveDimensionLeOneAt.ptK E P hP))) (RingHom.injective _)
  refine exChi _ hl ((Nat.card_congr (Equiv.subtypeEquivRight fun z =>
    (Polynomial.mem_nthRootsFinset hl.pos (1 : AdicCompletionAt (ProjectiveDimensionLeOneAt.ptK E P hP)) (x := z)).symm)).trans ?_) ?_
  · rw [Nat.card_eq_finsetCard]; exact hζ'.card_nthRootsFinset
  · exact fun h => hlP ((nat_mem_under E.K P l).1 h)
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
variable {l : ℕ} {E : Dat l} {k M M' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k}
  {Q : Finset (Ideal AlgebraicIntegers₂)} (hQ : Reps E.F Q) {O : Obj E}
def wF (hS : Setup l E.F k M M' a a' B E.T) (P : Ideal AlgebraicIntegers₂) : IdelicClassFields.Pl E.K :=
  if hP : P ∈ Q then auxiliaryPlace hQ ⟨P, hP⟩ else E.y ⟨_, hS.ne.choose_spec⟩
theorem wF_eq (hS : Setup l E.F k M M' a a' B E.T) {P : Ideal AlgebraicIntegers₂} (hP : P ∈ Q) :
    wF hQ hS P = auxiliaryPlace hQ ⟨P, hP⟩ := dif_pos hP
def toAdmissibleModule (h : Adm E a) (m : M) : AdmissibleModule E a h := m
theorem exists_kummer_lift_of_dualSelmer (h7 : T.DualZ) (hS : Setup l E.F k M M' a a' B E.T) (h : Adm E a) (hF : O.IsClassFormationData)
    (hQT : ∀ P ∈ Q, Out E.F E.T P) (e : Ideal AlgebraicIntegers₂ → M) (hcl : ∀ P ∈ Q, TC9.loc E.F P ≤ Gal (cyc l))
    (he : ∀ P ∈ Q, ∀ g ∈ TC9.loc E.F P, a g (e P) = e P)
    (hordK : ∀ P ∈ Q, ∀ g ∈ TC9.loc E.F P, ∃ n : ℕ, ¬ l ∣ n ∧ g ^ n ∈ Gal E.K)
    (χ : ∀ P : Q, LocalUnitGroup (auxiliaryPlace hQ P) →* Multiplicative (ZMod l))
    (hχ : ∀ P u, χ P u = 1 ↔ ∃ z : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ, (u : (AdicCompletionAt (auxiliaryPlace hQ P))ˣ) = z ^ l)
    (S : Finset (Gal E.F → AdmissibleModule E a h →+ Additive Qbˣ))
    (hSp : ∀ φ ∈ S, (∀ g g' m, φ (g * g') m = φ g m + g • φ g' (o (E.p g)⁻¹ • m)) ∧
      (∀ g m, l • φ g m = 0) ∧ ∀ m, ∃ (α : Additive Qbˣ) (b : ActionModule E.aK) (c : SpU E.p E.D O.ρ O.U) (y : SplittingModule O),
        l • α = kap E b ∧ (inJ E.p E.D O.ρ ∘ₗ O.κ) b = c - l • y ∧
        (∀ g, E.p g = 1 → φ g m = g • α - α) ∧
        ∀ P : Q, m ∈ (Submodule.span k {(e P.1 : AdmissibleModule E a h)}).toAddSubgroup → auxiliaryPlaceCharacter hQ hF hQT χ P c = 0) :
    S.card ≤ Nat.card (DualSelmerCocycles E.F a' E.T Q fun P => B (e P)) := by
  have hQw : ∀ P ∈ Q, P.IsMaximal ∧ Out E.F E.T P ∧ P.under (𝓞 E.K) = (wF hQ hS P).asIdeal :=
    fun P hP => ⟨hQ.1 P hP, hQT P hP, by rw [wF_eq hQ hS hP]; rfl⟩
  obtain ⟨Θ, H⟩ := h7 l E k M M' a a' B Q e (wF hQ hS) hS (fun g hg => h.triv g hg) hQw hcl he hordK
  extract_lets SD at H
  obtain ⟨hinj, hmaps⟩ := H
  have hfin := U.dualSelmerCocycles_finite (Q := Q) hS (fun P => B (e P))
  let S' : Finset (Gal E.F → M →+ Additive Qbˣ) := S
  have hsub : ((S' : Set (Gal E.F → M →+ Additive Qbˣ))) ⊆ SD := fun φ hφ => by
    obtain ⟨h1, h2, h3⟩ := hSp φ hφ
    refine ⟨fun g g' m => ?_, h2, fun m => ?_⟩
    · have e1 : o (E.p g)⁻¹ • toAdmissibleModule h m = toAdmissibleModule h ((a g)⁻¹ m) := by
        rw [← map_inv, AdmissibleModule.smul_p, Subgroup.coe_inv, a_inv h.hom g.2]; rfl
      have := congrArg (fun x : Additive Qbˣ => ((Additive.toMul x : Qbˣ) : Qb)) (h1 g g' (toAdmissibleModule h m))
      rw [e1] at this
      simp only [toMul_add, Units.val_mul, smul_val] at this
      exact this
    · obtain ⟨α, b, c, y, hα, hc, hg, hψ⟩ := h3 (toAdmissibleModule h m)
      refine ⟨Additive.toMul α, b.val, ?_, fun g hgK => ?_, fun v hv => ?_, fun P hP ⟨t, ht⟩ => ?_⟩
      · have := congrArg (fun x : Additive Qbˣ => ((Additive.toMul x : Qbˣ) : Qb)) hα
        simpa [kap_val] using this
      · have e2 := congrArg (fun x : Additive Qbˣ => ((Additive.toMul x : Qbˣ) : Qb)) (hg g (E.p_one.2 hgK))
        simp only [toMul_sub, Units.val_div_eq_div_val, smul_val] at e2
        exact (congrArg (· * ((Additive.toMul α : Qbˣ) : Qb)) e2).trans (div_mul_cancel₀ _ (Units.ne_zero _))
      · exact (U.exists_pow_of_kummer_character hF hv b c y hc).1
      · rw [wF_eq hQ hS hP]
        refine (U.exists_pow_of_kummer_character hF (smul_place_ne_auxiliaryPlace hQ hQT ⟨P, hP⟩) b c y hc).2 (χ ⟨P, hP⟩) (hχ ⟨P, hP⟩) (hψ ⟨P, hP⟩ ?_)
        change m ∈ Submodule.span k {e P}
        rw [ht]
        exact (Submodule.span k {e P}).smul_mem t (Submodule.subset_span (Set.mem_singleton _))
  rw [← Set.ncard_coe_finset, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard_of_injOn Θ (fun φ hφ => hmaps (hsub hφ)) (hinj.mono hsub) hfin
end AdmissibleGaloisModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A NumberField Filter Module
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace AdmissibleGaloisModule
theorem card_span_le {k M : Type} [Field k] [Finite k] [AddCommGroup M] [Module k M] (x : M) :
    Nat.card (Submodule.span k {x}).toAddSubgroup ≤ Nat.card k :=
  Nat.card_le_card_of_surjective (fun t : k => (⟨t • x, Submodule.smul_mem _ t (Submodule.subset_span rfl)⟩ :
    (Submodule.span k {x}).toAddSubgroup)) fun y => by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((Submodule.mem_toAddSubgroup _).1 y.2)
      exact ⟨t, Subtype.ext ht⟩
end AdmissibleGaloisModule
theorem gw (h1 : T.AlgebraicGreenbergWilesBound) (h2 : T.Build) (h3 : T.FormAll) (h4 : T.ObjEx) (_h5 : T.FinHom) (_h6 : T.RecipNeg)
    (h7 : T.DualZ) : GreenbergWilesFormula := by
  intro l F k M M' _ _ _ _ _ a a' B T Q e ρ t hS hQ hQT hcyc he hord hρ ht
  obtain ⟨E, rfl, rfl, hK⟩ := AdmissibleGaloisModule.exDat hS F hS.tr.1
    (fun g hg h' hh _ => mul_mem (mul_mem hg hh) (inv_mem hg)) (fun P _ _ => inf_le_right)
  have hl := hS.prime
  have : NeZero l := ⟨hl.ne_zero⟩
  have : Finite k := hS.fin
  have : Module.Finite k M := hS.fd
  have : CharP k l := (CharP.charP_iff_prime_eq_zero hl).2 hS.char
  have hA : AdmissibleGaloisModule.Adm E a := ⟨hS.hom, fun g hg => ((hK g (ProjectiveDimensionLeOneAt.gal_le hg)).1 hg).2.1⟩
  let O := (h4 l E).some
  have hF : O.IsClassFormationData := h3 l E O
  have hT := h2 l E.Γ (Gal E.F) E.p (ActionModule O.aX) (ActionModule O.aJ) (ActionModule E.aK) (IdelicClassFields.Pl E.K) E.T (InfinitePlace E.F) O.r O.Φ
    O.κ O.pr O.U E.D E.y O.ρ E.c hF (AdmissibleGaloisModule.dm O hF) (AdmissibleGaloisModule.boundaryDifferential_inclusion O hF) (AdmissibleGaloisModule.boundaryDifferential_localCocycle O hF)
  have hlM : ∀ m : AdmissibleGaloisModule.AdmissibleModule E a hA, l • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul k, hS.char, zero_smul]
  have hK' : ∀ g : Gal E.F, a g = 1 → (g : G) ∈ Gal (cyc (l ^ 2)) → (g : G) ∈ Gal E.K :=
    fun g ha hc => (hK g g.2).2 ⟨g.2, ha, hc⟩
  have hχex : ∀ P : Q, ∃ χ : LocalUnitGroup (AdmissibleGaloisModule.auxiliaryPlace hQ P) →* Multiplicative (ZMod l), Function.Surjective χ ∧
      ∀ u, χ u = 1 ↔ ∃ z : (AdicCompletionAt (AdmissibleGaloisModule.auxiliaryPlace hQ P))ˣ, (u : (AdicCompletionAt (AdmissibleGaloisModule.auxiliaryPlace hQ P))ˣ) = z ^ l := fun P =>
    AdmissibleGaloisModule.exChiQ E hl (hQ.1 P.1 P.2) (hS.ell P.1 (hQ.1 P.1 P.2) (hQT P.1 P.2))
  choose χ hχs hχk using hχex
  choose b₀ hb₀ using fun P => hχs P (Multiplicative.ofAdd 1)
  have hst : ∀ P : Q, ((Nat.card (MulAction.stabilizer E.Γ (AdmissibleGaloisModule.auxiliaryPlace hQ P)) : k) ≠ 0) := fun P => by
    rw [Ne, CharP.cast_eq_zero_iff k l]
    exact AdmissibleGaloisModule.not_dvd_card_place_stabilizer E hl hS.hom hK' (hQ.1 P.1 P.2) (hcyc P.1 P.2) (hord P.1 P.2)
  have A := h1 l E.Γ (AdmissibleGaloisModule.BoundaryModule O) (AdmissibleGaloisModule.SplittingModule O) (ActionModule E.aK) (SpU E.p E.D O.ρ O.U) (AdmissibleGaloisModule.dm O hF)
    (inJ E.p E.D O.ρ ∘ₗ O.κ) (AdmissibleGaloisModule.AdmissibleModule E a hA) (Gal E.F) (Additive Qbˣ) Q E.p (AdmissibleGaloisModule.kap E)
    (AdmissibleGaloisModule.auxiliaryPlaceCharacter hQ hF hQT χ) (fun P => (Submodule.span k {e P.1}).toAddSubgroup) hT hlM E.p_surj
    (AdmissibleGaloisModule.kap_inj E) (AdmissibleGaloisModule.kap_eqv E) (AdmissibleGaloisModule.kap_fix E) (AdmissibleGaloisModule.kap_root E hl.pos) (AdmissibleGaloisModule.card_mu hl) (AdmissibleGaloisModule.kap_mu E)
  extract_lets Sel at A
  obtain ⟨hSelfin, S, hSp, hSel⟩ := A
  have hsel := fun z (hz : z ∈ U.FrQ E a Q e) =>
    AdmissibleGaloisModule.exists_hom_of_selmer_cocycle hQ hA hF hQT hlM e χ (fun P u hu => (hχk P u).1 hu) b₀ hb₀ hst z hz
  let Fz : (Gal E.F → M) × (E.T ⊕ InfinitePlace E.F → M) → (AdmissibleGaloisModule.BoundaryModule O →ₗ[IntGroupRing E.Γ] AdmissibleGaloisModule.AdmissibleModule E a hA) :=
    fun z => if hz : z ∈ U.FrQ E a Q e then (hsel z hz).choose else 0
  have hFz : ∀ z (hz : z ∈ U.FrQ E a Q e), Fz z = (hsel z hz).choose := fun z hz => dif_pos hz
  have h8 : Nat.card (U.FrQ E a Q e) ≤ Sel.ncard := by
    rw [Nat.card_coe_set_eq]
    refine Set.ncard_le_ncard_of_injOn Fz (fun z hz => ?_) (fun z hz z' hz' e => ?_) hSelfin
    · rw [hFz z hz]; exact (hsel z hz).choose_spec.2
    · have := congrArg (AdmissibleGaloisModule.dat hA) e
      rw [hFz z hz, hFz z' hz', (hsel z hz).choose_spec.1, (hsel z' hz').choose_spec.1] at this
      exact this
  have h9 : ∏ P : Q, Nat.card (Submodule.span k {e P.1}).toAddSubgroup ≤ Nat.card k ^ Q.card := by
    rw [← Fintype.card_coe Q]
    exact Finset.prod_le_pow_card _ _ _ fun P _ => AdmissibleGaloisModule.card_span_le _
  have hcl : ∀ P ∈ Q, TC9.loc E.F P ≤ Gal (cyc l) := fun P hP g hg =>
    mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 (hcyc P hP hg) z (by rw [pow_two, pow_mul, hz, one_pow])
  have hordK : ∀ P ∈ Q, ∀ g ∈ TC9.loc E.F P, ∃ n : ℕ, ¬ l ∣ n ∧ g ^ n ∈ Gal E.K := fun P hP g hg => by
    obtain ⟨n, hn, han⟩ := hord P hP g hg
    refine ⟨n, hn, ?_⟩
    have := hK' (⟨g, hg.2⟩ ^ n) (by rw [AdmissibleGaloisModule.a_pow hS.hom, han])
      (by rw [Subgroup.coe_pow]; exact pow_mem (hcyc P hP hg) n)
    simpa using this
  have h10 := AdmissibleGaloisModule.exists_kummer_lift_of_dualSelmer hQ h7 hS hA hF hQT e hcl he hordK χ hχk S hSp
  have h11 := U.card_pow_finrank_selmerCocyclePairs_add_le hS hQ e hcyc hρ ht
  have h12 := U.card_dualSelmerCocycles (Q := Q) hS (fun P => B (e P))
  refine ⟨U.finite_span_selmerCocyclePairs hS hQ e, U.finite_span_dualSelmerCocycles hS _, ?_⟩
  have hk : 1 < Nat.card k := Finite.one_lt_card
  have h13 := h11.trans (h8.trans (hSel.trans (Nat.mul_le_mul h9 (h10.trans h12.le))))
  rw [← pow_add] at h13
  have := (Nat.pow_le_pow_iff_right hk).1 h13
  omega
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
variable {Γ : Type} [Group Γ]
theorem coeff_o (g h : Γ) : (o g).coeff h = if g = h then 1 else 0 := by
  simp [o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem coeff_o_mul (g : Γ) (x : IntGroupRing Γ) (h : Γ) : (o g * x).coeff h = x.coeff (g⁻¹ * h) := by
  simp [o, MonoidAlgebra.of_apply]
theorem coeff_mul_o (x : IntGroupRing Γ) (g h : Γ) : (x * o g).coeff h = x.coeff (h * g⁻¹) := by
  simp [o, MonoidAlgebra.of_apply]
theorem coeff_o_smul (g : Γ) (x : IntGroupRing Γ) (h : Γ) : (o g • x).coeff h = x.coeff (g⁻¹ * h) :=
  coeff_o_mul g x h
theorem groupRing_ext_coeff {x y : IntGroupRing Γ} (h : ∀ γ, x.coeff γ = y.coeff γ) : x = y :=
  MonoidAlgebra.coeff_injective (Finsupp.ext h)
theorem coeff_add' (x y : IntGroupRing Γ) (γ : Γ) : (x + y).coeff γ = x.coeff γ + y.coeff γ := rfl
theorem coeff_sub' (x y : IntGroupRing Γ) (γ : Γ) : (x - y).coeff γ = x.coeff γ - y.coeff γ := rfl
theorem coeff_zsmul (n : ℤ) (x : IntGroupRing Γ) (γ : Γ) : (n • x).coeff γ = n * x.coeff γ := by
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
theorem coeff_one' (γ : Γ) : (1 : IntGroupRing Γ).coeff γ = if (1 : Γ) = γ then 1 else 0 := by
  rw [← map_one (o (Γ := Γ)), coeff_o]
variable [Fintype Γ]
theorem groupRing_coeff_finset_sum {ι : Type} (s : Finset ι) (f : ι → IntGroupRing Γ) (γ : Γ) : (∑ g ∈ s, f g).coeff γ = ∑ g ∈ s, (f g).coeff γ := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
theorem coeff_sum_o (s : Finset Γ) (c : Γ → ℤ) (γ : Γ) :
    (∑ g ∈ s, c g • o g).coeff γ = if γ ∈ s then c γ else 0 := by
  rw [groupRing_coeff_finset_sum]
  simp only [coeff_zsmul, coeff_o, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
def RightFixedSubmodule (δ : Γ) : Submodule (IntGroupRing Γ) (IntGroupRing Γ) where
  carrier := {x | x * o δ = x}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq] at *; rw [add_mul, hx, hy]
  zero_mem' := by simp
  smul_mem' c x hx := by simp only [Set.mem_ofPred_eq, smul_eq_mul] at *; rw [mul_assoc, hx]
theorem mem_Ad {δ : Γ} {x : IntGroupRing Γ} : x ∈ RightFixedSubmodule δ ↔ x * o δ = x := Iff.rfl
def ord (g : Γ) : ℕ := (Fintype.equivFin Γ g : ℕ)
theorem ord_inj {g h : Γ} (e : ord g = ord h) : g = h :=
  (Fintype.equivFin Γ).injective (Fin.ext e)
section
variable {δ : Γ}
def half (x : IntGroupRing Γ) : IntGroupRing Γ := ∑ g ∈ Finset.univ.filter (fun g : Γ => ord g < ord (g * δ)), x.coeff g • o g
theorem coeff_half (x : IntGroupRing Γ) (γ : Γ) :
    (half (δ := δ) x).coeff γ = if ord γ < ord (γ * δ) then x.coeff γ else 0 := by
  rw [half, coeff_sum_o]; simp
variable (hδ : δ * δ = 1) (hδ1 : δ ≠ 1)
include hδ
theorem inv_d : δ⁻¹ = δ := inv_eq_of_mul_eq_one_right hδ
theorem mul_d_d (g : Γ) : g * δ * δ = g := by rw [mul_assoc, hδ, mul_one]
include hδ1
theorem ne_d (g : Γ) : g ≠ g * δ := fun h => hδ1 (by simpa using h)
theorem ad_eq {x : IntGroupRing Γ} (hx : x ∈ RightFixedSubmodule δ) : x = half (δ := δ) x * (1 + o δ) := by
  refine groupRing_ext_coeff fun γ => ?_
  have hc : x.coeff (γ * δ) = x.coeff γ := by
    have := congrArg (fun z : IntGroupRing Γ => z.coeff γ) (mem_Ad.1 hx)
    simp only [coeff_mul_o, inv_d hδ] at this; exact this
  rw [mul_add, mul_one, coeff_add', coeff_mul_o, inv_d hδ, coeff_half, coeff_half, mul_d_d hδ, hc]
  have hne : ord γ ≠ ord (γ * δ) := fun e => ne_d hδ hδ1 γ (ord_inj e)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
  · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add]
theorem ker_eq {x : IntGroupRing Γ} (hx : x * (1 + o δ) = 0) : x = half (δ := δ) x * (1 - o δ) := by
  refine groupRing_ext_coeff fun γ => ?_
  have hc : x.coeff (γ * δ) = - x.coeff γ := by
    have := congrArg (fun z : IntGroupRing Γ => z.coeff γ) hx
    simp only [mul_add, mul_one, coeff_add', coeff_mul_o, inv_d hδ] at this
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    linarith
  rw [mul_sub, mul_one, coeff_sub', coeff_mul_o, inv_d hδ, coeff_half, coeff_half, mul_d_d hδ, hc]
  have hne : ord γ ≠ ord (γ * δ) := fun e => ne_d hδ hδ1 γ (ord_inj e)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), sub_zero]
  · rw [if_neg (not_lt.2 h.le), if_pos h, zero_sub, neg_neg]
end
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open MulAction Finset
variable {Γ : Type} [Group Γ] [Fintype Γ] {δ : Γ}
theorem mem_zpowers_involution_iff (hδ : δ * δ = 1) {g : Γ} : g ∈ Subgroup.zpowers δ ↔ g = 1 ∨ g = δ := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      simp only [zpow_add, zpow_one] at ih ⊢
      rcases ih with h | h <;> rw [h] <;> simp [hδ]
    | pred n ih =>
      simp only [zpow_sub, zpow_one, inv_d hδ] at ih ⊢
      rcases ih with h | h <;> rw [h] <;> simp [hδ]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
abbrev ZpowersCosets (δ : Γ) : Type := Γ ⧸ Subgroup.zpowers δ
theorem coset_eq (hδ : δ * δ = 1) (a b : Γ) : ((a : ZpowersCosets δ) = (b : ZpowersCosets δ)) ↔ b = a ∨ b = a * δ := by
  rw [QuotientGroup.eq, mem_zpowers_involution_iff hδ]
  constructor
  · rintro (h | h)
    · left; rw [inv_mul_eq_one] at h; exact h.symm
    · right; rw [← h]; group
  · rintro (rfl | rfl)
    · left; group
    · right; group
theorem smul_mk (g γ : Γ) : g • (γ : ZpowersCosets δ) = ((g * γ : Γ) : ZpowersCosets δ) := rfl
def prL (y : ZpowersCosets δ) : IntGroupRing Γ →+ IntGroupRing Γ :=
  AddMonoidHom.mk' (fun x => ∑ g ∈ univ.filter (fun g : Γ => (g : ZpowersCosets δ) = y), x.coeff g • o g)
    fun x x' => by simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, sum_add_distrib]
theorem coeff_cosetProjection (y : ZpowersCosets δ) (x : IntGroupRing Γ) (γ : Γ) :
    (prL y x).coeff γ = if (γ : ZpowersCosets δ) = y then x.coeff γ else 0 := by
  change (∑ g ∈ univ.filter (fun g : Γ => (g : ZpowersCosets δ) = y), x.coeff g • o g).coeff γ = _
  rw [coeff_sum_o]; simp
theorem smul_cosetProjection (g : Γ) (y : ZpowersCosets δ) (x : IntGroupRing Γ) : o g • prL y x = prL (g • y) (o g • x) := by
  refine groupRing_ext_coeff fun h => ?_
  rw [coeff_o_smul, coeff_cosetProjection, coeff_cosetProjection, coeff_o_smul]
  have : ((g⁻¹ * h : Γ) : ZpowersCosets δ) = y ↔ (h : ZpowersCosets δ) = g • y := by
    rw [← smul_mk, inv_smul_eq_iff]
  by_cases e : (h : ZpowersCosets δ) = g • y
  · rw [if_pos (this.2 e), if_pos e]
  · rw [if_neg (fun e' => e (this.1 e')), if_neg e]
theorem cosetProjection_idempotent (y : ZpowersCosets δ) (x : IntGroupRing Γ) : prL y (prL y x) = prL y x :=
  groupRing_ext_coeff fun h => by rw [coeff_cosetProjection, coeff_cosetProjection]; split_ifs <;> rfl
theorem cosetProjection_orthogonal {y y' : ZpowersCosets δ} (hne : y ≠ y') (x : IntGroupRing Γ) : prL y (prL y' x) = 0 :=
  groupRing_ext_coeff fun h => by
    rw [coeff_cosetProjection, coeff_cosetProjection, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.symm.trans h2) hne
theorem coeff_cosetProjection_self (x : IntGroupRing Γ) (γ : Γ) : (prL (γ : ZpowersCosets δ) x).coeff γ = x.coeff γ := by
  rw [coeff_cosetProjection, if_pos rfl]
theorem coeff_Ad (hδ : δ * δ = 1) {x : IntGroupRing Γ} (hx : x ∈ RightFixedSubmodule δ) (γ : Γ) : x.coeff (γ * δ) = x.coeff γ := by
  have := congrArg (fun z : IntGroupRing Γ => z.coeff γ) (mem_Ad.1 hx)
  simp only [coeff_mul_o, inv_d hδ] at this; exact this
theorem cosetProjection_mem_rightFixedSubmodule (hδ : δ * δ = 1) (y : ZpowersCosets δ) {x : IntGroupRing Γ} (hx : x ∈ RightFixedSubmodule δ) : prL y x ∈ RightFixedSubmodule δ := by
  refine mem_Ad.2 (groupRing_ext_coeff fun h => ?_)
  rw [coeff_mul_o, inv_d hδ, coeff_cosetProjection, coeff_cosetProjection, coeff_Ad hδ hx]
  have : ((h * δ : Γ) : ZpowersCosets δ) = (h : ZpowersCosets δ) := ((coset_eq hδ h (h * δ)).2 (Or.inr rfl)).symm
  rw [this]
theorem fix_stab (hδ : δ * δ = 1) (y : ZpowersCosets δ) {x : IntGroupRing Γ} (hx : x ∈ RightFixedSubmodule δ) (hy : prL y x = x) {g : Γ}
    (hg : g • y = y) : o g • x = x := by
  refine groupRing_ext_coeff fun h => ?_
  rw [coeff_o_smul, ← hy, coeff_cosetProjection, coeff_cosetProjection]
  have e1 : ((g⁻¹ * h : Γ) : ZpowersCosets δ) = g⁻¹ • (h : ZpowersCosets δ) := rfl
  have e2 : g⁻¹ • y = y := inv_smul_eq_iff.2 hg.symm
  by_cases hh : (h : ZpowersCosets δ) = y
  · have h3 : ((g⁻¹ * h : Γ) : ZpowersCosets δ) = y := by rw [e1, hh, e2]
    rw [if_pos h3, if_pos hh]
    rcases (coset_eq hδ h (g⁻¹ * h)).1 (hh.trans h3.symm) with e | e
    · rw [e]
    · rw [e, coeff_Ad hδ hx]
  · have h3 : ((g⁻¹ * h : Γ) : ZpowersCosets δ) ≠ y := by
      rw [e1]; intro e; exact hh (by rw [← hg, ← e, smul_inv_smul])
    rw [if_neg h3, if_neg hh]
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open MulAction Finset NBGluingOverComponents
variable {Γ : Type} [Group Γ] [Fintype Γ] {δ : Γ}
theorem part1' {A Y : Type} [AddCommGroup A] [Module (IntGroupRing Γ) A] [MulAction Γ Y] {pr : Y → A →+ A}
    (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a))
    (sep : ∀ a, (∀ y, pr y a = 0) → a = 0)
    (glue : ∀ f : Y → A, (∀ y, pr y (f y) = f y) → ∃ a, ∀ y, pr y a = f y) (P : Subgroup Γ)
    (a : A) (ha : ∀ g ∈ P, o g • a = a)
    (hI : ∀ y, ∃ b, pr y b = b ∧ pr y a = SubgroupNormElement (P ⊓ stabilizer Γ y) • b) : ∃ b, a = SubgroupNormElement P • b := by
  obtain ⟨rep, e, he, hr⟩ := exists_rep P Y
  choose b0 hb1 hb2 using hI
  obtain ⟨b, hb⟩ := glue (fun y => if rep y = y then b0 y else 0) (fun y => by
    split_ifs
    · exact hb1 y
    · exact map_zero _)
  refine ⟨b, eq_of_forall_projection_eq pr sep fun y => ?_⟩
  have hz : ∀ y, rep y ≠ y → pr y b = 0 := fun y hy => by rw [hb, if_neg hy]
  rw [projection_normElement_smul_of_supported_on_reps h1 he hr y b hz, hb (rep y), if_pos (rep_rep he hr y), ← hb2, h1, ha _ (he y).1,
    (he y).2]
section
variable (hδ : δ * δ = 1)
def prA (y : ZpowersCosets δ) : RightFixedSubmodule δ →+ RightFixedSubmodule δ :=
  AddMonoidHom.mk' (fun a => ⟨prL y a, cosetProjection_mem_rightFixedSubmodule hδ y a.2⟩) fun a b => Subtype.ext (map_add (prL y) (a : IntGroupRing Γ) b)
theorem coe_fixedCosetProjection (y : ZpowersCosets δ) (a : RightFixedSubmodule δ) : ((prA hδ y a : RightFixedSubmodule δ) : IntGroupRing Γ) = prL y a := rfl
theorem smul_fixedCosetProjection (g : Γ) (y : ZpowersCosets δ) (a : RightFixedSubmodule δ) : o g • prA hδ y a = prA hδ (g • y) (o g • a) :=
  Subtype.ext (by rw [Submodule.coe_smul, coe_fixedCosetProjection, coe_fixedCosetProjection, Submodule.coe_smul]; exact smul_cosetProjection g y a)
theorem fixedCosetProjection_idempotent (y : ZpowersCosets δ) (a : RightFixedSubmodule δ) : prA hδ y (prA hδ y a) = prA hδ y a :=
  Subtype.ext (cosetProjection_idempotent y a)
theorem eq_zero_of_forall_fixedCosetProjection_zero (a : RightFixedSubmodule δ) (h : ∀ y, prA hδ y a = 0) : a = 0 :=
  Subtype.ext (groupRing_ext_coeff fun γ => by
    have := congrArg (fun z : RightFixedSubmodule δ => (z : IntGroupRing Γ).coeff γ) (h (γ : ZpowersCosets δ))
    simp only [coe_fixedCosetProjection, coeff_cosetProjection_self] at this
    exact this)
theorem exists_glue_fixedCosetProjection (f : ZpowersCosets δ → RightFixedSubmodule δ) (hf : ∀ y, prA hδ y (f y) = f y) :
    ∃ a, ∀ y, prA hδ y a = f y := by
  refine ⟨∑ y, f y, fun y => ?_⟩
  rw [map_sum, Finset.sum_eq_single y]
  · exact hf y
  · intro y' _ hne
    rw [← hf y']
    exact Subtype.ext (cosetProjection_orthogonal (Ne.symm hne) _)
  · intro h; exact absurd (mem_univ y) h
include hδ in
theorem mem_stab (γ g : Γ) : g ∈ stabilizer Γ (γ : ZpowersCosets δ) ↔ g = 1 ∨ g = γ * δ * γ⁻¹ := by
  rw [mem_stabilizer_iff, smul_mk, coset_eq hδ]
  refine or_congr ⟨fun h => by simpa using h.symm, fun h => by rw [h, one_mul]⟩ ⟨fun h => ?_, fun h => ?_⟩
  · calc g = g * γ * δ * δ * γ⁻¹ := by rw [mul_d_d hδ, mul_inv_cancel_right]
      _ = γ * δ * γ⁻¹ := by rw [← h]
  · subst h; simp [mul_assoc, hδ]
end
variable (hδ : δ * δ = 1) (hδ1 : δ ≠ 1)
include hδ hδ1
theorem R1 (P : Subgroup Γ) {x : IntGroupRing Γ} (hx : x ∈ RightFixedSubmodule δ) (hN : SubgroupNormElement P • x = 0) :
    x ∈ AddSubgroup.closure {z | ∃ g ∈ P, ∃ ν : IntGroupRing Γ, z = o g • (ν * (1 + o δ)) - ν * (1 + o δ)} := by
  have key := part2 (smul_fixedCosetProjection hδ) (fixedCosetProjection_idempotent hδ) (eq_zero_of_forall_fixedCosetProjection_zero hδ) (exists_glue_fixedCosetProjection hδ) P (fun y a ha hNa => by
    have hfix : ∀ g ∈ P ⊓ stabilizer Γ y, o g • a = a := fun g hg => Subtype.ext (by
      rw [Submodule.coe_smul]
      exact fix_stab hδ y a.2 (congrArg Subtype.val ha) (mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hg).2))
    rw [TateCohomologyVanishing.normElement_smul_of_fixed hfix] at hNa
    have h3 : Nat.card ↥(P ⊓ stabilizer Γ y) • (a : IntGroupRing Γ) = 0 := by
      have := congrArg Subtype.val hNa; simpa using this
    have h4 : a = 0 := Subtype.ext (TateCohomologyVanishing.intGroupRing_eq_zero_of_nsmul_eq_zero Nat.card_pos.ne' _ h3)
    rw [h4]; exact zero_mem _) ⟨x, hx⟩ (Subtype.ext (by rw [Submodule.coe_smul]; exact hN))
  have key' : ∀ a : RightFixedSubmodule δ, a ∈ AddSubgroup.closure {x | ∃ g ∈ P, ∃ b : RightFixedSubmodule δ, x = o g • b - b} →
      (a : IntGroupRing Γ) ∈ AddSubgroup.closure
        {z | ∃ g ∈ P, ∃ ν : IntGroupRing Γ, z = o g • (ν * (1 + o δ)) - ν * (1 + o δ)} := fun a ha => by
    induction ha using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨g, hg, b, rfl⟩ := hz
      refine AddSubgroup.subset_closure ⟨g, hg, half (δ := δ) b, ?_⟩
      rw [← ad_eq hδ hδ1 b.2, Submodule.coe_sub, Submodule.coe_smul]
    | zero => exact zero_mem _
    | add a b _ _ ha hb => rw [Submodule.coe_add]; exact add_mem ha hb
    | neg a _ ha => rw [Submodule.coe_neg]; exact neg_mem ha
  exact key' _ key
theorem conj_ne (γ : Γ) : γ * δ * γ⁻¹ ≠ 1 := fun h => hδ1 (by
  have := congrArg (fun z => γ⁻¹ * z * γ) h
  simpa [mul_assoc] using this)
theorem R0 (P : Subgroup Γ) {x : IntGroupRing Γ} (hx : x ∈ RightFixedSubmodule δ) (hP : ∀ g ∈ P, o g • x = x)
    (hev : ∀ γ : Γ, γ * δ * γ⁻¹ ∈ P → (2 : ℤ) ∣ x.coeff γ) : ∃ ν, x = SubgroupNormElement P • (ν * (1 + o δ)) := by
  have hI : ∀ y, ∃ b, prA hδ y b = b ∧ prA hδ y ⟨x, hx⟩ = SubgroupNormElement (P ⊓ stabilizer Γ y) • b := by
    intro y
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective y
    by_cases hc : γ * δ * γ⁻¹ ∈ P
    · have hfilt : univ.filter (· ∈ P ⊓ stabilizer Γ (γ : ZpowersCosets δ)) = {1, γ * δ * γ⁻¹} := by
        ext g
        rw [mem_filter, mem_insert, mem_singleton, Subgroup.mem_inf, mem_stab hδ]
        simp only [mem_univ, true_and]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl)
          · exact ⟨one_mem _, Or.inl rfl⟩
          · exact ⟨hc, Or.inr rfl⟩
      let hv : IntGroupRing Γ := ∑ g ∈ univ, (x.coeff g / 2) • o g
      have hvc : ∀ h, hv.coeff h = x.coeff h / 2 := fun h => by
        simp only [hv]; rw [coeff_sum_o, if_pos (mem_univ h)]
      have hvm : hv ∈ RightFixedSubmodule δ :=
        mem_Ad.2 (groupRing_ext_coeff fun h => by rw [coeff_mul_o, inv_d hδ, hvc, hvc, coeff_Ad hδ hx])
      refine ⟨prA hδ γ ⟨hv, hvm⟩, fixedCosetProjection_idempotent hδ _ _, Subtype.ext ?_⟩
      have hfx : o (γ * δ * γ⁻¹) • prL (γ : ZpowersCosets δ) hv = prL (γ : ZpowersCosets δ) hv :=
        fix_stab hδ _ (cosetProjection_mem_rightFixedSubmodule hδ _ hvm) (cosetProjection_idempotent _ _)
          (mem_stabilizer_iff.1 ((mem_stab hδ γ _).2 (Or.inr rfl)))
      rw [Submodule.coe_smul, SubgroupNormElement, hfilt, sum_pair (conj_ne hδ hδ1 γ).symm, add_smul, map_one, one_smul,
        coe_fixedCosetProjection, coe_fixedCosetProjection, hfx]
      refine groupRing_ext_coeff fun h => ?_
      rw [coeff_add', coeff_cosetProjection, coeff_cosetProjection]
      dsimp only
      split_ifs with hh
      · have h2 : (2 : ℤ) ∣ x.coeff h := by
          rcases (coset_eq hδ h γ).1 hh with e | e
          · rw [← e]; exact hev γ hc
          · have : h = γ * δ := by rw [e, mul_d_d hδ]
            rw [this, coeff_Ad hδ hx]; exact hev γ hc
        rw [hvc]
        obtain ⟨k, hk⟩ := h2
        rw [hk]; omega
      · rfl
    · have hfilt : univ.filter (· ∈ P ⊓ stabilizer Γ (γ : ZpowersCosets δ)) = {1} := by
        ext g
        rw [mem_filter, mem_singleton, Subgroup.mem_inf, mem_stab hδ]
        simp only [mem_univ, true_and]
        constructor
        · rintro ⟨hg, h | h⟩
          · exact h
          · exact absurd (h ▸ hg) hc
        · rintro rfl; exact ⟨one_mem _, Or.inl rfl⟩
      refine ⟨prA hδ γ ⟨x, hx⟩, fixedCosetProjection_idempotent hδ _ _, ?_⟩
      rw [SubgroupNormElement, hfilt, sum_singleton, map_one, one_smul]
  obtain ⟨b, hb⟩ := part1' (smul_fixedCosetProjection hδ) (eq_zero_of_forall_fixedCosetProjection_zero hδ) (exists_glue_fixedCosetProjection hδ) P ⟨x, hx⟩
    (fun g hg => Subtype.ext (by rw [Submodule.coe_smul]; exact hP g hg)) hI
  refine ⟨half (δ := δ) b, ?_⟩
  rw [← ad_eq hδ hδ1 b.2]
  have := congrArg Subtype.val hb
  rwa [Submodule.coe_smul] at this
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
variable {Γ H X R M : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T] [AddCommGroup M]
variable (p r c T) in
def ιB : SpG p r →ₗ[IntGroupRing Γ] BB p r c T := (SplittingRelationSubmodule p r c T).mkQ ∘ₗ LinearMap.inl _ _ _
theorem splittingToBoundary_globalCocycle (g : H) : ιB p r c T (dG p r g) = bd p r c T g := rfl
theorem mk_eq (s : SpG p r) (v : T ⊕ R → IntGroupRing Γ) :
    (SplittingRelationSubmodule p r c T).mkQ (s, v) = ιB p r c T s + ∑ t, v t • bb p r c T t := by
  rw [show (s, v) = (s, 0) + (0, v) by simp, map_add]
  congr 1
  rw [show ((0 : SpG p r), v) = ∑ t, v t • (0, Pi.single t 1) by
    ext1
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      simp only [Prod.smul_snd, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single], map_sum]
  simp only [map_smul]; rfl
theorem comp_ιB {N : Type} [AddCommGroup N] [Module (IntGroupRing Γ) N] (F : BB p r c T →ₗ[IntGroupRing Γ] N)
    (h0 : ∀ a, F (bX p r c T a) = 0) (h1 : ∀ g, F (bd p r c T g) = 0) (s : SpG p r) :
    F (ιB p r c T s) = 0 := by
  have : F ∘ₗ ιB p r c T = 0 := Sp.ext (fun a => h0 a) (fun _ g => h1 g.1)
  exact LinearMap.congr_fun this s
variable (p r c T) in
def boundaryAugmentation : BB p r c T →ₗ[IntGroupRing Γ] IntGroupRing Γ :=
  BB.lift 0 (fun g => o (p g) - 1) (Sum.elim 0 1)
    (fun g h => by simp only [map_mul, smul_eq_mul, mul_sub, mul_one]; abel)
    (fun n h => by simp [h]) (fun j => by simp)
theorem boundaryAugmentation_inclusion (a : X) : boundaryAugmentation p r c T (bX p r c T a) = 0 := BB.boundaryLift_inclusion _ _ _ _ _ _ a
theorem boundaryAugmentation_cocycle (g : H) : boundaryAugmentation p r c T (bd p r c T g) = o (p g) - 1 := BB.lift_bd _ _ _ _ _ _ g
variable (p r c T) in
def qT (i : T) : BB p r c T →ₗ[IntGroupRing Γ] IntGroupRing Γ :=
  BB.lift 0 0 (fun s => if s = Sum.inl i then 1 else 0) (fun g h => by simp) (fun n h => by simp)
    (fun j => by simp)
theorem finitePlaceCoordinate_inclusion (i : T) (a : X) : qT p r c T i (bX p r c T a) = 0 := BB.boundaryLift_inclusion _ _ _ _ _ _ a
theorem finitePlaceCoordinate_cocycle (i : T) (g : H) : qT p r c T i (bd p r c T g) = 0 := BB.lift_bd _ _ _ _ _ _ g
theorem finitePlaceCoordinate_generator (i : T) (s : T ⊕ R) : qT p r c T i (bb p r c T s) = if s = Sum.inl i then 1 else 0 :=
  BB.boundaryLift_generator _ _ _ _ _ _ _
variable (p r c T) in
def qj (hc2 : ∀ j, c j * c j = 1) (j : R) : BB p r c T →ₗ[IntGroupRing Γ] IntGroupRing Γ :=
  BB.lift 0 0 (fun s => if s = Sum.inr j then 1 + o (p (c j)) else 0) (fun g h => by simp)
    (fun n h => by simp) (fun j' => by
      split_ifs with hj
      · cases hj
        rw [smul_eq_mul, sub_mul, mul_add, mul_one, one_mul, ← map_mul, ← map_mul p, hc2, map_one, map_one]
        simp only [LinearMap.zero_apply, Pi.zero_apply]
        abel
      · simp)
theorem realPlaceCoordinate_inclusion (hc2 : ∀ j, c j * c j = 1) (j : R) (a : X) : qj p r c T hc2 j (bX p r c T a) = 0 :=
  BB.boundaryLift_inclusion _ _ _ _ _ _ a
theorem realPlaceCoordinate_cocycle (hc2 : ∀ j, c j * c j = 1) (j : R) (g : H) : qj p r c T hc2 j (bd p r c T g) = 0 :=
  BB.lift_bd _ _ _ _ _ _ g
theorem realPlaceCoordinate_generator (hc2 : ∀ j, c j * c j = 1) (j : R) (s : T ⊕ R) :
    qj p r c T hc2 j (bb p r c T s) = if s = Sum.inr j then 1 + o (p (c j)) else 0 :=
  BB.boundaryLift_generator _ _ _ _ _ _ _
theorem finitePlaceCoordinate_mkQ (i : T) (s : SpG p r) (v : T ⊕ R → IntGroupRing Γ) :
    qT p r c T i ((SplittingRelationSubmodule p r c T).mkQ (s, v)) = v (Sum.inl i) := by
  rw [mk_eq, map_add, comp_ιB _ (finitePlaceCoordinate_inclusion i) (finitePlaceCoordinate_cocycle i), zero_add, map_sum]
  simp only [map_smul, finitePlaceCoordinate_generator, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp
theorem realPlaceCoordinate_mkQ (hc2 : ∀ j, c j * c j = 1) (j : R) (s : SpG p r) (v : T ⊕ R → IntGroupRing Γ) :
    qj p r c T hc2 j ((SplittingRelationSubmodule p r c T).mkQ (s, v)) = v (Sum.inr j) * (1 + o (p (c j))) := by
  rw [mk_eq, map_add, comp_ιB _ (realPlaceCoordinate_inclusion hc2 j) (realPlaceCoordinate_cocycle hc2 j), zero_add, map_sum]
  simp only [map_smul, realPlaceCoordinate_generator, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']; simp
theorem realPlaceCoordinate_mem_rightFixedSubmodule (hc2 : ∀ j, c j * c j = 1) (j : R) (b : BB p r c T) :
    qj p r c T hc2 j b ∈ RightFixedSubmodule (p (c j)) := by
  obtain ⟨⟨s, v⟩, rfl⟩ := (SplittingRelationSubmodule p r c T).mkQ_surjective b
  rw [realPlaceCoordinate_mkQ, mem_Ad, mul_assoc, add_mul, one_mul, ← map_mul, ← map_mul p, hc2, map_one, map_one,
    add_comm (o _)]
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
variable {Γ H X R M : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T] [AddCommGroup M]
theorem mem_range_of_projections_eq_zero (hc2 : ∀ j, c j * c j = 1) (hne : ∀ j, p (c j) ≠ 1) (b : BB p r c T)
    (hT : ∀ i, qT p r c T i b = 0) (hR : ∀ j, qj p r c T hc2 j b = 0) :
    b ∈ LinearMap.range (ιB p r c T) := by
  obtain ⟨⟨s, v⟩, rfl⟩ := (SplittingRelationSubmodule p r c T).mkQ_surjective b
  rw [mk_eq]
  refine add_mem ⟨s, rfl⟩ (sum_mem fun t _ => ?_)
  rcases t with i | j
  · rw [← finitePlaceCoordinate_mkQ (c := c) i s v, hT i, zero_smul]; exact zero_mem _
  · have h0 : v (Sum.inr j) * (1 + o (p (c j))) = 0 := by rw [← realPlaceCoordinate_mkQ hc2 j s v]; exact hR j
    have hδ : p (c j) * p (c j) = 1 := by rw [← map_mul, hc2, map_one]
    rw [ker_eq hδ (hne j) h0]
    refine ⟨-(half (δ := p (c j)) (v (Sum.inr j)) • dG p r (c j)), ?_⟩
    rw [map_neg, map_smul, splittingToBoundary_globalCocycle, bd_c, smul_smul, ← neg_smul]
    congr 1
    rw [mul_sub, mul_sub, mul_one, neg_sub]
theorem boundaryModule_mem_addSubgroup_of_generators (V : AddSubgroup (BB p r c T)) (h0 : ∀ a, bX p r c T a ∈ V)
    (h1 : ∀ (γ : Γ) g, o γ • bd p r c T g ∈ V) (h2 : ∀ (γ : Γ) s, o γ • bb p r c T s ∈ V) (z) : z ∈ V := by
  let V' : Submodule (IntGroupRing Γ) (BB p r c T) := mkSub (⨅ γ : Γ, V.comap (DistribSMul.toAddMonoidHom _ (o γ)))
    fun g a ha => AddSubgroup.mem_iInf.2 fun γ => by
      have := AddSubgroup.mem_iInf.1 ha (γ * g)
      change o γ • o g • a ∈ V
      rwa [o_smul_smul]
  have : z ∈ V' := BB.top V' (fun a => AddSubgroup.mem_iInf.2 fun γ => by
    change o γ • _ ∈ V
    rw [← map_smul]; exact h0 _) (fun g => AddSubgroup.mem_iInf.2 fun γ => h1 γ g)
    (fun s => AddSubgroup.mem_iInf.2 fun γ => h2 γ s) z
  have := AddSubgroup.mem_iInf.1 this 1
  change o (1 : Γ) • z ∈ V at this
  rwa [o_one_smul] at this
theorem boundaryModule_addHom_ext {F G : BB p r c T →+ M} (h0 : ∀ a, F (bX p r c T a) = G (bX p r c T a))
    (h1 : ∀ (γ : Γ) g, F (o γ • bd p r c T g) = G (o γ • bd p r c T g))
    (h2 : ∀ (γ : Γ) s, F (o γ • bb p r c T s) = G (o γ • bb p r c T s)) (z) : F z = G z :=
  boundaryModule_mem_addSubgroup_of_generators (F.eqLocus G) h0 h1 h2 z
theorem exists_addHom_from_boundaryModule (f : X →+ M) (x : Γ → H → M) (α : Γ → T ⊕ R → M)
    (hx : ∀ γ g h, x γ (g * h) = x γ g + x (γ * p g) h)
    (hn : ∀ γ n, p n = 1 → x γ n = f (o γ • r n))
    (hc : ∀ γ j, x γ (c j) = α (γ * p (c j)) (Sum.inr j) - α γ (Sum.inr j)) :
    ∃ F : BB p r c T →+ M, (∀ a, F (bX p r c T a) = f a) ∧ (∀ γ g, F (o γ • bd p r c T g) = x γ g) ∧
      ∀ γ s, F (o γ • bb p r c T s) = α γ s := by
  let X' : H → CoinducedModule₂ Γ M := fun g γ => x γ g
  let A' : T ⊕ R → CoinducedModule₂ Γ M := fun s γ => α γ s
  have h1 : ∀ g h, X' (g * h) = X' g + o (p g) • X' h := fun g h => funext fun γ => by
    rw [CoinducedModule₂.add, CoinducedModule₂.smul]; exact hx γ g h
  have h2 : ∀ n, p n = 1 → X' n = CoinducedModule₂.of (Γ := Γ) f (r n) := fun n hn' => funext fun γ => hn γ n hn'
  have h3 : ∀ j, X' (c j) = (o (p (c j)) - 1) • A' (Sum.inr j) := fun j => funext fun γ => by
    rw [sub_smul, one_smul]
    change x γ (c j) = (o (p (c j)) • A' (Sum.inr j)) γ - A' (Sum.inr j) γ
    rw [CoinducedModule₂.smul]; exact hc γ j
  refine ⟨CoinducedModule₂.ev.comp (BB.lift (CoinducedModule₂.of f) X' A' h1 h2 h3).toAddMonoidHom, fun a => ?_, fun γ g => ?_,
    fun γ s => ?_⟩
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, BB.boundaryLift_inclusion]
    exact congrArg f (o_one_smul a)
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, BB.lift_bd]
    exact (CoinducedModule₂.smul γ (X' g) 1).trans (by rw [one_mul])
  · rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, BB.boundaryLift_generator]
    exact (CoinducedModule₂.smul γ (A' s) 1).trans (by rw [one_mul])
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X R : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [Fintype R] {p : H →* Γ} {r : H → X} {c : R → H} {T : Type} [Fintype T]
def sec (hp : Function.Surjective p) (γ : Γ) : H := (hp γ).choose
theorem p_sec (hp : Function.Surjective p) (γ : Γ) : p (sec hp γ) = γ := (hp γ).choose_spec
def aug : SpG p r →ₗ[IntGroupRing Γ] IntGroupRing Γ :=
  Sp.lift 0 (fun _ g => o (p g) - 1)
    (fun _ g h => by simp only [Subgroup.coe_mul, map_mul, smul_eq_mul, mul_sub, mul_one]; abel)
    (fun _ n h => by simp [h])
theorem augmentation_globalSplittingInclusion (a : X) : aug (p := p) (r := r) (inJ p _ _ a) = 0 := Sp.splittingLift_inclusion _ _ _ _ a
theorem augmentation_globalCocycle_eq_sub_one (g : H) : aug (dG p r g) = o (p g) - 1 := by unfold dG; exact Sp.splittingLift_localCocycle _ _ _ _ _ _
def mu (hp : Function.Surjective p) : IntGroupRing Γ →+ SpG p r :=
  AddMonoidHom.mk' (fun l => ∑ γ : Γ, l.coeff γ • dG p r (sec hp γ)) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem mu_o (hp : Function.Surjective p) (γ : Γ) : mu (r := r) hp (o γ) = dG p r (sec hp γ) := by
  simp [mu, o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem smul_globalCocycle_eq_section_sub_add (hp : Function.Surjective p) (γ : Γ) (g : H) :
    o γ • dG p r g = dG p r (sec hp (γ * p g)) - dG p r (sec hp γ) +
      inJ p _ _ (o (γ * p g) • r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) := by
  have hn : p ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = 1 := by simp [p_sec]
  have h1 := globalSplittingCocycle_mul (p := p) (r := r) (sec hp γ) g
  have h2 := globalSplittingCocycle_mul (p := p) (r := r) (sec hp (γ * p g)) ((sec hp (γ * p g))⁻¹ * sec hp γ * g)
  have h3 : dG p r ((sec hp (γ * p g))⁻¹ * sec hp γ * g) =
      inJ p _ _ (r ((sec hp (γ * p g))⁻¹ * sec hp γ * g)) :=
    localSplittingCocycle_of_mem_ker (D := fun _ : Unit => ⊤) () ⟨_, trivial⟩ hn
  have e : sec hp (γ * p g) * ((sec hp (γ * p g))⁻¹ * sec hp γ * g) = sec hp γ * g := by group
  rw [e, p_sec] at h2
  rw [p_sec] at h1
  rw [map_smul, ← h3]
  rw [h1] at h2
  rw [← sub_eq_zero]; rw [← sub_eq_zero] at h2; rw [← h2]; abel
theorem sub_mu (hp : Function.Surjective p) (s : SpG p r) :
    s - mu hp (aug s) ∈ LinearMap.range (inJ p (fun _ : Unit => ⊤) fun _ => r) := by
  let V : AddSubgroup (SpG p r) := (LinearMap.range (inJ p (fun _ : Unit => ⊤) fun _ => r)).toAddSubgroup.comap
    (AddMonoidHom.id (SpG p r) - (mu hp).comp (aug (p := p) (r := r)).toAddMonoidHom)
  refine Sp.topA V (fun a => ?_) (fun γ i g => ?_) s
  · simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]
    rw [augmentation_globalSplittingInclusion, map_zero, sub_zero]; exact ⟨a, rfl⟩
  · simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]
    have : aug (o γ • dd p (fun _ : Unit => ⊤) (fun _ => r) i g) = o (γ * p g) - o γ := by
      rw [map_smul]; change o γ • aug (dG p r g) = _; rw [augmentation_globalCocycle_eq_sub_one, smul_eq_mul, mul_sub, mul_one, map_mul]
    rw [this, map_sub, mu_o, mu_o]
    change o γ • dG p r g - _ ∈ _
    rw [smul_globalCocycle_eq_section_sub_add hp γ g]
    simp only [add_sub_cancel_left]
    exact ⟨_, rfl⟩
theorem boundaryAugmentation_splittingToBoundary (s : SpG p r) : boundaryAugmentation p r c T (ιB p r c T s) = aug s := by
  have : boundaryAugmentation p r c T ∘ₗ ιB p r c T = aug :=
    Sp.ext (fun a => by
      change boundaryAugmentation p r c T (bX p r c T a) = aug (inJ p _ _ a)
      rw [boundaryAugmentation_inclusion, augmentation_globalSplittingInclusion]) (fun _ g => by
      change boundaryAugmentation p r c T (bd p r c T g.1) = aug (dG p r g.1)
      rw [boundaryAugmentation_cocycle, augmentation_globalCocycle_eq_sub_one])
  exact LinearMap.congr_fun this s
theorem exists_eq_boundaryInclusion_of_augmentation_zero (hp : Function.Surjective p) (s : SpG p r) (h : boundaryAugmentation p r c T (ιB p r c T s) = 0) :
    ∃ a, ιB p r c T s = bX p r c T a := by
  rw [boundaryAugmentation_splittingToBoundary] at h
  obtain ⟨a, ha⟩ := sub_mu hp s
  rw [h, map_zero, sub_zero] at ha
  exact ⟨a, by rw [← ha]; rfl⟩
theorem normElement_smul_boundaryCocycle_eq_transfer (S : Subgroup H) {g : H} (hg : g ∈ S) {x : X} (hv : IsTransferImage p r S g x) :
    SubgroupNormElement (S.map p) • bd p r c T g = bX p r c T x := by
  obtain ⟨t, ht, rfl⟩ := hv
  have hpg : p g ∈ S.map p := ⟨g, hg, rfl⟩
  have key : ∀ π ∈ univ.filter (· ∈ S.map p), o π • bd p r c T g =
      bX p r c T (r (t π * g * (t (π * p g))⁻¹)) + bd p r c T (t (π * p g)) - bd p r c T (t π) := by
    intro π hπ
    have hπ' := (mem_filter.1 hπ).2
    have h2 := (ht π hπ').2
    have h4 := (ht (π * p g) (mul_mem hπ' hpg)).2
    have hn : p (t π * g * (t (π * p g))⁻¹) = 1 := by simp [h2, h4]
    have e1 := bd_mul (p := p) (r := r) (c := c) (T := T) (t π) g
    have e2 := bd_mul (p := p) (r := r) (c := c) (T := T) (t π * g * (t (π * p g))⁻¹) (t (π * p g))
    rw [show t π * g * (t (π * p g))⁻¹ * t (π * p g) = t π * g by group, bd_ker _ hn, hn,
      o_one_smul] at e2
    rw [h2] at e1
    calc o π • bd p r c T g = bd p r c T (t π * g) - bd p r c T (t π) := by rw [e1]; abel
      _ = _ := by rw [e2]
  rw [SubgroupNormElement, Finset.sum_smul, Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    map_sum]
  have reidx : ∑ π ∈ univ.filter (· ∈ S.map p), bd p r c T (t (π * p g)) =
      ∑ π ∈ univ.filter (· ∈ S.map p), bd p r c T (t π) := by
    refine Finset.sum_nbij' (· * p g) (· * (p g)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro π hπ; exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hπ).2 hpg⟩
    · intro π hπ; exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hπ).2 (inv_mem hpg)⟩
    · intro π _; simp
    · intro π _; simp
    · intro π _; rfl
  rw [reidx, add_sub_cancel_right]
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingCoefficients
open Finset
variable {Γ H X : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup X] [Module (IntGroupRing Γ) X]
  {p : H →* Γ} {r : H → X}
def uu (γ₀ γ : Γ) : Γ := if ord γ ≤ ord (γ₀ * γ) then γ else γ₀ * γ
section
variable {γ₀ : Γ} (hγ0 : γ₀ * γ₀ = 1)
theorem involutionCosetRep_eq_or_eq_mul (γ : Γ) : uu γ₀ γ = γ ∨ uu γ₀ γ = γ₀ * γ := by
  unfold uu; split_ifs <;> simp
include hγ0
theorem involution_mul_mul_cancel (γ : Γ) : γ₀ * (γ₀ * γ) = γ := by rw [← mul_assoc, hγ0, one_mul]
theorem involutionCosetRep_mul_left (γ : Γ) : uu γ₀ (γ₀ * γ) = uu γ₀ γ := by
  unfold uu
  rw [involution_mul_mul_cancel hγ0]
  by_cases h : ord γ = ord (γ₀ * γ)
  · have := ord_inj h
    rw [← this]
  · rcases lt_or_gt_of_ne h with h | h
    · rw [if_neg (not_le.2 h), if_pos h.le]
    · rw [if_pos h.le, if_neg (not_le.2 h)]
theorem eq_or_eq_mul_of_involutionCosetRep_eq {a b : Γ} (h : uu γ₀ a = uu γ₀ b) : b = a ∨ b = γ₀ * a := by
  rcases involutionCosetRep_eq_or_eq_mul a with ha | ha <;> rcases involutionCosetRep_eq_or_eq_mul b with hb | hb <;> rw [ha, hb] at h
  · exact Or.inl h.symm
  · right; rw [h, involution_mul_mul_cancel hγ0]
  · right; exact h.symm
  · left; exact (mul_left_cancel h).symm
theorem exists_involutionCosetRep_eq_zpowers_mul (γ : Γ) : ∃ ε ∈ Subgroup.zpowers γ₀, uu γ₀ γ = ε * γ := by
  rcases involutionCosetRep_eq_or_eq_mul γ with h | h
  · exact ⟨1, one_mem _, by rw [h, one_mul]⟩
  · exact ⟨γ₀, Subgroup.mem_zpowers _, h⟩
end
section
variable (hp : Function.Surjective p) (γ₀ : Γ)
def tau (γ : Γ) : H := sec hp (uu γ₀ γ)
def kk (γ : Γ) (g : H) : H := tau hp γ₀ γ * g * (tau hp γ₀ (γ * p g))⁻¹
variable {hp γ₀}
theorem p_tau (γ : Γ) : p (tau hp γ₀ γ) = uu γ₀ γ := p_sec hp _
theorem transversalCocycle_mem_comap_zpowers (hγ0 : γ₀ * γ₀ = 1) (γ : Γ) (g : H) : kk hp γ₀ γ g ∈ (Subgroup.zpowers γ₀).comap p := by
  obtain ⟨ε, hε, e⟩ := exists_involutionCosetRep_eq_zpowers_mul hγ0 γ
  obtain ⟨ε', hε', e'⟩ := exists_involutionCosetRep_eq_zpowers_mul hγ0 (γ * p g)
  rw [Subgroup.mem_comap, kk, map_mul, map_mul, map_inv, p_tau, p_tau, e, e']
  have : ε * γ * p g * (ε' * (γ * p g))⁻¹ = ε * ε'⁻¹ := by group
  rw [this]; exact mul_mem hε (inv_mem hε')
theorem transversalCocycle_mul₂ (γ : Γ) (g h : H) : kk hp γ₀ γ (g * h) = kk hp γ₀ γ g * kk hp γ₀ (γ * p g) h := by
  unfold kk; rw [map_mul, mul_assoc γ]; group
theorem transversalCocycle_involution_mul (hγ0 : γ₀ * γ₀ = 1) (γ : Γ) (g : H) : kk hp γ₀ (γ₀ * γ) g = kk hp γ₀ γ g := by
  unfold kk tau; rw [involutionCosetRep_mul_left hγ0, mul_assoc γ₀ γ (p g), involutionCosetRep_mul_left hγ0]
theorem transversalCocycle_of_mem_ker (γ : Γ) {n : H} (hn : p n = 1) : kk hp γ₀ γ n = tau hp γ₀ γ * n * (tau hp γ₀ γ)⁻¹ := by
  unfold kk; rw [hn, mul_one]
theorem transversalCocycle_one (γ : Γ) : kk hp γ₀ γ 1 = 1 := by rw [transversalCocycle_of_mem_ker γ (map_one p)]; group
end
section
variable (hr : Eqv p ⊤ r)
include hr
theorem r_mul {n n' : H} (h : p n = 1) (h' : p n' = 1) : r (n * n') = r n + r n' :=
  hr.1 n trivial n' trivial h h'
theorem r_one' : r 1 = 0 := by
  have := r_mul hr (map_one p) (map_one p); simpa using this
theorem r_inv' {n : H} (h : p n = 1) : r n⁻¹ = - r n := by
  have := r_mul hr h (by simp [h] : p n⁻¹ = 1)
  rw [mul_inv_cancel, r_one' hr] at this
  exact eq_neg_of_add_eq_zero_right this.symm
theorem r_conj (g : H) {n : H} (h : p n = 1) : r (g * n * g⁻¹) = o (p g) • r n := hr.2 g trivial n trivial h
end
section
variable (hp : Function.Surjective p) {γ₀ : Γ} (hγ0 : γ₀ * γ₀ = 1)
  (χ : (Subgroup.zpowers γ₀).comap p →* ℤˣ)
theorem ker_mem {n : H} (h : p n = 1) : n ∈ (Subgroup.zpowers γ₀).comap p := by
  rw [Subgroup.mem_comap, h]; exact one_mem _
def xx (γ : Γ) (g : H) : Additive ℤˣ := Additive.ofMul (χ ⟨kk hp γ₀ γ g, transversalCocycle_mem_comap_zpowers hγ0 γ g⟩)
theorem characterCocycle_mul (γ : Γ) (g h : H) : xx hp hγ0 χ γ (g * h) = xx hp hγ0 χ γ g + xx hp hγ0 χ (γ * p g) h := by
  unfold xx
  rw [← ofMul_mul, ← map_mul]
  congr 2
  exact Subtype.ext (transversalCocycle_mul₂ γ g h)
theorem characterCocycle_involution_mul (γ : Γ) (g : H) : xx hp hγ0 χ (γ₀ * γ) g = xx hp hγ0 χ γ g := by
  unfold xx
  congr 2
  exact Subtype.ext (transversalCocycle_involution_mul hγ0 γ g)
theorem characterCocycle_one (γ : Γ) : xx hp hγ0 χ γ 1 = 0 := by
  unfold xx
  rw [show (⟨kk hp γ₀ γ 1, transversalCocycle_mem_comap_zpowers hγ0 γ 1⟩ : (Subgroup.zpowers γ₀).comap p) = 1 from
    Subtype.ext (transversalCocycle_one γ), map_one, ofMul_one]
theorem characterCocycle_mul_of_mul_self_eq_one (γ : Γ) {g : H} (hg : g * g = 1) : xx hp hγ0 χ (γ * p g) g = - xx hp hγ0 χ γ g := by
  have := characterCocycle_mul hp hγ0 χ γ g g
  rw [hg, characterCocycle_one] at this
  exact eq_neg_of_add_eq_zero_right this.symm
variable (hrs : ∀ x, ∃ n, p n = 1 ∧ r n = x)
def f0 (x : X) : Additive ℤˣ := Additive.ofMul (χ ⟨(hrs x).choose, ker_mem (hrs x).choose_spec.1⟩)
variable (hr : Eqv p ⊤ r) (hχ1 : ∀ n : (Subgroup.zpowers γ₀).comap p, p n.1 = 1 → r n.1 = 0 → χ n = 1)
include hr hχ1
theorem f0_ker {n : H} (hn : p n = 1) : f0 χ hrs (r n) = Additive.ofMul (χ ⟨n, ker_mem hn⟩) := by
  unfold f0
  congr 1
  have hm := (hrs (r n)).choose_spec
  set m := (hrs (r n)).choose
  have h1 : p (m * n⁻¹) = 1 := by simp [hm.1, hn]
  have h2 := hχ1 (⟨m, ker_mem hm.1⟩ * (⟨n, ker_mem hn⟩)⁻¹) h1 (by
    change r (m * n⁻¹) = 0
    rw [r_mul hr hm.1 (by simp [hn]), r_inv' hr hn, hm.2, add_neg_cancel])
  rw [map_mul, map_inv, mul_inv_eq_one] at h2
  exact h2
theorem f0_add (x y : X) : f0 χ hrs (x + y) = f0 χ hrs x + f0 χ hrs y := by
  obtain ⟨n, hn, rfl⟩ := hrs x
  obtain ⟨n', hn', rfl⟩ := hrs y
  rw [← r_mul hr hn hn', f0_ker χ hrs hr hχ1 (by simp [hn, hn']), f0_ker χ hrs hr hχ1 hn,
    f0_ker χ hrs hr hχ1 hn', ← ofMul_mul]
  congr 1
  exact map_mul χ ⟨n, ker_mem hn⟩ ⟨n', ker_mem hn'⟩
theorem kernelCharacter_involution_smul {h₁ : H} (hh : p h₁ = γ₀) (x : X) : f0 χ hrs (o γ₀ • x) = f0 χ hrs x := by
  obtain ⟨n, hn, rfl⟩ := hrs x
  have hm : h₁ ∈ (Subgroup.zpowers γ₀).comap p := by rw [Subgroup.mem_comap, hh]; exact Subgroup.mem_zpowers _
  have e : o γ₀ • r n = r (h₁ * n * h₁⁻¹) := by rw [r_conj hr h₁ hn, hh]
  rw [e, f0_ker χ hrs hr hχ1 (by simp [hn]), f0_ker χ hrs hr hχ1 hn]
  congr 1
  rw [show (⟨h₁ * n * h₁⁻¹, _⟩ : (Subgroup.zpowers γ₀).comap p) = ⟨h₁, hm⟩ * ⟨n, ker_mem hn⟩ * (⟨h₁, hm⟩)⁻¹
    from rfl, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
theorem characterCocycle_of_mem_ker {h₁ : H} (hh : p h₁ = γ₀) (γ : Γ) {n : H} (hn : p n = 1) :
    xx hp hγ0 χ γ n = f0 χ hrs (o γ • r n) := by
  have e : p (tau hp γ₀ γ * n * (tau hp γ₀ γ)⁻¹) = 1 := by simp [hn]
  unfold xx
  rw [show (⟨kk hp γ₀ γ n, transversalCocycle_mem_comap_zpowers hγ0 γ n⟩ : (Subgroup.zpowers γ₀).comap p) =
    ⟨tau hp γ₀ γ * n * (tau hp γ₀ γ)⁻¹, ker_mem e⟩ from Subtype.ext (transversalCocycle_of_mem_ker γ hn),
    ← f0_ker χ hrs hr hχ1 e, r_conj hr _ hn, p_tau]
  rcases involutionCosetRep_eq_or_eq_mul γ (γ₀ := γ₀) with h | h
  · rw [h]
  · rw [h, ← o_smul_smul, kernelCharacter_involution_smul χ hrs hr hχ1 hh]
end
end GroupRingCoefficients
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory
