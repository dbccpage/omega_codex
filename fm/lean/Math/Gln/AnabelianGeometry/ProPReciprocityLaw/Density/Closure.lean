import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.BackgroundStatement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.ModelCover
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Universal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density.Closure
open Filter IntermediateField AnabelianReciprocityLaw Forms.Rigidity Descent
open scoped Pointwise

open Polynomial in
theorem exists_extension (E : Type) {Ω : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] {S : Set Ω} (hS : S.Finite) : ∃ T : Set E, T.Finite ∧ ∀ ε : E ≃+* E,
      (∀ y ∈ T, ε y = y) → ∃ s : Ω ≃+* Ω, (∀ x ∈ S, s x = x) ∧
        ∀ y, s (algebraMap E Ω y) = algebraMap E Ω (ε y) := by
  have := hS.to_subtype
  have := finiteDimensional_adjoin (S := S) fun x _ => Algebra.IsIntegral.isIntegral (R := E) x
  obtain ⟨θ, hθ⟩ : ∃ θ : Ω, ∀ x : S, ∃ f : E[X], aeval θ f = x :=
    let b := Field.powerBasisOfFiniteOfSeparable E (adjoin E S)
    ⟨b.gen, fun x => (b.exists_eq_aeval' ⟨x, subset_adjoin E S x.2⟩).imp fun f hf =>
      (aeval_coe _ _ f).trans (congrArg Subtype.val hf.symm)⟩
  choose f hf using hθ
  refine ⟨Set.range (minpoly E θ).coeff ∪ ⋃ x, Set.range (f x).coeff,
    (finite_range_coeff _).union (Set.finite_iUnion fun _ => finite_range_coeff _), fun ε hε => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Ω ≃+* Ω, ∀ y, s (algebraMap E Ω y) = algebraMap E Ω (ε y) :=
    ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω ε⟩
  have map (q : E[X]) (hq : ∀ n, ε (q.coeff n) = q.coeff n) : s (aeval θ q) = aeval (s θ) q := by
    simp [aeval_eq_sum_range, Algebra.smul_def, hs, hq]
  obtain ⟨u, hu⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (R := E) θ)
    (x := s θ) (by rw [← map _ fun n => hε _ (.inl ⟨n, rfl⟩), minpoly.aeval, map_zero])
  refine ⟨s.trans u.toRingEquiv, Subtype.forall'.2 fun x => show u (s x) = x from ?_,
    fun y => (congrArg u (hs y)).trans (u.commutes _)⟩
  rw [← hf x, map _ fun n => hε _ (.inr (Set.mem_iUnion.2 ⟨x, n, rfl⟩)), ← aeval_algHom_apply, hu]

section
variable {k : Type} [Field k]

theorem isHyperelliptic_of_algEquiv {F F' : Type} [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (e : F ≃ₐ[k] F') : IsHyperelliptic k F → IsHyperelliptic k F' := fun ⟨x, hx⟩ => by
  have : k⟮x⟯.map e.toAlgHom = k⟮e x⟯ := by rw [adjoin_map, Set.image_singleton]; rfl
  exact ⟨e x, (Algebra.finrank_eq_of_equiv_equiv
    ((k⟮x⟯.equivMap e.toAlgHom).trans (equivOfEq this)).toRingEquiv e.toRingEquiv rfl).symm.trans hx⟩

variable [IsAlgClosed k]

theorem mem_geometric {C : FieldCurve k} (s : Gal(C.Ω/C.F)) : s ∈ C.geometric :=
  (C.mem_geometric s).2 fun x hx => by
    obtain ⟨c, rfl⟩ := (Models.isAlgebraic_iff (Algebra.ofId k C.Ω)).1 hx
    exact (s.restrictScalars k).commutes c

theorem exists_fieldCurve {E : Type} [Field E] [Algebra k E] (F : IntermediateField k E)
    [IsFunctionField k F] [Algebra.IsAlgebraic F E] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra E Ω]
    [IsScalarTower k E Ω] [IsAlgClosure E Ω] :
    ∃ (C : FieldCurve k) (_ : Algebra E C.Ω), IsScalarTower k E C.Ω ∧ IsAlgClosure E C.Ω ∧
      ∃ e : F ≃ₐ[k] C.F, ∀ y, e y = algebraMap E C.Ω y := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have : Algebra.IsAlgebraic F Ω := .trans F E Ω
  obtain ⟨_, trdeg⟩ := (isFunctionField_iff k F).1 ‹_›
  obtain ⟨M, e, he⟩ : ∃ (M : IntermediateField k Ω) (e : F ≃ₐ[k] M), ∀ y, e y = algebraMap E Ω y :=
    ⟨_, F.equivMap (IsScalarTower.toAlgHom k E Ω), fun _ => rfl⟩
  exact ⟨⟨Ω, M, essFiniteType_iff.1 (.of_surjective e.toAlgHom e.surjective), e.trdeg_eq ▸ trdeg,
    eq_bot_of_isAlgClosed_of_isAlgebraic _,
    .ringHom_of_comp_eq e (RingHom.id Ω) e.injective Function.surjective_id (RingHom.ext he),
    ∅, Set.finite_empty⟩, ‹_›, ‹_›, ‹_›, e, he⟩

end

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
  {X : Curve p (PadicAlgCl p) P} {C : FieldCurve (PadicAlgCl p)} [Algebra X.E C.Ω]
  [IsScalarTower (PadicAlgCl p) X.E C.Ω] {e : X.F ≃ₐ[PadicAlgCl p] C.F}
  (he : ∀ y, e y = algebraMap X.E C.Ω y)

include he in
theorem exists_restriction [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : IsProPGroup p P) :
    ∃ h : C.geometric →* P, IsUnramifiedQuotient h ∧
      ∀ u y, algebraMap X.E C.Ω (h u • y) = u.1 (algebraMap X.E C.Ω y) := by
  let i : C.F →ₐ[PadicAlgCl p] X.E := X.F.val.comp e.symm.toAlgHom
  let _ := i.toAlgebra
  have := IsScalarTower.of_algHom i
  have : IsScalarTower C.F X.E C.Ω := .of_algebraMap_eq fun x =>
    (congrArg Subtype.val (e.apply_symm_apply x)).symm.trans (he _)
  have : IsGaloisGroup P C.F X.E := ⟨inferInstance, ⟨fun γ c y => smul_comm γ (e.symm c) y⟩,
    ⟨fun y hy => ⟨e ⟨y, X.mem_level_top.2 hy⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩⟩⟩
  have := Models.compactSpace_geometric C
  obtain ⟨π, onto, hπ, unramified, largest⟩ := X.exists_projection C.Ω C.F
  let h := π.toMonoidHom.comp C.geometric.subtype
  have cont : Continuous h := (map_continuous π).comp continuous_subtype_val
  let j := (MonoidHom.id _).codRestrict C.geometric mem_geometric
  have surjective : Function.Surjective h := .of_comp (g := j) onto
  refine ⟨h, ⟨cont, surjective, fun s => ⟨fun hs N ⟨_, index⟩ hN => ?_, fun hs => ?_⟩⟩, fun u => hπ u⟩
  · refine (QuotientGroup.eq_one_iff s).1 <| largest _ ((QuotientGroup.mk' N.toSubgroup).comp j)
      (.of_card index) ((isLocallyConstant_mk N).comp_continuous (continuous_id.subtype_mk _))
      (fun w u hu => (QuotientGroup.eq_one_iff (j u)).2 ?_) s hs
    have hw : w.ring ∈ C.places :=
      ⟨w.ne_top, fun _ => Layers.Places.mem_of_isAlgebraic w.algebraMap_mem⟩
    exact hN _ hw _ (Models.mem_inertia hw (mem_geometric u) hu)
  refine eq_of_forall_mk_eq fun N => (QuotientGroup.eq_one_iff _).2 <|
    hs ⟨N.toOpenSubgroup.comap h cont, N.isNormal'.comap h⟩
      ((hP N).exists_card_eq.imp fun _ => (N.index_comap_of_surjective surjective).trans)
      fun V hV u hu => Subgroup.ker_le_comap h N.toSubgroup ?_
  exact unramified ⟨V, hV.1, fun c => hV.2 _ (isAlgebraic_algebraMap c)⟩ u (C.smul_eq_of_mem_inertia hu)

omit [IsScalarTower (PadicAlgCl p) X.E C.Ω] in
include he in
theorem exists_geometric (s : C.Ω ≃+* C.Ω)
    (hs : ∀ y ∈ X.F, s (algebraMap X.E C.Ω y) = algebraMap X.E C.Ω y) :
    ∃ u : C.geometric, ∀ x, u.1 x = s x :=
  ⟨⟨.ofRingEquiv (f := s) (e.surjective.forall.2 fun y =>
    show s (e y) = e y from he y ▸ hs y y.2), mem_geometric _⟩, fun _ => rfl⟩

variable [IsAlgClosure X.E C.Ω] {h : C.geometric →* P}
  (hh : ∀ u y, algebraMap X.E C.Ω (h u • y) = u.1 (algebraMap X.E C.Ω y))
include he hh

theorem eventually_inducesFixing {S : Set C.Ω} (hS : S.Finite) :
    ∀ᶠ σ : Gal(PadicAlgCl p/ℚ_[p]) in nhds 1, InducesFixing h S σ (X.aut σ.toRingEquiv) := by
  obtain ⟨T, finite, hT⟩ := exists_extension X.E hS
  filter_upwards [eventually_map.1 <| (X.eventually_mem_galois.and (finite.eventually_all.2
    fun y _ => X.eventually_lift_eq y)).filter_mono localGalois_le_globalGalois] with σ ⟨hσ, fix⟩
  obtain ⟨s, small, hs⟩ := hT _ fix
  refine ⟨s, small, fun c => ?_, fun u => ?_⟩
  · rw [IsScalarTower.algebraMap_apply _ X.E, hs, X.lift_algebraMap _ hσ,
      ← IsScalarTower.algebraMap_apply]
    rfl
  have conj : ∀ y, s (u.1 (s.symm (algebraMap X.E C.Ω y))) =
      algebraMap X.E C.Ω (X.aut σ.toRingEquiv (h u) • y) :=
    (X.lift σ.toRingEquiv).surjective.forall.2 fun y => by
      rw [← hs, s.symm_apply_apply, ← hh, hs, X.lift_smul]
  obtain ⟨v, hv⟩ := exists_geometric he (s.symm.trans (u.1.toRingEquiv.trans s))
    fun y hy => (conj y).trans (congrArg _ (X.mem_level_top.1 hy _))
  exact ⟨v, fun x => by simp [hv], eq_of_smul_eq_smul fun y => (algebraMap X.E C.Ω).injective <|
    (hh v y).trans ((hv _).trans (conj y))⟩

theorem isWeightOne {m : P → ℂ_[p]} : HasWeightOne h m → IsWeightOne X m :=
  fun ⟨cont, add, _, hS, hm⟩ =>
    ⟨cont, add, eventually_map.2 ((eventually_inducesFixing he hh hS).mono fun σ => hm σ _)⟩

theorem exists_eq_conj_mul_aut (onto : Function.Surjective h) : ∃ S : Set C.Ω, S.Finite ∧
    ∀ σ κ, InducesFixing h S σ κ →
      σ.toRingEquiv ∈ X.galois ∧ ∃ γ, κ = MulAut.conj γ * X.aut σ.toRingEquiv := by
  obtain ⟨T, hT⟩ := X.fg_level_top
  obtain ⟨B, hB⟩ := Levels.eventually_globalGalois.1
    (X.eventually_mem_galois.and (T.eventually_all.2 fun y _ => X.eventually_lift_eq y))
  refine ⟨_, (T.finite_toSet.image (algebraMap _ C.Ω)).union (B.finite_toSet.image (algebraMap _ C.Ω)),
    fun σ κ ⟨s, small, constants, hκ⟩ => ?_⟩
  obtain ⟨hσ, fix⟩ := hB σ.toRingEquiv fun c hc =>
    (algebraMap _ C.Ω).injective ((constants c).symm.trans (small _ (.inr ⟨c, hc, rfl⟩)))
  obtain ⟨t, ht⟩ : ∃ t : C.Ω ≃+* C.Ω,
      ∀ y, t (algebraMap X.E _ y) = algebraMap X.E _ (X.lift σ.toRingEquiv y) :=
    ⟨_, IsAlgClosure.equivOfEquiv_algebraMap C.Ω C.Ω _⟩
  obtain ⟨w, hw⟩ := exists_geometric he (s.trans t.symm) fun y hy => t.symm_apply_eq.2 <| by
    refine RingHom.eqOn_field_closure (f := s.toRingHom.comp (algebraMap X.E C.Ω))
      (g := t.toRingHom.comp (algebraMap X.E C.Ω)) (fun y hy => Eq.trans ?_ (ht y).symm) (hT.ge hy)
    obtain ⟨c, rfl⟩ | hy := hy
    · rw [X.lift_algebraMap _ hσ]
      simpa [← IsScalarTower.algebraMap_apply] using constants c
    · exact (small _ (.inl ⟨y, hy, rfl⟩)).trans (congrArg _ (fix y hy).symm)
  have hs (y) : s (algebraMap X.E _ y) = algebraMap X.E _ (X.lift σ.toRingEquiv (h w • y)) := by
    rw [← ht, hh, hw, RingEquiv.trans_apply, t.apply_symm_apply]
  refine ⟨hσ, X.aut σ.toRingEquiv (h w), MulEquiv.ext (onto.forall.2 fun u => ?_)⟩
  obtain ⟨v, hv, eq⟩ := hκ u
  rw [← eq, MulAut.mul_apply, MulAut.conj_apply, eq_mul_inv_iff_mul_eq]
  refine eq_of_smul_eq_smul ((X.lift σ.toRingEquiv).surjective.forall.2 fun y =>
    (algebraMap X.E C.Ω).injective ?_)
  simpa only [← hh, hs, X.lift_smul, mul_smul] using hv (algebraMap X.E C.Ω y)

end MainClauses.AnabelianReciprocity.ProP.Density.Closure
