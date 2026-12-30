import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Converse.BaseChange
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.LocalCurve
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.ExtensionsWithoutNodes.OuterModelStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.Completion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.SurfaceGroup

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Smooth

open Filter IntermediateField AnabelianReciprocityLaw Descent Descent.Models Descent.Converse Forms.Rigidity Forms.Moduli

variable {p : ℕ} {K k κ : Type} [Field K] [Field k] [Field κ] [Algebra k κ] {X : Extension K}
  {ι : AlgebraicClosure K →+* κ}

theorem map_mem_of_forall_mem {k' : Type} [Field k'] {C : FieldCurve k} {C' : FieldCurve k'} (hC' : C'.cusps = ∅)
    (f : C.geometric →* C'.geometric) (hf : Continuous f)
    (inertia : ∀ V ∈ C.places, ∀ s : C.geometric, s.1 ∈ C.inertia V → ∃ W ∈ C'.places, (f s).1 ∈ C'.inertia W)
    {s : C.geometric} (hs : ∀ N : OpenNormalSubgroup C.geometric, C.kernel.subgroupOf C.geometric ≤ N.toSubgroup →
      IsPGroup p (C.geometric ⧸ N.toSubgroup) → s ∈ N)
    (N : OpenNormalSubgroup C'.geometric) (hN : C'.kernel.subgroupOf C'.geometric ≤ N.toSubgroup)
    (hp : IsPGroup p (C'.geometric ⧸ N.toSubgroup)) : f s ∈ N := by
  have ker : C.kernel ≤ (N.toSubgroup.comap f).map C.geometric.subtype := by
    refine kernel_le (C.isClosed_geometric.isClosedMap_subtype_val _ (N.isClosed.preimage hf)) fun V hV t ht => ?_
    obtain ⟨W, hW, h⟩ := inertia V hV ⟨t, C.inertia_subset_geometric hV ht⟩ ht
    exact ⟨⟨t, _⟩, @hN (f _) (mem_kernel hC' hW h), rfl⟩
  exact hs ⟨N.toOpenSubgroup.comap f hf, N.isNormal'.comap _⟩
    (fun t ht => (Subgroup.mem_map_iff_mem C.geometric.subtype_injective).1 (ker ht)) (isPGroup_quotient_comap f hp)

namespace OuterModel

theorem nonempty_outerModel_baseChange [CharZero k] (M : OuterModel p X ι k) (k' : Type) [Field k'] [Algebra k k'] [Algebra k' κ]
    [IsScalarTower k k' κ] [Algebra.IsAlgebraic k k'] : Nonempty (OuterModel p X ι k') := by
  obtain ⟨C, complete, θ, hom, continuous, surjective, eq_one_iff, outer⟩ := M
  let _ := (θ.comp (IsScalarTower.toAlgHom k k' κ)).toAlgebra
  have := IsScalarTower.of_algHom (θ.comp (IsScalarTower.toAlgHom k k' κ))
  have := Algebra.charZero_of_charZero k k'
  have := essFiniteType_iff.2 C.fg
  have algebraic (x : C.Ω) : IsAlgebraic k x ↔ IsAlgebraic k' x := Algebra.IsAlgebraic.isAlgebraic_iff k k'
  have hΩ := trdeg_eq_one C
  rw [← trdeg_add_eq k k', trdeg_eq_zero, zero_add] at hΩ
  obtain ⟨t, ht⟩ : Algebra.Transcendental k C.F := trdeg_ne_zero_iff.1 (C.trdeg ▸ one_ne_zero)
  obtain ⟨F, ε, hε, extension, hF, _⟩ := exists_compositum (σ := algebraMap k k') (algebraMap C.F C.Ω)
    (IsScalarTower.algebraMap_apply k k' C.Ω) hΩ (t := t)
    fun h => ht (IntermediateField.isAlgebraic_iff.2 ((algebraic _).2 h))
  obtain ⟨fg, trdeg⟩ := (isFunctionField_iff k' F).1 hF
  let C' : FieldCurve k' := ⟨C.Ω, F, essFiniteType_iff.1 fg, trdeg,
    algebraicClosure_eq_bot k' extension C.trdeg C.constants, ‹_›, ∅, Set.finite_empty⟩
  have places (V : ValuationSubring C.Ω) : V ∈ C.places ↔ V ∈ C'.places :=
    and_congr_right' (forall_congr' fun x => imp_congr_left (algebraic x))
  let r : Gal(C'.Ω/C'.F) →* Gal(C.Ω/C.F) :=
    .mk' (fun s => .ofRingEquiv (f := s.toRingEquiv) fun b => hε b ▸ s.commutes (ε b)) fun _ _ => rfl
  let f : C'.geometric ≃* C.geometric :=
    { toFun s := ⟨r s, (C.mem_geometric _).2 fun x hx => (C'.mem_geometric s).1 s.2 x ((algebraic x).1 hx)⟩
      invFun s :=
        have fixes (x : C.Ω) (hx : IsAlgebraic k' x) := (C.mem_geometric s).1 s.2 x ((algebraic x).2 hx)
        ⟨.ofRingEquiv (f := s.1.toRingEquiv) <| apply_eq_of_isConstantExtension extension s.1.toRingHom
          (fun c => fixes _ (isAlgebraic_algebraMap c)) fun b => by
            rw [IntermediateField.algebraMap_apply, hε]
            exact s.1.commutes b, (C'.mem_geometric _).2 fixes⟩
      map_mul' _ _ := rfl }
  have hf : Continuous f := ((continuous_of_isOpen_stabilizer r
    (stabilizer_isOpen_of_isIntegral (K := C'.F) (L := C'.Ω))).comp continuous_subtype_val).subtype_mk _
  have := compactSpace_geometric C'
  exact ⟨C', rfl, ⟨θ, fun _ => rfl⟩, hom.comp f.toMonoidHom, continuous.comp hf, surjective.comp f.surjective,
    fun s => (eq_one_iff (f s)).trans
      ⟨map_mem_of_forall_mem rfl f.symm.toMonoidHom (hf.continuous_symm_of_equiv_compact_to_t2 (f := f.toEquiv))
        fun V hV _ h => ⟨V, (places V).1 hV, h⟩,
      map_mem_of_forall_mem complete f.toMonoidHom hf fun V hV _ h => ⟨V, (places V).2 hV, h⟩⟩,
    fun s e he => (outer (r s) e he).imp fun q hq u v h => hq (f u) (f v) (congrArg r h)⟩

theorem nonempty_proModel [CharZero K] [Algebra K k] (M : OuterModel p X ι k)
    (hι : ∀ x : K, ι (algebraMap K _ x) = algebraMap k κ (algebraMap K k x))
    (centre : ∀ z : X.Δ, (∀ y, Commute z y) → z = 1) : Nonempty (ProModel p X k) := by
  let θ := M.θ.toRingHom.comp ι
  have hθ (x : K) : θ (algebraMap K _ x) = algebraMap k _ (algebraMap K k x) :=
    (congrArg M.θ (hι x)).trans (M.θ.commutes _)
  obtain ⟨r, continuous, hr⟩ :=
    Converse.exists_restriction ((algebraMap k M.C.F).comp (algebraMap K k)) θ fun x => (hθ x).symm
  let R (s : Gal(M.C.Ω/M.C.F)) (e : X.E) : Prop :=
    X.proj e = r s ∧ ∀ u, (M.hom (MulAut.conjNormal s u) : X.E) = e * M.hom u * e⁻¹
  have total (s) : ∃ e, R s e := by
    obtain ⟨e, he⟩ := X.surjective (r s)
    obtain ⟨q, hq⟩ := M.outer s e (he ▸ hr s)
    exact ⟨q * e, by rw [map_mul, he, show X.proj q = 1 from q.2, one_mul],
      fun u => by simp [hq u (MulAut.conjNormal s u) rfl, mul_assoc]⟩
  choose f hf using total
  have unique {s e} (h : R s e) : f s = e := by
    have mem : (f s)⁻¹ * e ∈ X.Δ := show X.proj _ = 1 by rw [map_mul, map_inv, h.1, (hf s).1, inv_mul_cancel]
    refine inv_mul_eq_one.1 (congrArg Subtype.val (centre ⟨_, mem⟩ (M.surjective.forall.2 fun u => Subtype.ext ?_)))
    simpa [mul_assoc] using congrArg ((f s)⁻¹ * · * e) ((h.2 u).symm.trans ((hf s).2 u))
  have mul (s t) : f (s * t) = f s * f t := unique ⟨by simp [(hf _).1], fun u => by
    rw [map_mul, MulAut.mul_apply, (hf s).2, (hf t).2]
    group⟩
  have geometric (s : M.C.geometric) : f s = M.hom s := by
    refine unique ⟨Eq.trans (M.hom s).2 (AlgEquiv.ext fun y => θ.injective ?_),
      fun u => by simp [MulAut.conjNormal_val]⟩
    refine ((hr s y).trans ((M.C.mem_geometric s).1 s.2 _ ?_)).symm
    exact (Algebra.IsAlgebraic.isAlgebraic y).ringHom_of_comp_eq (algebraMap K k) θ (RingHom.injective _)
      (RingHom.ext fun x => (hθ x).symm)
  have closed : IsClosed (Function.graph f) := by
    rw [show Function.graph f = {z | R z.1 z.2} from
      Set.ext fun z => ⟨fun h : f _ = _ => show R _ _ from h ▸ hf _, unique⟩]
    simp only [R, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq X.continuous.snd' continuous.fst').inter <| isClosed_iInter fun u => isClosed_eq
      (M.continuous.comp (((continuous_fst.mul continuous_const).mul continuous_fst.inv).subtype_mk _)).subtype_val
      (by fun_prop)
  refine ⟨M.C, M.cusps, θ, hθ, .mk' f mul, continuous_of_isClosed_graph closed, fun s y => ?_,
    le_antisymm ?_ fun x hx => ?_, fun s => ?_⟩
  · rw [MonoidHom.mk'_apply, (hf s).1, hr]
  · rintro _ ⟨s, hs, rfl⟩
    exact Set.mem_of_eq_of_mem (geometric ⟨s, hs⟩) (M.hom _).2
  · obtain ⟨s, e⟩ := M.surjective ⟨x, hx⟩
    exact ⟨s.1, s.2, (geometric s).trans (congrArg Subtype.val e)⟩
  · rw [MonoidHom.mk'_apply, geometric, OneMemClass.coe_eq_one, M.eq_one_iff]

end OuterModel

theorem curveOfNoNode_of_outerModelOfNoNode [Fact p.Prime] (model : OuterModelOfNoNode p) : CurveOfNoNode p := by
  intro g K _ _ X ι hX hι
  obtain ⟨k, _, ⟨M⟩⟩ := model g K X ι hX hι
  obtain ⟨L, _, hk, hK⟩ : ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧ k ≤ L ∧
      ∀ x, ι (algebraMap K _ x) ∈ L := by
    obtain ⟨L, _, hK, -⟩ := Eigenforms.Smooth.exists_completion (ι.comp (algebraMap K _))
    exact ⟨k ⊔ L, inferInstance, le_sup_left, fun x => le_sup_right (a := k) (hK x)⟩
  let _ := ((ι.comp (algebraMap K _)).codRestrict L hK).toAlgebra
  let _ := (inclusion hk).toAlgebra
  have : IsScalarTower k L (PadicAlgCl p) := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic k L := .tower_bot k L (PadicAlgCl p)
  have : IsAlgClosure L (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have := compactSpace_Δ X
  obtain ⟨e⟩ := Eigenforms.Towers.isProSurfaceGroup_iff.1 hX.surface
  obtain ⟨M⟩ := M.nonempty_outerModel_baseChange L
  obtain ⟨M⟩ := M.nonempty_proModel (fun _ => rfl) fun z hz => (map_eq_one_iff e e.injective).1 <|
    (Tower.SurfaceGroup.center_eq_bot hX.genus).le <| Subgroup.mem_center_iff.2 <|
      e.surjective.forall.2 fun y => ((hz y).map e).symm.eq
  refine M.exists_curve hX.surface.1 ι (fun _ => rfl) (le_iInf fun c => le_principal_iff.2 ?_) ?_
  · exact (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) c).mem_nhds (one_mem _)
  · exact eventually_map.2 ((L.fixingSubgroup_isOpen.eventually_mem (one_mem _)).mono fun _ hσ => hσ)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Smooth
