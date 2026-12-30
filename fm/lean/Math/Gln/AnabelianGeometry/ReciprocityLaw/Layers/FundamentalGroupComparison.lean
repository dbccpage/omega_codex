import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.UnitriangularMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Library

variable {k : Type} [Field k] (C : FieldCurve k) {V : ValuationSubring C.Ω}

theorem inertia_subset_kernel (hV : V ∈ C.places) (hv : V.comap (algebraMap C.F C.Ω) ∉ C.cusps) :
    C.inertia V ⊆ C.kernel :=
  fun _ hs => subset_closure (Subgroup.subset_closure ⟨V, hV, hv, hs⟩)

theorem kernel_le {U : Subgroup (C.Ω ≃ₐ[C.F] C.Ω)} (hU : IsClosed (U : Set (C.Ω ≃ₐ[C.F] C.Ω)))
    (h : ∀ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∉ C.cusps → C.inertia V ⊆ U) :
    C.kernel ≤ U :=
  Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 fun _ ⟨V, hV, hv, hs⟩ => h V hV hv hs) hU

theorem mem_kernel_iff [CharZero k] (s : ProPGrothendieck.Ge C.F) :
    s.1 ∈ C.kernel ↔ s ∈ ProPGrothendieck.NuS C.F C.cusps Set.univ := by
  rw [ProPGrothendieck.NuS, Subgroup.mem_sInf]
  constructor
  · rintro hs U ⟨-, ho, -, hU⟩
    obtain ⟨t, ht, e⟩ := kernel_le C (U := U.map (ProPGrothendieck.Ge C.F).subtype)
      (C.isClosed_geometric.isClosedMap_subtype_val _ (U.isClosed_of_isOpen ho))
      (fun V hV hv t ht => ⟨⟨t, C.inertia_subset_geometric hV ht⟩, hU V hV hv _ ht, rfl⟩) hs
    exact Subtype.ext e ▸ ht
  · intro hs
    refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨C.kernel, isClosed_closure⟩).ge
      (Subgroup.mem_sInf.2 fun U ⟨ho, hU⟩ => U.normalCore_le ?_)
    have := U.quotient_finite_of_isOpen ho
    have := U.finiteIndex_of_finite_quotient
    have ho' := U.normalCore.isOpen_of_isClosed_of_finiteIndex
      (U.normalCore_isClosed (U.isClosed_of_isOpen ho))
    exact hs (U.normalCore.subgroupOf _) ⟨inferInstance, ho'.preimage continuous_subtype_val,
      fun _ _ _ => trivial, fun V hV hv t ht =>
        (Subgroup.normal_le_normalCore (N := C.kernel)).2 hU (inertia_subset_kernel C hV hv ht)⟩

theorem image_inertia {E : Type} [Group E] {D : Subgroup E} {h : ProPGrothendieck.Ge C.F →* D}
    {f : (C.Ω ≃ₐ[C.F] C.Ω) →* E} (hfh : ∀ s, (h s : E) = f s.1) (hV : V ∈ C.places) :
    Subtype.val '' (h '' {s | s.1 ∈ C.inertia V}) = f '' C.inertia V := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s.1, hs, (hfh s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨⟨s, C.inertia_subset_geometric hV hs⟩, hs, rfl⟩, hfh _⟩

theorem exists_commutator_ne_one {p g n : ℕ} [Fact p.Prime] {P : Type} [Group P]
    [TopologicalSpace P] [ProPGrothendieck.MeasureValuedCocycles.Pf P] (S : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g n P) (h : 2 < 2 * g + n) :
    ∃ x y : P, x * y * x⁻¹ * y⁻¹ ≠ 1 := by
  obtain ⟨hz, -, hc⟩ := ProPGrothendieck.CuspidalExtension.unitriangular_CU_of_CZ ProPGrothendieck.CuspidalExtension.finiteOrderExponent_CZ_holds p g n P S h
  by_contra! hcomm
  have hone (x : P) : x = 1 := hz.le (Subgroup.mem_center_iff.2 fun y =>
    mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 (hcomm y x)))
  obtain rfl | hn := n.eq_zero_or_pos
  · obtain ⟨t, ⟨-, ht, -⟩, -⟩ := S.univ (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp))
      (fun _ => .ofAdd 1) 1 1 (by simp [ProPGrothendieck.CuspidalExtension.rel])
    simpa [hone (S.a _)] using (ht ⟨0, by omega⟩).symm
  · simpa using (hc ⟨0, hn⟩).1 ((hone (S.c _ (.ofAdd 1))).trans (hone (S.c _ 1)).symm)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Library

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
open NumberField Layers.Library

variable {K k : Type} [Field K] [Field k] [Algebra K k] {X : Extension K}

instance profinite_E : ProPGrothendieck.MeasureValuedCocycles.Pf X.E := {}

instance profinite_Δ : ProPGrothendieck.MeasureValuedCocycles.Pf X.Δ := {}

theorem exact (X : Extension K) : Continuous X.Δ.subtype ∧ Function.Injective X.Δ.subtype ∧
    Continuous X.proj ∧ Function.Surjective X.proj ∧ X.proj.ker = X.Δ.subtype.range :=
  ⟨continuous_subtype_val, Subtype.val_injective, X.continuous, X.surjective, X.Δ.range_subtype.symm⟩

theorem isSurfacePresentation_iff {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ}
    (a b : Fin g → G) (c : Fin n → G) : IsSurfacePresentation a b c ↔ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b c := by
  simp only [IsSurfacePresentation, funext_iff]
  rfl

theorem HasType.exists_presentation {g n : ℕ} (h : X.HasType g n) :
    ∃ (a b : Fin g → X.Δ) (c : Fin n → X.Δ), AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b c ∧ X.inertiaSets = ProPGrothendieck.MarkedSurfaceGroups.MarkInertiaGroups c := by
  obtain ⟨a, b, c, hp, hc⟩ := h
  refine ⟨a, b, c, (isSurfacePresentation_iff a b c).1 hp, congrArg (insert _) ?_⟩
  have key (z : X.Δ) : {x : X.Δ | (x : X.E) ∈ (Subgroup.zpowers (z : X.E)).topologicalClosure} =
      AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc z := by
    ext x
    change (x : X.E) ∈ closure (Subgroup.zpowers (X.Δ.subtype z) : Set X.E) ↔ x ∈ closure _
    rw [← MonoidHom.map_zpowers]
    exact closure_subtype.symm
  ext S
  rw [hc]
  constructor
  · rintro ⟨_, ⟨i, d, rfl⟩, rfl⟩
    exact ⟨i, d, key _⟩
  · rintro ⟨i, d, rfl⟩
    exact ⟨_, ⟨i, d, rfl⟩, (key _).symm⟩

theorem exists_noncommutative_quotient (hX : X.IsHyperbolic) (p : ℕ) [Fact p.Prime] :
    ∃ (U : OpenNormalSubgroup X.Δ) (m : ℕ) (x y : X.Δ),
      U.toSubgroup.index = p ^ m ∧ x * y * x⁻¹ * y⁻¹ ∉ U := by
  obtain ⟨g, n, hgn, a, b, c, hp, -⟩ := hX.type
  obtain ⟨P, _, _, _, ⟨S⟩⟩ := ProPGrothendieck.CuspidalExtension.everyTypeOccurs_holds p g n
  obtain ⟨x, y, hxy⟩ := exists_commutator_ne_one S hgn
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_compl_singleton hxy.symm
  obtain ⟨m, hm⟩ := S.pro N.toOpenSubgroup
  let q := QuotientGroup.mk' N.toSubgroup
  obtain ⟨f, ⟨hf, ha, hb, hc⟩, -⟩ := hp.2 _ (q ∘ S.a) (q ∘ S.b) (fun i => q (S.c i (.ofAdd 1)))
    (by simpa [surfaceWord, ProPGrothendieck.CuspidalExtension.rel, map_list_prod, Function.comp_def] using congrArg q S.one)
  have hq (z : P) : q z ∈ f.range := by
    refine Subgroup.topologicalClosure_minimal (t := f.range.comap q) _
      ((Subgroup.closure_le _).2 ?_)
      ((isClosed_discrete (Set.range f)).preimage QuotientGroup.continuous_mk) (S.dense z)
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [⟨_, congrFun ha i⟩, ⟨_, congrFun hb i⟩, ⟨_, congrFun hc i⟩]
  obtain ⟨x', hx⟩ := hq x
  obtain ⟨y', hy⟩ := hq y
  refine ⟨⟨⟨f.ker, hf.isOpen_fiber 1⟩, f.normal_ker⟩, m, x', y', ?_, fun (e : f _ = 1) =>
    hN ((QuotientGroup.eq_one_iff _).1 (?_ : q (x * y * x⁻¹ * y⁻¹) = 1)) rfl⟩
  · have hs : Function.Surjective f := (QuotientGroup.mk'_surjective _).forall.2 hq
    exact (Subgroup.index_comap_of_surjective ⊥ hs).trans (Subgroup.index_bot.trans hm)
  · simpa [hx, hy] using e

variable [NumberField K]

theorem Model.exists_geometric (M : X.Model k) (hX : X.IsHyperbolic) :
    ∃ h : ProPGrothendieck.Ge M.C.F →* X.Δ, (∀ s, (h s : X.E) = M.f s.1) ∧
      ∀ p : ℕ, p.Prime → ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ X.inertiaSets M.C.F M.C.cusps h := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let h : ProPGrothendieck.Ge M.C.F →* X.Δ :=
    (M.f.comp (ProPGrothendieck.Ge M.C.F).subtype).codRestrict _ fun s => M.map.le ⟨s, s.2, rfl⟩
  have hc : Continuous h := (M.continuous.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective h := fun x =>
    let ⟨s, hs, e⟩ := M.map.ge x.2
    ⟨⟨s, hs⟩, Subtype.ext e⟩
  have hker (s) : h s = 1 ↔ s.1 ∈ M.C.kernel := by
    rw [← M.ker]
    exact ⟨fun e => ⟨congrArg Subtype.val e, s.2⟩, fun e => Subtype.ext e.1⟩
  have hone (V) (hV : V ∈ M.C.places) (hv : V.comap (algebraMap M.C.F M.C.Ω) ∉ M.C.cusps) :
      h '' {s | s.1 ∈ M.C.inertia V} = {1} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, (M.C.inertiaGroup V).one_mem, h.map_one⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (hker s).2 (inertia_subset_kernel M.C hV hv hs)
  have him (V) (hV : V ∈ M.C.places) :
      Subtype.val ⁻¹' (M.f '' M.C.inertia V) = h '' {s | s.1 ∈ M.C.inertia V} := by
    rw [← image_inertia M.C (h := h) (f := M.f) (fun _ => rfl) hV,
      Set.preimage_image_eq _ Subtype.val_injective]
  refine ⟨h, fun _ => rfl, fun p hp =>
    ⟨⟨M.C.fg, M.C.trdeg, M.C.constants, M.C.algebraic, M.C.finite⟩, hc, hs, ?_, ?_, ?_⟩⟩
  · exact Subgroup.ext fun s => (hker s).trans (mem_kernel_iff M.C s)
  · have := Fact.mk hp
    obtain ⟨U, m, x, y, hU, hxy⟩ := exists_noncommutative_quotient hX p
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    refine ⟨x, y, fun e => hxy ?_⟩
    simp only [← map_inv, ← map_mul]
    refine Subgroup.mem_sInf.1 e (U.toSubgroup.comap h)
      ⟨inferInstance, U.isOpen.preimage hc, fun q hq hd => ?_, fun V hV hv s hs => ?_⟩
    · rw [Subgroup.index_comap_of_surjective _ hs, hU] at hd
      exact Nat.prime_eq_prime_of_dvd_pow hq hp hd
    · exact Subgroup.ker_le_comap _ _ ((hker s).2 (inertia_subset_kernel M.C hV hv hs))
  · ext T
    constructor
    · rintro (rfl | ⟨I, hI, rfl⟩)
      · obtain ⟨V, hV, hv⟩ := M.C.exists_place_notMem M.C.finite
        exact ⟨V, hV, (hone V hV hv).symm⟩
      · obtain ⟨V, hV, -, e⟩ := M.cuspGroups.subset hI
        exact ⟨V, hV, (congrArg (Subtype.val ⁻¹' ·) e).trans (him V hV)⟩
    · rintro ⟨V, hV, rfl⟩
      by_cases hv : V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps
      · exact .inr ⟨(M.C.inertiaGroup V).map M.f, M.cuspGroups.superset ⟨V, hV, hv, rfl⟩,
          (him V hV).symm⟩
      · exact .inl (hone V hV hv)

theorem IsHyperbolic.nonempty_model_of_geometric (hX : X.IsHyperbolic) {Ω : Type} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] (F : IntermediateField k Ω) (S : Set (ValuationSubring F))
    (h : ProPGrothendieck.Ge F →* X.Δ) (p : ℕ) (hh : ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ X.inertiaSets F S h)
    (θ : AlgebraicClosure K →+* Ω)
    (hθ : ∀ x : K, θ (algebraMap K _ x) = algebraMap k _ (algebraMap K k x))
    (f : (Ω ≃ₐ[F] Ω) →* X.E) (hf : Continuous f) (hfh : ∀ s, (h s : X.E) = f s.1)
    (hfθ : ∀ s y, θ (X.proj (f s) y) = s (θ y)) : Nonempty (X.Model k) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨⟨fg, trdeg, constants, algebraic, finite⟩, -, hs, hker, -, hI⟩ := hh
  let C : FieldCurve k := { Ω, F, fg, trdeg, constants, algebraic, cusps := S, finite }
  have hC (s : ProPGrothendieck.Ge F) : f s.1 = 1 ↔ s.1 ∈ C.kernel := by
    rw [← hfh, OneMemClass.coe_eq_one, ← MonoidHom.mem_ker, hker]
    exact (mem_kernel_iff C s).symm
  let S' : Set (ValuationSubring F) :=
    {v | ∃ V ∈ C.places, V.comap (algebraMap F Ω) = v ∧ ∃ s ∈ C.inertia V, f s ≠ 1}
  have hS : S' ⊆ S := by
    rintro _ ⟨V, hV, rfl, s, hs, hne⟩
    by_contra hv
    exact hne ((hC ⟨s, C.inertia_subset_geometric hV hs⟩).2 (inertia_subset_kernel C hV hv hs))
  let C' : FieldCurve k := { C with cusps := S', finite := finite.subset hS }
  have him {I V} (hI : I ∈ X.cuspGroups) (hV : V ∈ C.places)
      (e : {x : X.Δ | (x : X.E) ∈ I} = h '' {s | s.1 ∈ C.inertia V}) :
      (I : Set X.E) = f '' C.inertia V := by
    refine .trans ?_ ((congrArg (Subtype.val '' ·) e).trans (image_inertia C hfh hV))
    exact (Set.image_preimage_eq_of_subset (f := ((↑) : X.Δ → X.E)) (s := I)
      fun x hx => ⟨⟨x, (hX.cuspGroup_spec hI).1 hx⟩, rfl⟩).symm
  refine ⟨⟨C', θ, hθ, f, hf, hfθ, le_antisymm ?_ (le_inf ?_ C'.kernel_le_geometric),
    le_antisymm ?_ ?_, Set.ext fun I => ⟨fun hc => ?_, ?_⟩⟩⟩
  · exact fun s hs => kernel_le C (U := C'.kernel) isClosed_closure
      (fun V hV hv => inertia_subset_kernel C' hV fun e => hv (hS e)) ((hC ⟨s, hs.2⟩).1 hs.1)
  · exact kernel_le C' (isClosed_singleton.preimage hf) fun V hV hv s hs =>
      by_contra fun e => hv ⟨V, hV, rfl, s, hs, e⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact Set.mem_of_eq_of_mem (hfh ⟨s, hs⟩).symm (h ⟨s, hs⟩).2
  · intro x hx
    obtain ⟨s, e⟩ := hs ⟨x, hx⟩
    exact ⟨s.1, s.2, (hfh s).symm.trans (congrArg Subtype.val e)⟩
  · obtain ⟨V, hV, e⟩ := hI.subset (.inr ⟨I, hc, rfl⟩)
    obtain ⟨x, hx, hne⟩ := I.bot_or_exists_ne_one.resolve_left (hX.cuspGroup_spec hc).2.2
    obtain ⟨s, hs, rfl⟩ := (him hc hV e).subset hx
    exact ⟨V, hV, ⟨V, hV, rfl, s, hs, hne⟩, him hc hV e⟩
  · rintro ⟨V, hV, ⟨W, -, hW, s, hs, hne⟩, hIV⟩
    obtain e | ⟨J, hJ, e⟩ := hI.superset ⟨V, hV, rfl⟩
    · obtain ⟨t, rfl⟩ := C.exists_smul_eq hW.symm
      have ht := (C.mem_inertia_smul t s).1 hs
      have : f (t⁻¹ * s * t) = 1 := (hfh ⟨_, C.inertia_subset_geometric hV ht⟩).symm.trans
        (congrArg Subtype.val (e.subset ⟨_, ht, rfl⟩))
      exact (hne (by simpa [mul_eq_one_iff_eq_inv] using this)).elim
    · rwa [SetLike.coe_injective (hIV.trans (him hJ hV e.symm).symm)]

theorem IsHyperbolic.nonempty_model_iff (hX : X.IsHyperbolic) {p : ℕ} (hp : p.Prime) :
    Nonempty (X.Model K) ↔ ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ X.inertiaSets X.Δ.subtype X.proj := by
  constructor
  · rintro ⟨M⟩
    obtain ⟨h, hh, hM⟩ := M.exists_geometric hX
    let θ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨M.θ, M.θ_algebraMap⟩
    refine ⟨M.C.Ω, _, _, inferInstance, M.C.F, _, θ, h, M.f, hM p hp, M.continuous, fun e => ?_,
      hh, M.proj_apply⟩
    obtain ⟨s, hs⟩ := M.C.exists_lift θ (X.proj e)
    have : X.proj (M.f s) = X.proj e :=
      AlgEquiv.ext fun y => M.θ.injective ((M.proj_apply s y).trans (hs y).symm)
    obtain ⟨t, -, ht⟩ := M.map.ge (show (M.f s)⁻¹ * e ∈ X.Δ by simp [this])
    exact ⟨s * t, by simp [ht]⟩
  · rintro ⟨Ω, _, _, _, F, S, θ, h, f, hh, hf, -, hfh, hfθ⟩
    exact hX.nonempty_model_of_geometric F S h p hh θ θ.commutes f hf hfh hfθ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
