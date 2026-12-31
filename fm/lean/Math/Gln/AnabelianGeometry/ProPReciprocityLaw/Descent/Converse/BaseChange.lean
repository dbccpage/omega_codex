import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.TensorProduct
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Converse.ConstantExtension
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Models

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent.Converse
open IntermediateField AnabelianReciprocityLaw Forms.Rigidity Forms.Moduli Models
open scoped Pointwise Polynomial

variable {p : ℕ} {K : Type} (k : Type) [Field K] [Field k] [Algebra K k]

theorem exists_embedding {L : Type} [Field L] [Algebra K L] (hL : Algebra.trdeg K L = 1) {t : L}
    (ht : Transcendental K t) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (J : L →+* Ω),
      (∀ c, J (algebraMap K L c) = algebraMap k Ω (algebraMap K k c)) ∧ Algebra.trdeg k Ω = 1 ∧
      Transcendental k (J t) := by
  obtain ⟨Ω, field, algebra, closed, hΩ⟩ :
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω), IsAlgClosed Ω ∧ Algebra.trdeg k Ω = 1 := by
    refine ⟨AlgebraicClosure (FractionRing k[X]), inferInstance, inferInstance, inferInstance, ?_⟩
    have := IsLocalization.isAlgebraic (FractionRing k[X]) (nonZeroDivisors k[X])
    rw [← trdeg_add_eq k (FractionRing k[X]), ← trdeg_add_eq k k[X] (A := FractionRing k[X]),
      Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero, add_zero, add_zero]
  obtain ⟨x, hx⟩ : Algebra.Transcendental k Ω := trdeg_ne_zero_iff.1 (hΩ ▸ one_ne_zero)
  let _ := (Polynomial.aeval (R := K) t).toAlgebra
  let _ := ((Polynomial.aeval x).toRingHom.comp (Polynomial.mapRingHom (algebraMap K k))).toAlgebra
  have : FaithfulSMul K[X] L := (faithfulSMul_iff_algebraMap_injective ..).2 (transcendental_iff_injective.1 ht)
  have : FaithfulSMul K[X] Ω := (faithfulSMul_iff_algebraMap_injective ..).2
    ((transcendental_iff_injective.1 hx).comp (Polynomial.map_injective _ (algebraMap K k).injective))
  have := SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces.alg_of_trdeg hL ht
  let J : L →ₐ[K[X]] Ω := IsAlgClosed.lift
  have hJ (f : K[X]) : J (Polynomial.aeval t f) = Polynomial.aeval x (f.map (algebraMap K k)) := J.commutes f
  have : J t = x := by simpa using hJ .X
  exact ⟨Ω, field, algebra, closed, J, fun c => by simpa using hJ (.C c), hΩ, by simpa [this] using hx⟩

variable [CharZero K]

theorem algebraicClosure_eq_bot {F F' : Type} [Field F] [Algebra K F] [Field F'] [Algebra k F'] [IsFunctionField k F']
    {ε : F →+* F'} (h : IsConstantExtension (algebraMap K k) ε) (hF : Algebra.trdeg K F = 1)
    (hc : algebraicClosure K F = ⊥) : algebraicClosure k F' = ⊥ := by
  obtain ⟨t, ht⟩ := h.exists_transcendental
  algebraize [ε, (algebraMap k F').comp (algebraMap K k)]
  have : IsScalarTower K F F' := .of_algebraMap_eq fun c => (h.map_const c).symm
  exact eq_bot_iff.2 fun a ha => SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces.const_ext hF (fun _ h => hc.le (mem_algebraicClosure_iff.2 h)) ht
    h.adjoin_eq a (mem_algebraicClosure_iff.1 ha)

theorem exists_baseChange (C : FieldCurve K) : ∃ (C' : FieldCurve k) (J : C.Ω →+* C'.Ω) (ε : C.F →+* C'.F),
    C'.cusps = ∅ ∧ (∀ b, ε b = J b) ∧ IsConstantExtension (algebraMap K k) ε ∧ ∃ t : C.F, Transcendental k (J t) := by
  obtain ⟨t, ht⟩ : Algebra.Transcendental K C.F := trdeg_ne_zero_iff.1 (C.trdeg ▸ one_ne_zero)
  obtain ⟨Ω, _, _, _, J, hJ, hΩ, ht⟩ := exists_embedding k (trdeg_eq_one C) (mt IntermediateField.isAlgebraic_iff.2 ht)
  have := essFiniteType_iff.2 C.fg
  obtain ⟨L, ε, hε, h, hL, algebraic⟩ := exists_compositum (J.comp (algebraMap C.F C.Ω)) hJ hΩ (t := t) ht
  obtain ⟨fg, trdeg⟩ := (isFunctionField_iff k L).1 hL
  exact ⟨⟨Ω, L, essFiniteType_iff.1 fg, trdeg, algebraicClosure_eq_bot k h C.trdeg C.constants, algebraic, ∅,
    Set.finite_empty⟩, J, ε, rfl, hε, h, t, ht⟩

variable {k} in
theorem apply_eq_one_iff [RiemannExistence] {κ F P : Type} {C : FieldCurve k} (hC : C.cusps = ∅) [Field κ]
    [IsAlgClosed κ] [CharZero κ] [Algebra k κ] [Algebra.IsAlgebraic k κ] [Algebra κ C.Ω] [IsScalarTower k κ C.Ω]
    [Field F] [Algebra κ F] [IsFunctionField κ F] [Algebra F C.Ω] [IsScalarTower κ F C.Ω] [IsGalois F C.Ω]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (hP : IsProSurfaceGroup p (genus κ F) P) {j : Gal(C.Ω/F) →ₜ* C.geometric} (hj : Function.Surjective j)
    (same : ∀ s x, (j s).1 x = s x) {π : C.geometric →ₜ* P} (onto : Function.Surjective (π.comp j))
    (inertia : KillsInertia κ (π.comp j)) (s : C.geometric) : π s = 1 ↔ ∀ N : OpenNormalSubgroup C.geometric,
      C.kernel.subgroupOf C.geometric ≤ N.toSubgroup → IsPGroup p (C.geometric ⧸ N.toSubgroup) → s ∈ N := by
  have keeps (s) (V : ValuationSubring C.Ω) : (j s).1 • V = V ↔ s • V = V := by
    simp only [smul_valuationSubring_eq_iff, AlgEquiv.smul_def, same]
  refine ⟨fun hs N hN hp => ?_, fun h => eq_of_forall_mk_eq fun N => (QuotientGroup.eq_one_iff _).2 ?_⟩
  · obtain ⟨s, rfl⟩ := hj s
    refine mem_of_apply_eq_one hP onto inertia ⟨N.toOpenSubgroup.comap j.toMonoidHom j.continuous, N.isNormal'.comap _⟩
      (isPGroup_quotient_comap j.toMonoidHom hp) (fun w t ht => ?_) hs
    have hw : w.ring ∈ C.places :=
      ⟨w.ne_top, fun x hx => Layers.Places.mem_of_isAlgebraic w.algebraMap_mem (hx.tower_top _)⟩
    exact @hN (j t) (mem_kernel hC hw (mem_inertia hw (j t).2 ((keeps _ _).2 ht)))
  have ker : C.kernel ≤ π.toMonoidHom.ker.map C.geometric.subtype := by
    refine kernel_le (C.isClosed_geometric.isClosedMap_subtype_val _ (isClosed_singleton.preimage π.continuous))
      fun V hV s hs => ?_
    obtain ⟨t, e⟩ := hj ⟨s, C.inertia_subset_geometric hV hs⟩
    obtain rfl : (j t).1 = s := congrArg Subtype.val e
    exact ⟨j t, inertia ⟨V, hV.1, fun c => hV.2 _ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap⟩ t
      ((keeps _ _).1 (C.smul_eq_of_mem_inertia hs)), rfl⟩
  exact h ⟨N.toOpenSubgroup.comap π.toMonoidHom π.continuous, N.isNormal'.comap _⟩
    (fun t ht => Subgroup.ker_le_comap π.toMonoidHom N.toSubgroup
      ((Subgroup.mem_map_iff_mem C.geometric.subtype_injective).1 (ker ht)))
    (isPGroup_quotient_comap π.toMonoidHom (hP.1 N))

theorem nonempty_baseChange [RiemannExistence] [Fact p.Prime] {X : Extension K} (M : ProModel p X K)
    (hΔ : IsProPGroup p X.Δ) : Nonempty (ProModel p X k) := by
  have := compactSpace_Δ X
  have := Algebra.charZero_of_charZero K k
  obtain ⟨C, J, ε, complete, hε, extension, t, ht⟩ := exists_baseChange k M.C
  have hJ (c : K) : J (algebraMap K _ c) = algebraMap k _ (algebraMap K k c) :=
    (hε _).symm.trans (congrArg Subtype.val (extension.map_const c))
  have algebraic {x} (hx : IsAlgebraic K x) : IsAlgebraic k (J x) :=
    hx.ringHom_of_comp_eq (algebraMap K k) J (RingHom.injective _) (RingHom.ext fun c => (hJ c).symm)
  obtain ⟨r, continuous, hr⟩ := exists_restriction ε J hε
  let θ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨M.θ, M.θ_algebraMap⟩
  obtain ⟨Y, _, cover, const⟩ := M.exists_universalCover hΔ θ
  let J' := J.comp (algebraMap Y.E M.C.Ω)
  obtain ⟨π, hf, hπ⟩ : ∃ π : C.geometric →ₜ* X.Δ, (∀ s, (π s).1 = M.f (r s)) ∧ ∀ s y, J' (π s • y) = s.1 (J' y) :=
    ⟨⟨M.geometricHom.comp <| (r.comp C.geometric.subtype).codRestrict _ fun s => (M.C.mem_geometric _).2 fun x hx =>
      J.injective ((hr s x).trans ((C.mem_geometric s).1 s.2 _ (algebraic hx))),
      (M.continuous.comp (continuous.comp continuous_subtype_val)).subtype_mk _⟩, fun _ => rfl,
      fun s y => (congrArg J (cover.map_smul _ y)).trans (hr s _)⟩
  have old (b : M.C.F) : ∃ y : Y.F, J' y = J b :=
    let ⟨y, e⟩ := cover.mem_range b fun s _ _ => s.commutes b
    ⟨⟨y, Y.mem_level_top.2 (cover.forall_smul_eq_iff.2 fun s _ => e ▸ s.commutes b)⟩, congrArg J e⟩
  let i : AlgebraicClosure k →ₐ[k] C.Ω := IsAlgClosed.lift
  let _ := i.toAlgebra
  have := IsScalarTower.of_algHom i
  obtain ⟨σ, hσ⟩ := exists_comp_eq (F := AlgebraicClosure k) (J.comp M.θ) fun c =>
    (Models.isAlgebraic_iff i).1 (algebraic ((Algebra.IsAlgebraic.isAlgebraic c).algHom θ))
  replace hσ (c) : J' (algebraMap _ Y.E c) = algebraMap _ C.Ω (σ c) := (congrArg J (const c)).trans (hσ c).symm
  have hΩ := trdeg_eq_one C
  rw [← trdeg_add_eq k (AlgebraicClosure k), trdeg_eq_zero, zero_add] at hΩ
  obtain ⟨y, hy⟩ := old t
  have := essFiniteType_iff.2 Y.fg_level_top
  obtain ⟨F, ε', hε', extension', _, hF⟩ := exists_compositum (σ := σ) (J'.comp (algebraMap Y.F Y.E)) hσ hΩ (t := y)
    (show Transcendental _ (J' y) from hy ▸ ht.extendScalars _)
  replace hε' : ∀ y, algebraMap F C.Ω (ε' y) = J' y := hε'
  have := Algebra.charZero_of_charZero k C.Ω
  have := isGalois_of_isAlgClosed C.isAlgClosed hF
  obtain ⟨j, same⟩ : ∃ j : Gal(C.Ω/F) →ₜ* C.geometric, ∀ s x, (j s).1 x = s x := by
    have fixes (s : Gal(C.Ω/F)) (x) (hx : IsAlgebraic k x) : s x = x := by
      obtain ⟨c, rfl⟩ := (Models.isAlgebraic_iff i).1 hx
      exact s.commutes (algebraMap _ F c)
    let j : Gal(C.Ω/F) →* Gal(C.Ω/C.F) := .mk' (fun s => .ofRingEquiv (f := s.toRingEquiv) <|
      apply_eq_of_isConstantExtension extension s.toRingHom (fun c => fixes s _ (isAlgebraic_algebraMap c)) fun b => by
        obtain ⟨y, e⟩ := old b
        rw [IntermediateField.algebraMap_apply, hε, ← e, ← hε']
        exact s.commutes _) fun _ _ => rfl
    exact ⟨⟨j.codRestrict _ fun s => (C.mem_geometric _).2 (fixes s),
      (continuous_of_isOpen_stabilizer j (stabilizer_isOpen_of_isIntegral (K := F))).subtype_mk _⟩, fun _ _ => rfl⟩
  have hj : Function.Surjective j := fun s => ⟨.ofRingEquiv (f := s.1.toRingEquiv) <|
    apply_eq_of_isConstantExtension extension' s.1.toRingHom
      (fun c => (C.mem_geometric s).1 s.2 _ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap)
      fun y => hε' y ▸ (hπ s y).symm.trans (congrArg J' (Y.mem_level_top.1 y.2 _)),
    Subtype.ext (AlgEquiv.ext (same _))⟩
  have acts (s y) : J' (π.comp j s • y) = s (J' y) := (hπ _ y).trans (same s _)
  have onto := surjective_of_isConstantExtension Y extension' hε' acts
  refine ⟨C, complete, J.comp M.θ, fun c => (congrArg J (M.θ_algebraMap c)).trans (hJ c), M.f.comp r,
    M.continuous.comp continuous, fun s y => (congrArg J (M.proj_apply _ y)).trans (hr s _),
    Subgroup.ext fun e => ⟨fun ⟨s, hs, h⟩ => (hf ⟨s, hs⟩).trans h ▸ (π _).2, fun he => ?_⟩, fun s => ?_⟩
  · obtain ⟨s, h⟩ := onto ⟨e, he⟩
    exact ⟨j s, (j s).2, (hf _).symm.trans (congrArg Subtype.val h)⟩
  rw [MonoidHom.comp_apply, ← hf, OneMemClass.coe_eq_one]
  exact apply_eq_one_iff complete (extension'.genus_eq ▸ Y.isProSurfaceGroup hΔ) hj same onto (killsInertia Y hσ acts) s

end MainClauses.AnabelianReciprocity.ProP.Descent.Converse
