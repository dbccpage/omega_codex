import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.DecompositionGroupClosed

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace SenTheoryCharts
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  {F : Type} [Field F] [Algebra ℚ_[p] F] [Algebra F X.Ω] [IsScalarTower ℚ_[p] F X.Ω] [Algebra.IsAlgebraic F X.Ω]
omit [CompactSpace E] in
theorem exists_integral_gl_lift {n : Type} [Fintype n] [DecidableEq n] (ρ : E →* Matrix n n ℚ_[p]) (c : Continuous ρ) (h : ∀ e i j, ‖ρ e i j‖ ≤ 1) :
    ∃ ρ' : E →* GL n ℤ_[p], Continuous ρ' ∧ ∀ e, (ρ' e).1.map (↑) = ρ e := by
  have inj : Function.Injective (PadicInt.Coe.ringHom (p := p)).mapMatrix (α := Matrix n n ℤ_[p]) := map_injective Subtype.val_injective
  let z : E →* Matrix n n ℤ_[p] := ⟨⟨fun e => of fun i j => ⟨ρ e i j, h e i j⟩, inj ((map_one ρ).trans (map_one (PadicInt.Coe.ringHom (p := p)).mapMatrix).symm)⟩, fun a b => inj (by rw [map_mul]; exact map_mul ρ a b)⟩
  have cz : Continuous z := continuous_matrix fun i j => (c.matrix_elem i j).subtype_mk _
  exact ⟨z.toHomUnits, Units.continuous_iff.2 ⟨cz, cz.comp continuous_inv⟩, fun e => rfl⟩
theorem operatorCompared_decomposition_groups_of_surjective (wh : RelativeSenInput) (hp : p ≠ 2) (fg : (⊤ : IntermediateField ℚ_[p] F).FG) (dm : Algebra.trdeg ℚ_[p] F = 1) {D : Set (ValuationSubring F)} (hD : D.Finite) {d : ℕ}
    (π : E →* (X.Ω ≃ₐ[F] X.Ω)) (ρ : E →* Matrix (Fin d) (Fin d) ℚ_[p]) (cπ : Continuous π) (sπ : Function.Surjective π) (c : Continuous ρ) (h : ∀ e i j, ‖ρ e i j‖ ≤ 1)
    (ur : ∀ W : X.ValuationRings, ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] W → W.comap (algebraMap F X.Ω) ∉ D → ∀ e, (∀ y ∈ W, W.valuation (π e y - y) < 1) → ρ e = 1)
    {V : X.ValuationRings} (v : ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] V) (n : V.comap (algebraMap F X.Ω) ∉ D) :
    operatorComparedAlongFamily {e | ∀ y, π e y ∈ V ↔ y ∈ V} {B | ∃ W : X.ValuationRings, ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.comap (algebraMap F X.Ω) ∉ D ∧ B = {e | ∀ y, π e y ∈ W ↔ y ∈ W}}
      (fun e => X.res ((π e).restrictScalars ℚ_[p])) ρ := by
  obtain ⟨z, cz, hz⟩ := exists_integral_gl_lift ρ c h
  have : IsAlgClosure F X.Ω := ⟨inferInstance, inferInstance⟩
  have one : ∀ e, ρ e = 1 → z e = 1 := fun e k => Units.ext (map_injective Subtype.val_injective ((hz e).trans (k.trans (by
    exact (map_one (PadicInt.Coe.ringHom (p := p)).mapMatrix).symm))))
  obtain ⟨ρ', hρ⟩ : ∃ ρ' : (X.Ω ≃ₐ[F] X.Ω) →* GL (Fin d) ℤ_[p], ∀ e, ρ' (π e) = z e :=
    ⟨π.liftOfSurjective sπ ⟨z, fun e k => one e (ur V v n e fun y _ => by rw [MonoidHom.mem_ker.1 k]; simp)⟩, fun e => π.liftOfRightInverse_comp_apply _ _ _ e⟩
  have q : Topology.IsQuotientMap π := cπ.isClosedMap.isQuotientMap cπ sπ
  have o := (MonoidHom.isOpenQuotientMap_of_isQuotientMap q).isOpenMap
  have bz : ∀ e, (z e).1.map (zC p) = bc (ρ e) := fun e => by rw [← hz]; rfl
  have nr : ∀ (W : X.ValuationRings) T, HasBasisRelationNearIdentity p ρ' W T ↔ EventuallyMatrixRelation {e | ∀ y, π e y ∈ W ↔ y ∈ W} (fun e => X.res ((π e).restrictScalars ℚ_[p])) ρ T := fun W T => by
    rw [senOperator_nr ρ' fg]
    refine exists_congr fun P => ⟨fun ⟨S, f, k⟩ => ?_, fun k => ?_⟩
    · have : {g : X.Ω ≃ₐ[F] X.Ω | ∀ x ∈ S, g x = x} ∈ 𝓝 (π 1) := by rw [map_one]; exact mem_nhds_one_iff_finite_fixing.2 ⟨S, f, fun _ a => a⟩
      filter_upwards [cπ.continuousAt.preimage_mem_nhds this] with e a b
      have := k ((π e).restrictScalars ℚ_[p]) (mem_Fx_iff_forall_apply_eq.2 a) (smul_valuationSubring_eq_iff₂.2 b)
      rwa [repExtendByOne_eq, hρ, bz] at this
    · obtain ⟨S, hS⟩ := exists_isFiniteGeneratingSet_of_fg (X := X) fg
      have := o.image_mem_nhds k
      rw [map_one] at this
      obtain ⟨R, f, m⟩ := exists_finite_fixing_subset_of_mem_nhds_one₂ this
      refine ⟨S ∪ R, hS.1.union f, fun s hs e => ?_⟩
      obtain ⟨g, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq hS).1 (Fx_le_Fx_of_subset Set.subset_union_left hs)
      obtain ⟨t, a, rfl⟩ := m g (Fx_le_Fx_of_subset Set.subset_union_right hs)
      rw [repExtendByOne_eq, hρ, bz]
      exact a (smul_valuationSubring_eq_iff₂.1 e)
  obtain ⟨Θ, a, b, k⟩ := wh p F X.Ω D d ρ' hp fg dm hD (q.continuous_iff.2 (cz.congr fun e => (hρ e).symm)) (fun W w u s l => by
    obtain ⟨e, rfl⟩ := sπ s
    rw [hρ, one e (ur W w u e l)]) V ⟨v, n⟩
  refine ⟨Θ, (nr V _).1 a, fun w P l => (nr V _).1 (b w P l), ?_⟩
  rintro _ ⟨W, w, u, rfl⟩ Ξ l Φ b
  refine k W ⟨w, u⟩ Ξ ((nr W _).2 l) Φ fun T θ x y => b T θ x fun A hA => y A fun s => ?_
  obtain ⟨e, rfl⟩ := sπ s
  rw [hρ, hz]; exact hA e
omit [Algebra.IsAlgebraic F X.Ω] in
theorem finite_image_comap_fiber (hp : p ≠ 2) (fg : (⊤ : IntermediateField ℚ_[p] F).FG) {t : X.Ω} (ht : Transcendental (Qb p) t) (z : Qb p) :
    ((fun W : X.ValuationRings => W.comap (algebraMap F X.Ω)) '' X.PP t {z}).Finite := by
  obtain ⟨S, hS⟩ := exists_isFiniteGeneratingSet_of_fg (X := X) fg
  have fl : ∀ f, algebraMap F X.Ω f ∈ IntermediateField.adjoin (Qb p) S := fun f =>
    (mem_adjoin_Qb_iff_mem_adjoin_union_Cs S _).2 (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left ((hS.2 _).2 ⟨f, rfl⟩))
  refine ((finite_comap_image_places_over_point ev_holds₂ hp hS.1 ht z).image fun U => U.comap ((algebraMap F X.Ω).codRestrict _ fl)).subset ?_
  rintro _ ⟨W, w, rfl⟩
  exact ⟨_, ⟨W, w, rfl⟩, rfl⟩
omit [Algebra.IsAlgebraic F X.Ω] in
theorem exists_place_comap_not_mem (hp : p ≠ 2) (dm : Algebra.trdeg ℚ_[p] F = 1) {D : Set (ValuationSubring F)} (hD : D.Finite) :
    ∃ V : X.ValuationRings, ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] V ∧ V.comap (algebraMap F X.Ω) ∉ D := by
  obtain ⟨f, hf⟩ : Algebra.Transcendental ℚ_[p] F := trdeg_ne_zero_iff.1 (dm ▸ one_ne_zero)
  have ht : Transcendental (Qb p) (algebraMap F X.Ω f) := fun a => hf ((isAlgebraic_algebraMap_iff (algebraMap F X.Ω).injective).1 (isAlgebraic_padic_iff_mem_Cs.2 (isAlgebraic_Qb_iff_mem_Cs.1 a)))
  choose V v using fun k : ℕ => (((ev_holds₂ p X hp).2 _ ht).2.1 k).1
  by_contra! h
  refine Set.infinite_of_injective_forall_mem (f := fun k => (V k).comap (algebraMap F X.Ω)) (fun k l e => ?_) (fun k => h _ (v k).1) hD
  have a := Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((mem_and_ev_eq_iff_valuation_sub_c_lt_one (v k).1).1 (v k).2)
  have b := SetLike.ext_iff.1 e (f - k)⁻¹
  simp only [ValuationSubring.mem_comap, map_inv₀, map_sub, map_natCast] at a b
  rw [b, ← Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_natCast X.c] at a
  exact Nat.cast_injective ((ev_eq_of_valuation_sub_c_lt_one (v l).1 a).symm.trans (v l).2.2)
theorem operatorCompared_decomposition_groups (wh : RelativeSenInput) (hp : p ≠ 2) (fg : (⊤ : IntermediateField ℚ_[p] F).FG) (dm : Algebra.trdeg ℚ_[p] F = 1) {D : Set (ValuationSubring F)} (hD : D.Finite)
    {n : Type} [Fintype n] [DecidableEq n]
    (π : E →* (X.Ω ≃ₐ[F] X.Ω)) (ρ : E →* Matrix n n ℚ_[p]) (cπ : Continuous π) (oπ : IsOpen (π.range : Set (X.Ω ≃ₐ[F] X.Ω))) (c : Continuous ρ) (h : ∀ e i j, ‖ρ e i j‖ ≤ 1)
    (ur : ∀ W : X.ValuationRings, ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] W → W.comap (algebraMap F X.Ω) ∉ D → ∀ e, (∀ y ∈ W, W.valuation (π e y - y) < 1) → ρ e = 1)
    {V : X.ValuationRings} (v : ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] V) (u : V.comap (algebraMap F X.Ω) ∉ D) :
    operatorComparedAlongFamily {e | ∀ y, π e y ∈ V ↔ y ∈ V} {B | ∃ W : X.ValuationRings, ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.comap (algebraMap F X.Ω) ∉ D ∧ B = {e | ∀ y, π e y ∈ W ↔ y ∈ W}}
      (fun e => X.res ((π e).restrictScalars ℚ_[p])) ρ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  have := isGalois_of_isAlgClosed_charZero F X.Ω
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField F X.Ω, L.fixingSubgroup = π.range := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨π.range, π.range.isClosed_of_isOpen oπ⟩⟩
  have : FiniteDimensional F L := (InfiniteGalois.isOpen_iff_finite L).1 (hL ▸ oπ)
  have := IntermediateField.fg_top_iff.1 fg
  have : IsScalarTower ℚ_[p] L X.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have fg' : (⊤ : IntermediateField ℚ_[p] L).FG := IntermediateField.fg_top_iff.2 (Algebra.EssFiniteType.comp ℚ_[p] F L)
  have dm' : Algebra.trdeg ℚ_[p] L = 1 := by rw [← trdeg_add_eq ℚ_[p] F (A := L), dm, trdeg_eq_zero, add_zero]
  let π' : E →* (X.Ω ≃ₐ[L] X.Ω) := (IntermediateField.fixingSubgroupEquiv L).toMonoidHom.comp (π.codRestrict _ fun e => hL ▸ ⟨e, rfl⟩)
  let D' := (fun W : X.ValuationRings => W.comap (algebraMap L X.Ω)) '' {W | ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.comap (algebraMap F X.Ω) ∈ D}
  have k : ∀ W : X.ValuationRings, ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] W → (W.comap (algebraMap L X.Ω) ∈ D' ↔ W.comap (algebraMap F X.Ω) ∈ D) := fun W w => ⟨fun ⟨U, a, b⟩ =>
    cast (congrArg (· ∈ D) (ValuationSubring.ext _ _ fun f => SetLike.ext_iff.1 b (algebraMap F L f))) a.2, fun a => ⟨W, ⟨w, a⟩, rfl⟩⟩
  have hD' : D'.Finite := by
    refine (hD.biUnion (t := fun e => (fun W : X.ValuationRings => W.comap (algebraMap L X.Ω)) '' {W | ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.comap (algebraMap F X.Ω) = e}) fun e _ => ?_).subset ?_
    · rcases Set.eq_empty_or_nonempty {W : X.ValuationRings | ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.comap (algebraMap F X.Ω) = e} with h | ⟨U, u, rfl⟩
      · simp [h]
      obtain ⟨f, h⟩ := exists_algebraMap_not_mem_of_ne_top (F := F) u.1
      refine (finite_image_comap_fiber hp fg' (transcendental_inv_of_not_mem u h) 0).subset (Set.image_mono fun W w => ⟨w.1, inv_mem_and_ev_inv_eq_zero_of_notMem w.1 fun a => h ?_⟩)
      exact ValuationSubring.mem_comap.1 (w.2 ▸ ValuationSubring.mem_comap.2 a)
    · rintro _ ⟨W, w, rfl⟩
      exact Set.mem_biUnion w.2 ⟨W, ⟨w.1, rfl⟩, rfl⟩
  let ε := Fintype.equivFin n
  obtain ⟨Θ, a, b, l⟩ := operatorComparedAlongFamily_submatrix ε (ρ' := ρ) (fun s => by simp) (operatorCompared_decomposition_groups_of_surjective wh hp fg' dm' hD' π' ((reindexAlgEquiv ℚ_[p] ℚ_[p] ε).toMonoidHom.comp ρ)
    (continuous_of_continuousAt_one π' fun U m => by
      rw [map_one] at m
      obtain ⟨T, f, m⟩ := mem_nhds_one_iff_finite_fixing.1 m
      have : {g : X.Ω ≃ₐ[F] X.Ω | ∀ x ∈ T, g x = x} ∈ 𝓝 (π 1) := by rw [map_one]; exact mem_nhds_one_iff_finite_fixing.2 ⟨T, f, fun _ a => a⟩
      exact mem_map.2 (mem_of_superset (cπ.continuousAt.preimage_mem_nhds this) fun e a => m _ a))
    (fun s => by
      obtain ⟨e, a⟩ := hL.le ((IntermediateField.fixingSubgroupEquiv L).symm s).2
      exact ⟨e, AlgEquiv.ext fun x => AlgEquiv.congr_fun a x⟩)
    (c.matrix_submatrix _ _) (fun e i j => h e _ _) (fun W w u e a => by rw [MonoidHom.comp_apply, ur W w (mt (k W w).2 u) e a, map_one]) v (mt (k V v).1 u))
  exact ⟨Θ, a, b, fun B ⟨W, w, u, e⟩ => l B ⟨W, w, mt (k W w).1 u, e⟩⟩
end
variable {p : ℕ} [Fact p.Prime]
theorem norm_eq_spectralNorm_of_embedding {K L : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (i : L →+* Qb p)
    (h : ∀ x : ℚ_[p], i (algebraMap K L (algebraMap ℚ_[p] K x)) = algebraMap _ _ x) (c : L) : ‖i c‖ = spectralNorm K L c := by
  have a : ∀ x : K, ‖i (algebraMap K L x)‖ = ‖x‖ := fun x =>
    (spectralNorm_unique_field_norm_ext (K := ℚ_[p]) (f := (NormedField.toAbsoluteValue (Qb p)).comp (i.comp (algebraMap K L)).injective)
      (fun y => (congrArg norm (h y)).trans (norm_algebraMap' _ y)) x).trans
      (spectralNorm_unique_field_norm_ext (K := ℚ_[p]) (f := NormedField.toAbsoluteValue K) (fun y => norm_algebraMap' K y) x).symm
  have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [← a, ← a, ← a, map_add, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let _ : NontriviallyNormedField K := ⟨(NontriviallyNormedField.non_trivial (α := ℚ_[p])).elim fun x k => ⟨algebraMap _ K x, by rwa [norm_algebraMap']⟩⟩
  exact spectralNorm_unique_field_norm_ext (K := K) (f := (NormedField.toAbsoluteValue (Qb p)).comp i.injective) a c
theorem fp_of : RelativeSenInput → BasePointGroupDescription := by
  intro wh p _ K Ω _ _ _ _ _ _ F D hp ⟨fg, dm, _, al, hD⟩
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (Qb p) Ω := (IsAlgClosed.lift (R := ℚ_[p]) (S := Qb p) (M := Ω)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := IsScalarTower.of_algebraMap_eq fun x => ((IsAlgClosed.lift (R := ℚ_[p]) (S := Qb p) (M := Ω)).commutes x).symm
  have := IntermediateField.essFiniteType_iff.2 fg
  have : IsScalarTower ℚ_[p] F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have fg' : (⊤ : IntermediateField ℚ_[p] F).FG := IntermediateField.fg_top_iff.2 (Algebra.EssFiniteType.comp ℚ_[p] K F)
  have dm' : Algebra.trdeg ℚ_[p] F = 1 := by
    have := trdeg_add_eq ℚ_[p] K (A := F)
    rw [dm, trdeg_eq_zero, zero_add] at this
    exact this.symm
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  refine ⟨isGalois_of_isAlgClosed_charZero F Ω, ?_⟩
  let X := frameOfTrdegOne p Ω (trdeg_eq_one_of_isAlgebraic₂ p F Ω dm')
  have ag : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic ℚ_[p] x := fun x => ⟨fun h => h.restrictScalars ℚ_[p], fun h => h.tower_top K⟩
  have pl : ∀ V : ValuationSubring Ω, ProPGrothendieck.IsPlaceTrivialOnConstants K V ↔ ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] V := fun V => by simp only [ProPGrothendieck.IsPlaceTrivialOnConstants, ag]
  have cs : ∀ x : Ω, IsAlgebraic K x ↔ x ∈ X.ConstantField₃ := fun x => (ag x).trans (isAlgebraic_padic_iff_mem_Cs (X := X))
  let ε : Qb p ≃+* algebraicClosure K Ω := .ofBijective (X.c.codRestrict _ fun a => mem_algebraicClosure_iff.2 ((cs _).2 ⟨a, rfl⟩))
    ⟨RingHom.injective _, fun x => ((cs _).1 (mem_algebraicClosure_iff.1 x.2)).imp fun a h => Subtype.ext h⟩
  let t : (Ω ≃ₐ[F] Ω) →* X.Au := ⟨⟨fun s => s.restrictScalars ℚ_[p], rfl⟩, fun _ _ => rfl⟩
  obtain ⟨V, v, u⟩ := exists_place_comap_not_mem (X := X) hp dm' hD
  have hB : ∀ s, s ∈ (MulAction.stabilizer X.Au V).comap t ↔ ∀ y, s y ∈ V ↔ y ∈ V := fun s => smul_valuationSubring_eq_iff₂ (X := X) (s := t s)
  refine ⟨X.res.comp t, (algebraMap (Qb p) ℂ_[p]).comp ε.symm.toRingHom, V, (MulAction.stabilizer X.Au V).comap t, continuous_of_continuousAt_one _ fun U m => ?_,
    Subgroup.ext fun s => (res_eq_one_iff_fixes_Cs (X := X)).trans (mem_Fx_iff_forall_apply_eq.trans ?_), fun s => cyclotomicCharacter_eq_chi₂ (X := X) (t s), fun c => ?_, fun s σ i h z => ?_, ⟨(pl V).2 v, u⟩, hB,
    ?_, fun s e g y hy => ?_, fun U m => ?_, fun E n _ _ _ _ _ _ π ρ cπ oπ c h ur => ?_⟩
  · rw [map_one] at m
    obtain ⟨T, f, m⟩ := mem_nhds_one_iff_finite_fixing.1 m
    exact mem_nhds_one_iff_finite_fixing.2 ⟨X.c '' T, f.image _, fun g a => m _ fun x hx => X.c.injective ((c_res_eq_apply_c (t g) x).trans (a _ ⟨x, hx, rfl⟩))⟩
  · rw [ProPGrothendieck.Ge, mem_fixingSubgroup_iff]
    exact forall_congr' fun x => imp_congr (cs x).symm Iff.rfl
  · exact (PadicComplex.norm_extends _ _).trans (norm_eq_spectralNorm_of_embedding ε.symm.toRingHom (fun x => ε.symm_apply_eq.2 (Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) Ω x))) c)
  · refine congrFun (coe_eq_res_smul_of_continuous (X := X) (s := t s) (σ := σ) i.continuous fun a b k => ?_) z
    exact show σ (algebraMap (Qb p) ℂ_[p] a) = algebraMap (Qb p) ℂ_[p] b by simpa using (h (ε a) (ε b) k.symm).symm
  · exact Set.ext hB ▸ isClosed_decomposition_group V
  · have b := ev_smul_apply_of_fixes_c (s := t s) v (mem_Fx_Cs_iff.1 (res_eq_one_iff_fixes_Cs.1 g)) hy
    have c := ((hB s).1 e y).2 hy
    rw [show t s • V = V from e] at b
    exact (ev_eq_zero_iff_valuation_lt_one v (sub_mem c hy)).1 (by rw [place_ev_sub v c hy]; exact sub_eq_zero.2 b)
  · obtain ⟨S, hS⟩ := exists_isFiniteGeneratingSet_of_fg (X := X) fg'
    obtain ⟨R, f, m⟩ := exists_finite_fixing_subset_of_mem_nhds_one₂ (X := X) m
    obtain ⟨O, k⟩ := ((ev_holds₂ p X hp).1 V v).2.2.2 _ (hS.1.union f)
    filter_upwards [O.isOpen.mem_nhds O.one_mem] with σ a
    obtain ⟨s, hs, b, c⟩ := k σ a
    obtain ⟨g, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq hS).1 (Fx_le_Fx_of_subset Set.subset_union_left hs)
    exact ⟨g, m g (Fx_le_Fx_of_subset Set.subset_union_right hs), b, c⟩
  · obtain ⟨Θ, a, b, k⟩ := operatorCompared_decomposition_groups (X := X) wh hp fg' dm' hD π ρ cπ oπ c h (fun W w u => ur W ⟨(pl W).2 w, u⟩) v u
    have e : π ⁻¹' ((MulAction.stabilizer X.Au V).comap t) = {e | ∀ y, π e y ∈ V ↔ y ∈ V} := Set.ext fun e => hB _
    rw [e]
    refine ⟨Θ, a, b, fun g => k _ ⟨t g • V, Pl_smul_valuationSubring v _, fun m => u (cast (congrArg (· ∈ D) (ValuationSubring.ext _ _ fun f => ?_)) m), Set.ext fun e => ?_⟩⟩
    · simp only [ValuationSubring.mem_comap]
      rw [← apply_mem_smul_valuationSubring_iff (s := t g) (V := V)]
      exact (g.commutes f).symm ▸ Iff.rfl
    · refine Iff.trans ?_ (smul_valuationSubring_eq_iff₂ (X := X) (s := t (π e)))
      show t (g⁻¹ * π e * g) • V = V ↔ _
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff]
end ProPGrothendieck.SurfaceGroupOuterActions.C
