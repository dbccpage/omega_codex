import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.LevelCompatibility.LevelKernels

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {M : IntermediateField (Qb p) X'.Ω} {Q : Type} [Group Q] [TopologicalSpace Q] {k : ProPGrothendieck.Ge M →* Q}
  {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {π : X.Au → Q} {C : Set (ValuationSubring M)}
theorem isUnramifiedContinuousMap_map_one_inv (P : IsUnramifiedContinuousMap X t B J π) {s : X.Au} (h : s ∈ J) : π 1 = 1 ∧ π s⁻¹ = (π s)⁻¹ := by
  have h1 : π 1 = 1 := by simpa using P.mul 1 J.one_mem 1 J.one_mem
  exact ⟨h1, eq_inv_of_mul_eq_one_left (by rw [← P.mul _ (J.inv_mem h) _ h, inv_mul_cancel, h1])⟩
theorem exists_subgroup_preimage_openNormalSubgroup (P : IsUnramifiedContinuousMap X t B J π) (W : OpenNormalSubgroup Q) : ∃ J' : Subgroup X.Au, (∀ s, s ∈ J' ↔ s ∈ J ∧ π s ∈ W) ∧ AutomorphismCondition X (· ∈ J') := by
  obtain ⟨S, f, h⟩ := P.rc.2.2.2.2.2.1 1 one_pos
  obtain ⟨T, g, i⟩ := P.con W.toOpenSubgroup
  refine ⟨⟨⟨⟨{s | s ∈ J ∧ π s ∈ W}, fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, ?_⟩⟩, J.one_mem, ?_⟩, fun {a} ha => ⟨inv_mem ha.1, ?_⟩⟩, fun _ => Iff.rfl,
    S ∪ T, f.union g, fun s m => ⟨(h s (Fx_le_Fx_of_subset (by grind) m)).1, i s (Fx_le_Fx_of_subset (by grind) m)⟩⟩
  · rw [P.mul a ha.1 b hb.1]
    exact mul_mem ha.2 hb.2
  · rw [(isUnramifiedContinuousMap_map_one_inv P J.one_mem).1]
    exact one_mem W
  · rw [(isUnramifiedContinuousMap_map_one_inv P ha.1).2]
    exact inv_mem ha.2
variable (J π) in
def GuI (W : OpenNormalSubgroup Q) (θ : X'.Ω ≃ₐ[Qb p] X.Ω) (l : LevelKernelData k) : Prop :=
  ∀ s ∈ J, π s ∈ W → ∃ u : ProPGrothendieck.Ge M, (∀ x, s (θ x) = θ (u.1 x)) ∧ k u ∈ l.V ∧ l.q (k u) = l.q (π s)
theorem guI_eq_on_level (uq : InducingIsomorphismUnique) (P : IsUnramifiedContinuousMap X t B J π) {W θ θ'} {l : LevelKernelData k} (h : GuI J π W θ l) (h' : GuI J π W θ' l) : ∀ z ∈ l.L, θ z = θ' z := by
  obtain ⟨J', e, g⟩ := exists_subgroup_preimage_openNormalSubgroup P W
  have : ∀ {θ}, GuI J π W θ l → InducesGroupMap J' (l.q ∘ π) θ l.k' := fun h s m => by
    obtain ⟨u, a, b, c⟩ := h s ((e s).1 m).1 ((e s).1 m).2
    obtain ⟨u', a', b'⟩ := levelKernelData_exists_lift l b
    exact ⟨u', fun x => by rw [a, a'], b'.trans c⟩
  exact fun z m => uq p l.Y X' l.L l.k' l.lv.2.1 X J' _ θ θ' g (this h) (this h') z fun u _ => u.1.commutes ⟨z, m⟩
theorem levelKernel_key (uq : InducingIsomorphismUnique) (G : IsProPCurveGroup p C k) (P : IsUnramifiedContinuousMap X t B J π) {l1 l2 : LevelKernelData k} (le : ∀ a ∈ l2.V, a ∈ l1.V) {θ1 θ2}
    (h1 : GuI J π l1.V θ1 l1) (h2 : GuI J π l2.V θ2 l2) {s : X.Au} (hs : s ∈ J) {d : ProPGrothendieck.Ge M} (hd : k d = π s) :
    ∀ z ∈ l1.L, θ2 (d.1 z) = s (θ1 z) := by
  let σ : X.Ω ≃ₐ[Qb p] X.Ω := .ofRingEquiv (f := s.toRingEquiv) fun a => mem_Fx_iff_forall_apply_eq.1 (P.rc.2.2.1 hs) _ ⟨a, rfl⟩
  let θ := ((d.1.restrictScalars (Qb p)).trans θ2).trans σ.symm
  have e : ∀ z, s (θ z) = θ2 (d.1 z) := fun z => σ.apply_symm_apply _
  intro z m
  rw [← e, guI_eq_on_level uq P (W := l2.V) (θ := θ) (θ' := θ1) (l := l1) (fun r hr v => ?_) (fun r hr v => h1 r hr (le _ v)) z m]
  obtain ⟨w, hw⟩ := G.2.2.1 (π r)
  have e1 : π (s * r * s⁻¹) = k (d * w * d⁻¹) := by
    rw [P.mul _ (mul_mem hs hr) _ (inv_mem hs), P.mul _ hs _ hr, (isUnramifiedContinuousMap_map_one_inv P hs).2, map_mul, map_mul, map_inv, hd, hw]
  have e2 : k (d * w * d⁻¹) ∈ l2.V := by
    rw [map_mul, map_mul, map_inv, hw]
    exact l2.V.isNormal'.conj_mem _ v _
  obtain ⟨u, a, b, c⟩ := h2 _ (mul_mem (mul_mem hs hr) (inv_mem hs)) (e1 ▸ e2)
  refine ⟨d⁻¹ * u * d, fun x => s.injective ?_, ?_, ?_⟩
  · rw [e, geometric_group_mul_apply, geometric_group_mul_apply, geometric_group_apply_inv_apply, ← a, ← e]
    simp
  · rw [map_mul, map_mul, map_inv]
    exact levelKernelData_conj_mem l1 (le _ b) _
  · rw [levelKernelData_conj_eq_of_le G l1 l2 le d u _ b e2 (e1 ▸ c), ← hw]
    congr 2
    group
theorem levelCompatibility_of_inducingIsomorphismUnique (_co : RestrictionCompositionFormRules) (lf : LF) (uq : InducingIsomorphismUnique) : LevelCompatibility := by
  intro p _ X' hp M C Q _ _ _ _ k G ab X t B J π P
  have := G.1.2.2.2.1
  obtain ⟨_, -, -⟩ := compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)
  obtain ⟨_, _, -, hl⟩ := lf p X' hp M C Q k G ab
  have cof : ∀ N : OpenSubgroup Q, ∃ l : LevelKernelData k, l.V.toOpenSubgroup ≤ N := fun N => by
    obtain ⟨V, L, Y, k', q, a, b, -⟩ := hl N
    exact ⟨⟨V, L, Y, k', q, b⟩, a⟩
  refine ⟨fun θ θ' h h' z m => ?_, fun N H => ?_⟩
  · obtain ⟨l, -⟩ := cof ⊤
    have : ∀ {θ}, InducesGroupMap J π θ k → GuI J π l.V θ l := fun h s m v => by
      obtain ⟨u, a, b⟩ := h s m
      exact ⟨u, a, b ▸ v, by rw [b]⟩
    exact guI_eq_on_level uq P (this h) (this h') z (l.lv.1 m)
  let I := {l : LevelKernelData k // l.V.toOpenSubgroup ≤ N}
  have cof' : ∀ N' : OpenSubgroup Q, ∃ l : I, l.1.V.toOpenSubgroup ≤ N' := fun N' => by
    obtain ⟨l, h⟩ := cof (N ⊓ N')
    exact ⟨⟨l, h.trans inf_le_left⟩, h.trans inf_le_right⟩
  have two : ∀ a b : I, ∃ c : I, (∀ x ∈ c.1.V, x ∈ a.1.V) ∧ ∀ x ∈ c.1.V, x ∈ b.1.V := fun a b => by
    obtain ⟨c, h⟩ := cof' (a.1.V.toOpenSubgroup ⊓ b.1.V.toOpenSubgroup)
    exact ⟨c, fun x m => (h m).1, fun x m => (h m).2⟩
  have : ∀ l : I, ∃ θ, GuI J π l.1.V θ l.1 := fun l => by
    obtain ⟨J', e, -⟩ := exists_subgroup_preimage_openNormalSubgroup P l.1.V
    obtain ⟨θ, h⟩ := H _ _ _ _ _ J' l.2 l.1.lv e
    refine ⟨θ, fun s m v => ?_⟩
    obtain ⟨u', a, b⟩ := h s ((e s).2 ⟨m, v⟩)
    obtain ⟨u, a', b', c'⟩ := levelKernelData_exists_restrict l.1 u'
    exact ⟨u, fun x => by rw [a, a'], b', c'.symm.trans b⟩
  choose θ hθ using this
  have one : ∀ a c : I, (∀ x ∈ c.1.V, x ∈ a.1.V) → ∀ z ∈ a.1.L, θ c z = θ a z := fun a c le =>
    levelKernel_key uq G P le (hθ a) (hθ c) J.one_mem (d := 1) (by rw [map_one, (isUnramifiedContinuousMap_map_one_inv P J.one_mem).1])
  obtain ⟨o, -⟩ := cof' ⊤
  have : ∀ l : I, ∃ g : ProPGrothendieck.Ge M, ∀ x, θ o (g.1 x) = θ l x := fun l => by
    obtain ⟨c, h1, h2⟩ := two l o
    obtain ⟨g, e⟩ := exists_geometric_element_eq_ringEquiv (M := M) ((θ l).trans (θ o).symm).toRingEquiv fun z m => (θ o).symm_apply_eq.2
      ((one l c h1 z (l.1.lv.1 m)).symm.trans (one o c h2 z (o.1.lv.1 m)))
    exact ⟨g, fun x => by rw [e]; exact (θ o).apply_symm_apply _⟩
  choose g hg using this
  have cl : ∀ l : I, IsClosed {x | (k (g l))⁻¹ * x ∈ l.1.V} := fun l => l.1.V.toOpenSubgroup.isClosed.preimage (continuous_const_mul _)
  have mono : ∀ a c : I, (∀ x ∈ c.1.V, x ∈ a.1.V) → {x | (k (g c))⁻¹ * x ∈ c.1.V} ⊆ {x | (k (g a))⁻¹ * x ∈ a.1.V} := fun a c le x m => by
    have := mul_mem ((levelKernelData_mem_iff_fixes a.1 ((g a)⁻¹ * g c)).2 fun z m => (θ a).injective (by rw [← hg, geometric_group_mul_apply, geometric_group_apply_inv_apply, hg, one a c le z m])) (le _ m)
    rwa [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] at this
  have : Nonempty I := ⟨o⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    (fun a b => let ⟨c, h1, h2⟩ := two a b; ⟨c, mono a c h1, mono b c h2⟩)
    (fun l => ⟨k (g l), show (k (g l))⁻¹ * k (g l) ∈ l.1.V by rw [inv_mul_cancel]; exact one_mem _⟩) (fun l => (cl l).isCompact) cl
  obtain ⟨x, rfl⟩ := G.2.2.1 x
  let τ := (x.1.restrictScalars (Qb p)).trans (θ o)
  have hτ : ∀ (l : I) (d : ProPGrothendieck.Ge M), ∀ z ∈ l.1.L, τ (d.1 z) = θ l (d.1 z) := fun l d z m => by
    have := levelKernelData_conj_mem l.1 (Set.mem_iInter.1 hx l) (k d)
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at this
    conv_rhs => rw [← (levelKernelData_mem_iff_fixes l.1 _).1 this z m, geometric_group_mul_apply, geometric_group_mul_apply, geometric_group_apply_inv_apply, ← hg, geometric_group_mul_apply, geometric_group_apply_inv_apply]
    rfl
  refine ⟨τ, fun s hs => ?_⟩
  obtain ⟨d, hd⟩ := G.2.2.1 (π s)
  have eq : ∀ l : I, ∀ z ∈ l.1.L, s (τ z) = τ (d.1 z) := fun l z m => by
    rw [hτ l d z m, levelKernel_key uq G P (fun _ h => h) (hθ l) (hθ l) hs hd z m]
    exact congrArg s (hτ l 1 z m)
  obtain ⟨u, e⟩ := exists_geometric_element_eq_ringEquiv (M := M) ((τ.toRingEquiv.trans s.toRingEquiv).trans τ.symm.toRingEquiv) fun z m =>
    τ.symm_apply_eq.2 ((eq o z (o.1.lv.1 m)).trans (congrArg τ (d.1.commutes ⟨z, m⟩)))
  have e' : ∀ x, s (τ x) = τ (u.1 x) := fun x => by rw [e]; exact (τ.apply_symm_apply _).symm
  refine ⟨u, e', ?_⟩
  rw [← hd, eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  by_contra n
  obtain ⟨U, -, oU, -, sU⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M (qt_of_gh G) {k (d⁻¹ * u)}ᶜ isOpen_compl_singleton (Ne.symm n)
  obtain ⟨l, h⟩ := cof' ⟨U, oU⟩
  refine sU (h ((levelKernelData_mem_iff_fixes l.1 _).2 fun z m => ?_)) rfl
  rw [geometric_group_mul_apply, τ.injective ((e' z).symm.trans (eq l z m)), geometric_group_inv_apply_apply]
end ProPGrothendieck.HyperbolicCurves
