import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Topology MulAction
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {G Y B : Type} [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace B] [T2Space B] [MulAction G Y] [ContinuousSMul G Y] {π : Y → B} {U : Set B}
theorem isClosed_orbit_relation_of_isClosed {C : Set G} (c : IsClosed C) : IsClosed {z : Y × Y | ∃ g ∈ C, g • z.1 = z.2} := by
  convert ((c.isCompact.prod isCompact_univ).image (f := fun z : G × Y => (z.2, z.1 • z.2)) (by fun_prop)).isClosed
  exact Set.ext fun z => ⟨fun ⟨g, m, o⟩ => ⟨(g, z.1), ⟨m, trivial⟩, Prod.ext rfl o⟩, by rintro ⟨z, m, rfl⟩; exact ⟨_, m.1, rfl⟩⟩
variable (c : Continuous π) (s : Surjective π) (o : ∀ y y', π y = π y' ↔ ∃ g : G, g • y = y')
include c s o
theorem exists_quotient_forallOrbitFibration {H : Type} [Group H] [TopologicalSpace H] [Pf H] {ρ : G →* H} (c' : Continuous ρ) (s' : Surjective ρ) (f : ∀ g y, π y ∈ U → g • y = y → ρ g = 1) : ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z) (_ : MulAction H Z) (_ : ContinuousSMul H Z)
    (q : Y → Z) (ϖ : Z → B), IsQuotientMap q ∧ (∀ y, ϖ (q y) = π y ∧ (∀ g, q (g • y) = ρ g • q y) ∧ ∀ y', q y = q y' ↔ ∃ g ∈ ρ.ker, g • y = y') ∧ ∀ R, ForallOrbitFibration R → R H Z B ϖ U := by
  obtain ⟨Z, _, q, k, e⟩ : ∃ (Z : Type) (_ : TopologicalSpace Z) (q : Y → Z), IsOpenQuotientMap q ∧ ∀ y y', q y = q y' ↔ ∃ g ∈ ρ.ker, g • y = y' := ⟨_, _, _, isOpenQuotientMap_quotientMk (Γ := ρ.ker),
    fun y y' => eq_comm.trans (Quotient.eq.trans ⟨fun ⟨g, o⟩ => ⟨g, g.2, o⟩, fun ⟨g, m, o⟩ => ⟨⟨g, m⟩, o⟩⟩)⟩
  have := k.1.compactSpace k.2
  have := (t2Space_iff_of_isOpenQuotientMap k).2 (by simp only [e]; exact isClosed_orbit_relation_of_isClosed (isClosed_singleton.preimage c'))
  obtain ⟨m, hm⟩ : ∃ m : H → Z → Z, ∀ g y, m (ρ g) (q y) = q (g • y) := ⟨fun h z => q (surjInv s' h • surjInv k.1 z), fun g y => ((e ..).1 (surjInv_eq k.1 (q y))).elim fun n u =>
    (e ..).2 ⟨g * n * (surjInv s' (ρ g))⁻¹, by simp [surjInv_eq, show ρ n = 1 from u.1], by simp [mul_smul, u.2]⟩⟩
  let : MulAction H Z := { smul := m, one_smul := k.1.forall.2 fun y => show m _ _ = _ by rw [← ρ.map_one, hm, one_smul]
                           mul_smul := s'.forall₂.2 fun a b => k.1.forall.2 fun y => show m _ _ = m _ (m _ _) by rw [← ρ.map_mul, hm, hm, hm, mul_smul] }
  have : ContinuousSMul H Z := ⟨((c'.prodMap k.2).isClosedMap.isQuotientMap (c'.prodMap k.2) (s'.prodMap k.1)).continuous_iff.2 ((k.2.comp continuous_smul).congr fun z => (hm ..).symm)⟩
  have p y : π (surjInv k.1 (q y)) = π y := (o ..).2 (((e ..).1 (surjInv_eq k.1 (q y))).imp fun _ => And.right)
  refine ⟨Z, _, inferInstance, inferInstance, _, inferInstance, q, π ∘ surjInv k.1, k.isQuotientMap, fun y => ⟨p y, fun g => (hm ..).symm, e y⟩, fun R r => r H Z B _ U (k.isQuotientMap.continuous_iff.2 (c.congr fun y => (p y).symm)) (fun b => (s b).elim fun y u => ⟨q y, (p y).trans u⟩)
    (k.1.forall₂.2 fun y y' => (iff_of_eq (congrArg₂ _ (p y) (p y'))).trans ((o ..).trans (.trans ⟨.imp fun g u => (hm ..).trans (congrArg q u), fun ⟨g, u⟩ => ((e ..).1 ((hm ..).symm.trans u)).elim fun n v => ⟨_, (mul_smul ..).trans v.2⟩⟩ s'.exists.symm)))
    (s'.forall.2 fun g => k.1.forall.2 fun y u v => ((e ..).1 ((hm ..).symm.trans v)).elim fun n w => ?_)⟩
  simpa [show ρ n = 1 from w.1] using f (n * g) y (p y ▸ u) ((mul_smul ..).trans w.2)
end
theorem quotientByKernel_holds : QuotientByKernel := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c s o _ _ _ _ _ _ c' s' => let ⟨Z, a, b, d, e, f, q, _, k, h, _⟩ := exists_quotient_forallOrbitFibration (U := ∅) c s o c' s' fun _ _ => False.elim; ⟨Z, a, b, d, e, f, q, k.continuous, k.surjective, fun y => (h y).2⟩
theorem exists_smul_eq_of_continuous_lifts : ForallOrbitFibration fun G Y _ _ _ _ _ _ π U => ∀ (A : Type) [TopologicalSpace A] [PreconnectedSpace A] (s s' : A → Y), Continuous s → Continuous s' → π ∘ s = π ∘ s' → (∀ a, π (s a) ∈ U) → ∃ g : G, (∀ a, g • s a = s' a) ∧ ∀ a, s a = s' a → s = s' := by
  intro G Y B _ _ _ _ _ _ _ _ _ _ π U _ _ o f A _ _ s s' c c' e u
  choose h hh using fun a => (o ..).1 (congrFun e a)
  have k : Continuous h := continuous_iff_isClosed.2 fun C m => by
    convert (isClosed_orbit_relation_of_isClosed m).preimage (c.prodMk c')
    exact Set.ext fun a => ⟨fun m => ⟨_, m, hh a⟩, fun ⟨g, m, v⟩ => show h a ∈ C from inv_mul_eq_one.1 (f _ _ (u a) (by rw [mul_smul, hh, inv_smul_eq_iff]; exact v.symm)) ▸ m⟩
  obtain ⟨g, v⟩ : ∃ g : G, ∀ a, g • s a = s' a := (isEmpty_or_nonempty A).elim (fun _ => ⟨1, isEmptyElim⟩) fun ⟨b⟩ => ⟨h b, fun a => TotallyDisconnectedSpace.eq_of_continuous h k a b ▸ hh a⟩
  exact ⟨g, v, fun a w => funext fun b => by rw [← v, f g _ (u a) ((v a).trans w.symm), one_smul]⟩
theorem exists_continuous_lift_through_orbit_fibration : ForallOrbitFibration fun G Y B _ _ _ _ _ π U => Finite G → ∀ (A : Type) [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (f : A → B), Continuous f → (∀ a, f a ∈ U) → ∀ a y, π y = f a → ∃ s, Continuous s ∧ π ∘ s = f ∧ s a = y := by
  intro G Y B _ _ _ _ _ _ _ _ _ _ π U c s o f _ A _ _ _ φ k u a y e
  let W : SubMulAction G Y := ⟨π ⁻¹' U, fun g z m => show _ ∈ U from (o ..).2 ⟨g, rfl⟩ ▸ m⟩
  have v : IsQuotientCoveringMap (E := W) (U.restrictPreimage π) G := ⟨(c.isClosedMap.restrictPreimage U).isQuotientMap (c.restrictPreimage) (s.restrictPreimage U), ⟨fun g => (continuous_subtype_val.const_smul g).subtype_mk _⟩,
    Subtype.ext_iff.trans (eq_comm.trans ((o ..).trans (exists_congr fun g => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩))), fun z => by
      obtain ⟨S, p, T, p', l⟩ := mem_nhds_prod_iff.1 ((isClosed_orbit_relation_of_isClosed (Y := Y) (Set.toFinite ({1}ᶜ : Set G)).isClosed).isOpen_compl.mem_nhds (x := (z.1, z.1)) fun ⟨g, m, w⟩ => m (f g _ z.2 w))
      exact ⟨_, continuous_subtype_val.continuousAt (Filter.inter_mem p p'), fun g ⟨_, ⟨x, m, rfl⟩, n⟩ => by_contra fun w => l (Set.mk_mem_prod m.1 n.2) ⟨g, w, rfl⟩⟩⟩
  obtain ⟨t, ⟨p, q⟩, -⟩ := v.isCoveringMap.existsUnique_continuousMap_lifts ⟨fun a => ⟨φ a, u a⟩, k.subtype_mk _⟩ a ⟨y, show _ ∈ U from e ▸ u a⟩ (Subtype.ext e)
  exact ⟨(t ·), continuous_subtype_val.comp t.2, funext fun a => congrArg Subtype.val (congrFun q a), congrArg Subtype.val p⟩
theorem finite_and_profinite_quotient_openNormal {G : Type} [Group G] [TopologicalSpace G] [Pf G] (N : OpenNormalSubgroup G) : Finite (G ⧸ N.toSubgroup) ∧ Pf (G ⧸ N.toSubgroup) :=
  have := QuotientGroup.discreteTopology N.isOpen
  ⟨N.toSubgroup.quotient_finite_of_isOpen N.isOpen, {}⟩
theorem liftsExist_holds : LiftsExist₂ := by
  intro G Y B _ _ _ _ _ _ _ _ _ _ π U c s o f A _
  refine ⟨fun t t' a b d e => (exists_smul_eq_of_continuous_lifts G Y B π U c s o f A t t' a b d e).imp fun _ => And.left, fun φ k u => ?_⟩
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨y₀, e⟩ := s (φ a₀)
  have := fun N : OpenNormalSubgroup G => (finite_and_profinite_quotient_openNormal N).2
  choose Z _ _ _ _ _ q ϖ q1 q2 q3 using fun N : OpenNormalSubgroup G => exists_quotient_forallOrbitFibration c s o (ρ := QuotientGroup.mk' N.toSubgroup) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective _) fun g y a b => by rw [f g y a b, map_one]
  simp only [QuotientGroup.ker_mk'] at q2
  choose t t1 t2 t3 using fun N => q3 N _ exists_continuous_lift_through_orbit_fibration (finite_and_profinite_quotient_openNormal N).1 A φ k u a₀ _ ((q2 N y₀).1.trans e)
  have l N N' (m : N ≤ N') a y (w : q N y = t N a) : q N' y = t N' a := by
    have r y : q N' (surjInv (q1 N).surjective (q N y)) = q N' y := ((q2 ..).2.2 _).2 ((((q2 ..).2.2 _).1 (surjInv_eq _ _)).imp fun _ => .imp_left (m ·))
    have z a : ϖ N' (q N' (surjInv (q1 N).surjective (t N a))) = φ a := by rw [(q2 ..).1, ← (q2 N _).1, surjInv_eq (q1 N).surjective]; exact congrFun (t2 N) a
    rw [← r, w]
    exact congrFun ((q3 N' _ exists_smul_eq_of_continuous_lifts A _ _ ((((q1 N).continuous_iff (g := fun z => q N' (surjInv (q1 N).surjective z))).2 ((q1 N').continuous.congr fun y => (r y).symm)).comp (t1 N)) (t1 N') ((funext z).trans (t2 N').symm) fun a => (z a).symm ▸ u a).choose_spec.2 a₀ (by simp [t3, r])) a
  have : Nonempty (OpenNormalSubgroup G) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  choose σ hσ using fun a => IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun N => q N ⁻¹' {t N a}) (fun N N' => ⟨N ⊓ N', l _ _ inf_le_left a, l _ _ inf_le_right a⟩) (fun N => (q1 N).surjective _)
    (fun N => (isClosed_singleton.preimage (q1 N).continuous).isCompact) fun N => isClosed_singleton.preimage (q1 N).continuous
  replace hσ a N : q N (σ a) = t N a := Set.mem_iInter.1 (hσ a) N
  refine ⟨σ, ((continuous_pi fun N => (q1 N).continuous).isClosedEmbedding fun y y' w => by_contra fun n => ?_).isInducing.continuous_iff.2 (continuous_pi fun N => (t1 N).congr fun a => (hσ a N).symm),
    funext fun a => this.elim fun N => (q2 N _).1.symm.trans ((congrArg _ (hσ a N)).trans (congrFun (t2 N) a))⟩
  obtain ⟨N, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne_fun (f := fun g : G => g • y) (g := fun _ => y') (by fun_prop) continuous_const) (by simpa)
  exact (((q2 N y).2.2 y').1 (congrFun w N)).elim fun g x => v x.1 x.2
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
