import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.FixedField.Part02

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix IntermediateField ProPGrothendieck.FinitelyGeneratedFields ProPGrothendieck.SO.S
theorem exists_continuousOn_image_factor {X Y T : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [Nonempty T] {S : Set X} (s : IsClosed S) {u : X → Y} (c : Continuous u) {f : X → T} (d : ContinuousOn f S)
    (h : ∀ a ∈ S, ∀ b ∈ S, u a = u b → f a = f b) : ∃ g : Y → T, ContinuousOn g (u '' S) ∧ ∀ a ∈ S, g (u a) = f a :=
  have e := fun a m => (show Function.FactorsThrough (S.domRestrict f) (S.domRestrict u) from fun a b => h a a.2 b b.2).extend_apply (fun _ => Classical.arbitrary T) ⟨a, m⟩
  ⟨_, continuousOn_iff_isClosed.2 fun C k => ⟨_, ((d.preimage_isClosed_of_isClosed s k).isCompact.image c).isClosed, Set.ext fun _ => and_congr_left (by
    rintro ⟨a, m, rfl⟩; exact ⟨fun o => ⟨a, ⟨m, Set.mem_preimage.2 (Set.mem_of_eq_of_mem (e a m).symm o)⟩, rfl⟩, fun ⟨b, o, q⟩ => q ▸ Set.mem_preimage.2 (Set.mem_of_eq_of_mem (e b o.1) o.2)⟩)⟩, e⟩
variable {p : ℕ} [Fact p.Prime] {E B : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] [MeasureValuedCocycles.Pf (B × B)] (u : E →ₜ* B) {D : Subgroup E}
theorem eigenform_weight_ge_one (nD : D.Normal) (cD : IsClosed (D : Set E)) {Γ : Subgroup (B × B)} {e : E} (h : IR.SingleIrreducibleLayer.IsWeightedBase p Γ (u e, u e)) (g1 : ∀ x ∈ Γ, x.2 = 1 ∧ ∃ d ∈ D, u d = x.1) (g2 : ∀ d ∈ D, ∃ N ≠ 0, (u (d ^ (N : ℕ)), 1) ∈ Γ) {C} (hC : C = (Subgroup.zpowers e).topologicalClosure) :
    ∃ (s : C) (ι : PadicAlgCl p →+* ℂ) (Q : ℝ), 1 < Q ∧ ∀ (P : OpenNormalSubgroup E) (L : E → PadicAlgCl p) (α : C →* PadicAlgCl p), Continuous α → ContinuousOn L ↑(D ⊓ P.toSubgroup) →
      (∀ d ∈ D ⊓ P.toSubgroup, (∀ d' ∈ D ⊓ P.toSubgroup, L (d * d') = L d + L d') ∧ (∀ g : C, L (g * d * g.1⁻¹) = α g * L d) ∧ (u d = 1 → L d = 0)) → ∀ d ∈ D ⊓ P.toSubgroup, L d ≠ 0 → Q ≤ ‖ι (α s)‖ ^ 2 := by
  obtain ⟨B', _, _, _, W, t, ⟨-, -, -, -, -, -, -, ⟨⟨x, Q⟩, xq⟩, a1, a2⟩, z, rfl, le⟩ := h
  have cC : IsClosed (C : Set E) := hC ▸ isClosed_closure
  have : CompactSpace C := isCompact_iff_compactSpace.1 cC.isCompact
  let M := fun (G : Subgroup E) [n : G.Normal] => (⟨⟨⟨{y | ∃ d ∈ G, ∃ g : C, y = (u (d * g), u g)}, by
    rintro _ _ ⟨d, m, g, rfl⟩ ⟨d', m', g', rfl⟩; exact ⟨_, mul_mem m (n.1 d' m' g), g * g', by simp [mul_assoc]⟩⟩, 1, one_mem _, 1, by simp [Prod.ext_iff]⟩, by
    rintro _ ⟨d, m, g, rfl⟩; exact ⟨_, n.1 _ (inv_mem m) g.1⁻¹, g⁻¹, by simp [mul_assoc]⟩⟩ : Subgroup (B × B))
  replace le : ∀ y, t y ∈ M D := fun y => Subgroup.topologicalClosure_minimal _ (sup_le (fun x o => (g1 x o).2.imp fun d m => ⟨m.1, 1, Prod.ext (by simp [m.2]) (by simp [g1 x o])⟩)
    ((Subgroup.zpowers_le (H := M D)).2 ⟨1, one_mem _, ⟨e, hC.ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers e))⟩, by simp⟩)) (by
      convert ((cD.isCompact.prod (isCompact_univ (X := C))).image (f := fun z => (u (z.1 * z.2), u z.2)) (by fun_prop)).isClosed using 1
      exact Set.ext fun _ => ⟨fun ⟨d, m, g, o⟩ => ⟨(d, g), ⟨m, trivial⟩, o.symm⟩, fun ⟨z, m, o⟩ => ⟨_, m.1, _, o.symm⟩⟩) (le ⟨y, rfl⟩)
  obtain ⟨d₀, -, s, es⟩ := le x
  refine ⟨s, W.ι, Q, (a1 x Q xq).1, fun P L α cα cL h d₁ m₁ n => ?_⟩
  have := P.isNormal'
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  have : P.toSubgroup.FiniteIndex := ⟨P.toSubgroup.index_ne_zero_of_finite⟩
  have cG : IsClosed (↑(D ⊓ P.toSubgroup) : Set E) := cD.inter P.isClosed
  obtain ⟨O, o1, o2⟩ := exists_nhds_one_subset_map_of_relIndex u.toMonoidHom u.continuous _ cG (Y := D) (by rw [Subgroup.inf_relIndex_left]; exact (P.toSubgroup.subgroupOf D).index_ne_zero_of_finite) (by rw [Subgroup.relIndex_self]; exact one_ne_zero)
  have le' : D ⊓ P.toSubgroup ≤ D := inf_le_left
  have nG : (D ⊓ P.toSubgroup).Normal := inferInstance
  generalize D ⊓ P.toSubgroup = G at *
  obtain ⟨l, cl, el⟩ := exists_continuousOn_image_factor cG u.continuous cL fun a m b o q => by rw [← mul_inv_cancel_left a b, (h a m).1 _ (mul_mem (inv_mem m) o), (h _ (mul_mem (inv_mem m) o)).2.2 (by simp [show u a = u b from q]), add_zero]
  replace el : ∀ a ∈ G, l (u a) = L a := el
  obtain ⟨β, cβ, eβ⟩ := exists_continuousOn_image_factor isClosed_univ (u := fun g : C => u g) (by fun_prop) cα.continuousOn fun a _ b _ q => mul_right_cancel₀ n (by
    rw [← (h _ m₁).2.1, ← (h _ m₁).2.1, ← el _ (nG.1 _ m₁ _), ← el _ (nG.1 _ m₁ _)]; simp [q])
  replace eβ : ∀ g : C, β (u g) = α g := fun g => eβ g trivial
  let U := (M G).comap t.toMonoidHom
  have oU : IsOpen (U : Set B') := U.isOpen_of_mem_nhds (g := 1) (mem_of_superset ((show Continuous fun y => (t y).1 * (t y).2⁻¹ by fun_prop).tendsto' 1 1 (by simp) o1) fun y o => (le y).elim fun d ⟨m, g, q⟩ =>
    (o2 _ o ⟨d, m, by simp [q]⟩).imp fun d' v => ⟨v.1, g, q.trans (by simpa [q] using v.2.symm)⟩)
  let b : B' →* PadicAlgCl p := ⟨⟨fun y => β (t y).2, by simpa using eβ 1⟩, fun y y' => (le y).elim fun _ ⟨_, g, q⟩ => (le y').elim fun _ ⟨_, g', q'⟩ => show β _ = β _ * β _ by
    rw [map_mul, q, q', eβ, eβ, ← map_mul, ← eβ]; simp⟩
  have cd : ∀ (l : Module.Dual (PadicAlgCl p) (PadicAlgCl p)), Continuous l := fun l => (continuous_mul_const (l 1)).congr fun y => by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have l0 : L 1 = 0 := (h 1 (one_mem _)).2.2 (map_one u)
  obtain ⟨-, a2, a3⟩ := a2 U (PadicAlgCl p) ((algebraMap _ _).toMonoidHom.comp (b.comp U.subtype)) ⟨oU, inferInstance, fun v => ⟨fun l => (cd l).comp (((cβ.comp_continuous (f := fun y : U => (t y).2) (by fun_prop)
    fun y => (le y).elim fun _ ⟨_, g, q⟩ => ⟨g, trivial, by rw [q]⟩).mul continuous_const).sub continuous_const), .of_forall fun y o => show b y.1 * v - v = 0 by rw [show y.1 = 1 from z.le o, map_one, one_mul, sub_self]⟩⟩
  obtain ⟨w, hw⟩ := a2 fun A _ => Ideal.eq_bot_or_top A
  have w1 : w ≤ -1 := not_lt.1 fun o => (a3 w o hw (fun y => l ((t y).1 * (t y).2⁻¹)) ⟨fun k => (cd k).comp (cl.comp_continuous (by fun_prop) fun ⟨y, d, m, g, (q : t y = _)⟩ => ⟨d, m, by simp [q]⟩),
    .of_forall fun y o => by simpa [show y.1 = 1 from z.le o, l0] using el 1 (one_mem _)⟩ fun ⟨y, d, m, g, (q : t y = _)⟩ ⟨y', d', m', g', (q' : t y' = _)⟩ => by
      simpa [b, q, q', el d m, el d' m', eβ, (h d' m').2.1, mul_assoc] using (el _ (mul_mem m (nG.1 d' m' g))).trans (((h d m).1 _ (nG.1 d' m' g)).trans (by rw [(h d' m').2.1]))).elim fun v o => by
    obtain ⟨N, N0, y, m, (q : t y = _)⟩ := g2 d₁ (le' m₁)
    have : L (d₁ ^ N) = N • L d₁ := congrArg Multiplicative.toAdd (map_pow (MonoidHom.mk' (fun d : G => Multiplicative.ofAdd (L d)) fun a c => (h a a.2).1 c c.2) ⟨_, m₁⟩ N)
    simpa [b, q, ← map_pow, el _ (pow_mem m₁ N), this, N0, n, show β 1 = 1 by simpa using eβ 1] using o ⟨y, _, pow_mem m₁ N, 1, by simpa using q⟩ m
  have := U.quotient_finite_of_isOpen oU
  obtain ⟨k, k0, -, m⟩ := U.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite x
  obtain ⟨_, rfl, f⟩ := hw ⟨_, m⟩ _ (b (x ^ k)⁻¹) ((a1 x Q xq).2.2.2 k k0) (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 rfl, one_ne_zero⟩)
  have q1 := one_le_pow₀ (n := k) (a1 x Q xq).1.le
  rw [map_inv, map_pow, show b x = α s from (congrArg (β ·.2) es).trans (eβ s), map_inv₀, norm_inv, inv_pow, map_pow, norm_pow, pow_right_comm, inv_eq_iff_eq_inv, ← Real.rpow_neg (by positivity)] at f
  exact le_of_pow_le_pow_left₀ k0.ne' (by positivity) (f ▸ Real.self_le_rpow_of_one_le q1 (by linarith))
theorem exists_subgroup_powersBoundedDegree (rc : IR.SingleIrreducibleLayer.WeightedBaseCurveCase) {K k Ω : Type} [Field K] [CharZero K] [Field k] [CharZero k] [Field Ω] [Algebra K Ω] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic K k]
    (hk : ∀ x : Ω, IsAlgebraic K x → ∃ c, algebraMap k Ω c = x) (pt : IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) (td : Algebra.trdeg K Ω = 1) {A : Finset Ω} [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] {ϖ : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} (ov : HasOpenGeometricImage A ϖ D)
    (h' : ∀ d ∈ D, (IsInertiaAtClosedPoint A (ϖ d) → u d = 1) ∧ Tendsto (fun n : ℕ => u d ^ p ^ n) atTop (𝓝 1)) : ∃ (Γ : Subgroup (B × B)) (e : E), IR.SingleIrreducibleLayer.IsWeightedBase p Γ (u e, u e) ∧ (∀ x ∈ Γ, x.2 = 1 ∧ ∃ d ∈ D, u d = x.1) ∧ ∀ d ∈ D, ∃ N ≠ 0, (u (d ^ (N : ℕ)), 1) ∈ Γ := by
  classical
  obtain ⟨c, op, cD, nD, ge, ix⟩ := ov
  obtain ⟨O, o1, o2⟩ := exists_nhds_one_subset_map_of_relIndex ϖ c (Ge _) cD (Y := D) (by simp) ix
  obtain ⟨S₀, h0⟩ := hs_fin o1
  replace h0 := fun s a b => o2 s (h0 s b) a
  obtain ⟨S₁, h1⟩ := hs_fin (op.mem_nhds (one_mem _))
  obtain ⟨A', l0, l1⟩ : ∃ A' : Finset Ω, A ⊆ A' ∧ S₀ ⊆ A' := ⟨A ∪ S₀, Finset.subset_union_left, Finset.subset_union_right⟩
  let F := adjoin k (A' : Set Ω)
  have le : adjoin K (A : Set Ω) ≤ F.restrictScalars K := adjoin_le_iff.2 fun x o => subset_adjoin k _ (l0 o)
  have : Algebra.IsAlgebraic F Ω := isAlgebraic_of_algebraMap_comp_eq (E := adjoin K (A : Set Ω)) _ ((algebraMap _ Ω).codRestrict _ fun y => le y.2) fun _ => rfl
  have := hs_gal F
  obtain ⟨r, cr, er⟩ : ∃ r : (Ω ≃ₐ[F] Ω) →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω), Continuous r ∧ ∀ x z, r x z = x z :=
    ⟨galoisHomOfBaseChange fun a => ⟨⟨a.1, le a.2⟩, rfl⟩, continuous_monoidHom_galois_of_eventually_fixes _ fun x => eventually_nhds_one_algEquiv_apply_eq x, fun _ _ => rfl⟩
  have hr : ∀ x, r x ∈ D.map ϖ := fun x => h0 _ ((hs_mem _).2 fun z o => by
    obtain ⟨a, rfl⟩ := hk z o
    exact (er _ _).trans (x.commutes (algebraMap k F a))) fun z o => (er _ _).trans (x.commutes ⟨z, subset_adjoin k _ (l1 o)⟩)
  obtain ⟨v, cv, ev⟩ := exists_continuousOn_image_factor cD c u.continuous.continuousOn fun a m b o q => inv_mul_eq_one.1 (by simpa using (h' _ (mul_mem (inv_mem m) o)).1 (by rw [map_mul, map_inv, q, inv_mul_cancel]; exact isInertiaAtClosedPoint_one A))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : _ →ₜ* B × B, ∀ x, ∀ d ∈ D, ϖ d = r x → ρ x = (u d, 1) := ⟨⟨.mk' (fun x => (v (r x), 1)) fun x y => (hr x).elim fun a m => (hr y).elim fun b o => by
    rw [map_mul, ← m.2, ← o.2, ← map_mul, ev _ (mul_mem m.1 o.1), ev _ m.1, ev _ o.1]; simp, (cv.comp_continuous cr hr).prodMk continuous_const⟩, fun x d m q => congrArg (·, 1) (q ▸ ev d m)⟩
  have : CompactSpace ρ.toMonoidHom.range := isCompact_iff_compactSpace.1 (isCompact_range ρ.continuous)
  obtain ⟨U, B', w, fx⟩ := exists_finite_fixing_set_fixes_base k Ω pt
  have d1 : Algebra.trdeg k Ω = 1 := by rw [← td, ← trdeg_add_eq K k (A := Ω), trdeg_eq_zero (R := K), zero_add]
  obtain ⟨s, s1, s2, s3⟩ := rc k Ω _ F A' ρ ((Algebra.IsAlgebraic.cardinalMk_le_max K k).trans (max_le pt.1 Cardinal.aleph0_le_continuum)) rfl (fun m hm s h => by
    obtain ⟨d, o, e⟩ := hr s
    rw [hρ s d o e, (h' d o).1 (isInertiaAtClosedPoint_of_sub_mem l0 m hm _ fun y z a => h y z (by rw [a, e, er]))]; rfl) p U (A ∪ (S₁ ∪ B')) ((hs_tr F).trans d1) w (IR.SingleIrreducibleLayer.index_eq_pow_of_tendsto_pow_one fun ⟨_, x, rfl⟩ => (hr x).elim fun d o =>
      tendsto_subtype_rng.2 (((h' d o.1).2.prodMk_nhds tendsto_const_nhds).congr fun n => by simp [hρ x d o.1 o.2]; exact Prod.ext rfl (one_pow _).symm))
  obtain ⟨t, ht⟩ := IR.SingleIrreducibleLayer.exists_algEquiv_adjoin_of_fixes (K := K) A s (fx s s2 fun x o => s1 x (by simp [o])) fun x o => s1 x (Finset.mem_union_left _ o)
  obtain ⟨e, rfl⟩ := h1 t fun x o => (ht x).symm.trans (s1 x (by simp [o]))
  refine ⟨_, e, s3 _ fun g g' a => ?_, by rintro _ ⟨x, rfl⟩; exact (hr x).elim fun d o => ⟨congrArg Prod.snd (hρ x d o.1 o.2), d, o.1, (congrArg Prod.fst (hρ x d o.1 o.2)).symm⟩, fun d o => ?_⟩
  · obtain ⟨d, o, b⟩ := hr g
    rw [hρ g d o b, hρ g' _ (nD.1 d o e) (by
      rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, b]
      exact AlgEquiv.ext fun x => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, er, er, ← ht, ← ht, a])]
    simp
  let V : Subgroup E := (fixingSubgroup _ (A' : Set Ω)).comap ϖ
  have mv : ∀ e, e ∈ V ↔ ∀ x ∈ A', ϖ e x = x := fun e => mem_fixingSubgroup_iff _
  have := V.quotient_finite_of_isOpen (by convert (isOpen_fixing_finset A').preimage c using 1; exact Set.ext mv)
  obtain ⟨n, n0, -, hn⟩ := V.exists_pow_mem_of_index_ne_zero V.index_ne_zero_of_finite d
  obtain ⟨x, hx⟩ := IR.SingleIrreducibleLayer.exists_algEquiv_adjoin_of_fixes (K := k) A' (ϖ (d ^ n)).toRingEquiv (fun a => (hs_mem _).1 (ge ⟨_, D.pow_mem o n, rfl⟩) _ (Algebra.IsAlgebraic.isAlgebraic (R := K) a).algebraMap) ((mv _).1 hn)
  exact ⟨n, n0.ne', x, hρ x _ (D.pow_mem o n) (AlgEquiv.ext fun y => (hx y).trans (er x y).symm)⟩
end ProPGrothendieck.SO.A.U
