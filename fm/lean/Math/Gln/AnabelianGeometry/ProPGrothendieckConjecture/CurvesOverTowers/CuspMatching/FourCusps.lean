import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p}
theorem exists_subgroup_ramified_at_one_place (eu : EulerRankExistsUnique) (p2 : p ≠ 2) (q : ℕ) [Fact q.Prime] (A : CurveWithCusps X) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (n : A.C.Nonempty) (o : V ∉ A.C) : ∃ N ≤ A.J, AutomorphismCondition X (· ∈ N) ∧
    (∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → W ∉ A.C → (∀ u ∈ A.J, u • V ≠ W) → ∀ s ∈ A.J, s • W = W → s ∈ N) ∧ (∀ s ∈ A.J, s ^ q ∈ N) ∧ ∃ s ∈ A.J, s • V = V ∧ s ∉ N := by
  obtain ⟨l, ⟨l1, -, l2⟩, s, a, b, c⟩ := ((eu p X p2 A n).2 ⟨A.J, {W | W ∈ A.C ∨ ∃ s ∈ A.J, s • V = W}, A.lv, by
    rintro _ (w | ⟨u, m, rfl⟩)
    exacts [⟨(A.st _ w).1, fun s m => .inl ((A.st _ w).2 s m)⟩, ⟨Pl_smul_valuationSubring v u, fun s m' => .inr ⟨_, mul_mem m' m, mul_smul _ _ _⟩⟩], A.fin.elim fun T h => ⟨insert V T, h.1.insert V, by
    rintro _ (w | ⟨u, m, rfl⟩)
    exacts [(h.2 _ w).imp fun _ a => ⟨a.1, .inr a.2⟩, ⟨_, inv_mem m, .inl (inv_smul_smul _ _)⟩]⟩⟩ V rfl o fun _ => .rfl).2 q
  let f : A.J →* Multiplicative ℤ_[q] := .mk' (fun s => .ofAdd (l s)) fun s t => l1 _ s.2 _ t.2
  let N := ((IsLocalRing.maximalIdeal ℤ_[q]).toAddSubgroup.toSubgroup.comap f).map A.J.subtype
  have k : ∀ s ∈ A.J, s ∈ N ↔ ‖l s‖ < 1 := fun s m => (Subgroup.mem_map_iff_mem (x := ⟨s, m⟩) A.J.subtype_injective).trans PadicInt.mem_nonunits
  obtain ⟨H, h, e⟩ := l2 {x | ‖x‖ < 1} ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simp))
  have le : H ≤ N := fun s m => (k s (h.1 m)).2 (e s m)
  refine ⟨N, Subgroup.map_subtype_le _, h.2.1.imp fun S i => ⟨i.1, fun s m => le (i.2 s m)⟩, fun W w i j s m r => le (h.2.2 W w (fun z => z.elim i fun ⟨u, y, z⟩ => j u y z) s m r), fun s m => (k _ (pow_mem m q)).2 ?_,
    s, a, b, fun m => by simpa [c] using (k s a).1 m⟩
  rw [show l (s ^ q) = q • l s from map_pow f ⟨s, m⟩ q, nsmul_eq_mul]
  exact (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_mul_right _ _)
theorem exists_normal_core_relIndex_eq_pow {G : Type} [Group G] (q : ℕ) [Fact q.Prime] {J N : Subgroup G} (f : N.relIndex J ≠ 0) (w : ∀ s ∈ J, s ^ q ^ 2 ∈ N) : ∃ (H : Subgroup G) (T : Set G), T.Finite ∧ T ⊆ J ∧ H ≤ N ∧
    (∀ s ∈ J, (∀ o ∈ T, o⁻¹ * s * o ∈ N) → s ∈ H) ∧ (H.subgroupOf J).Normal ∧ ∃ e, H.relIndex J = q ^ e := by
  have : (N.subgroupOf J).FiniteIndex := ⟨f⟩
  have e : ((N.subgroupOf J).normalCore.map J.subtype).subgroupOf J = _ := Subgroup.comap_map_eq_self_of_injective J.subtype_injective _
  refine ⟨(N.subgroupOf J).normalCore.map J.subtype, Set.range fun x : J ⧸ N.subgroupOf J => x.out.1, Set.finite_range _, by rintro _ ⟨x, rfl⟩; exact x.out.2,
    by rintro _ ⟨s, m, rfl⟩; exact (N.subgroupOf J).normalCore_le m, fun s m h => ⟨⟨s, m⟩, fun g => ?_, rfl⟩, by rw [e]; infer_instance, ?_⟩
  · obtain ⟨o, c, d⟩ : ∃ o : G, o⁻¹ * g.1⁻¹ ∈ N ∧ o⁻¹ * s * o ∈ N := ⟨((g⁻¹ : J) : J ⧸ N.subgroupOf J).out.1, (QuotientGroup.eq (s := N.subgroupOf J)).1 (QuotientGroup.out_eq' ((g⁻¹ : J) : J ⧸ N.subgroupOf J)), h _ ⟨_, rfl⟩⟩
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using mul_mem (mul_mem (inv_mem c) d) c
  · rw [Subgroup.relIndex, e]
    refine IsPGroup.exists_card_eq (G := J ⧸ _) (QuotientGroup.mk_surjective.forall.2 fun s => ⟨2, (QuotientGroup.mk_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 fun g => ?_)⟩)
    rw [← conj_pow]
    exact w _ (g * s * g⁻¹).2
theorem exists_open_normal_le_relIndex_eq_pow (lv : LevelsRanksParameters) (p2 : p ≠ 2) (q : ℕ) [Fact q.Prime] (A : CurveWithCusps X) {N : Subgroup X.Au} (h : A.IsCoveringGroup N) (w : ∀ s ∈ A.J, s ^ q ^ 2 ∈ N) :
    ∃ H ≤ N, A.IsCoveringGroup H ∧ (H.subgroupOf A.J).Normal ∧ ∃ e, H.relIndex A.J = q ^ e := by
  obtain ⟨A₁, a, rfl⟩ := (lv p X p2 A).1 N h
  obtain ⟨H, T, t1, t2, le, k, e⟩ := exists_normal_core_relIndex_eq_pow q ((lv p X p2 A).2.1 _ a).2.2.2.1 w
  obtain ⟨S, f, hS⟩ := h.2.1
  refine ⟨H, le, ⟨le.trans h.1, ⟨S ∪ ⋃ o ∈ T, o '' S, f.union (t1.biUnion fun x _ => f.image _), fun s m => k s (h.1 (hS s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m))) fun o c => hS _ (mem_Fx_iff_forall_apply_eq.2 fun x a => ?_)⟩,
    fun W a b s m r => k s m fun o c => h.2.2 (o⁻¹ • W) (Pl_smul_valuationSubring a _) (fun d => b (by simpa using (A.st _ d).2 _ (t2 c))) _ (mul_mem (mul_mem (inv_mem (t2 c)) m) (t2 c)) (by simp [mul_smul, r])⟩, e⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 m (o x) (a.imp (fun a => .inr (Set.mem_biUnion c ⟨x, a, rfl⟩)) fun a => by rwa [mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 (t2 c)) x a]), ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
theorem cusps_nonempty_fill_three_of_four_cusps {D : CurveWithCusps X} (h : D.C4) (V R P : X.ValuationRings) : (chF (chF (chF D V) R) P).C.Nonempty := by
  obtain ⟨U, h⟩ := h
  by_contra o
  choose f s a b using show ∀ i, ∃ k, ∃ s ∈ D.J, s • ![V, R, P] k = U i from fun i => by_contra fun z =>
    o ⟨U i, ⟨⟨(h i).1, fun s a b => z ⟨0, s, a, b⟩⟩, fun s a b => z ⟨1, s, a, b⟩⟩, fun s a b => z ⟨2, s, a, b⟩⟩
  obtain ⟨i, j, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact n ((h i).2 j _ (mul_mem (a j) (inv_mem (a i))) (by rw [mul_smul, ← b, inv_smul_smul, e, b]))
omit hp in
theorem fillingOneCusp_of_levelsRanksParameters (h : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetWeierstrassFactorization ∧ L1 ∧ L2) : FillingOneCusp := by
  obtain ⟨lv, eu, -⟩ := h
  intro p _ X p2 D c V
  refine ⟨chF D V, rfl, fun q hq => ?_, fun _ => .rfl⟩
  have := Fact.mk hq
  obtain ⟨R, r, -⟩ := chF_chF_C_nonempty_of_C4 c V V
  obtain ⟨P, m⟩ := chF_chF_C_nonempty_of_C4 c R V
  have n := cusps_nonempty_fill_three_of_four_cusps c V R P
  generalize chF D V = E at *
  have z : ∀ (A : CurveWithCusps X) (W : X.ValuationRings), ∀ u ∈ A.J, u • W ∉ (chF A W).C := fun A W u a b => b.2 u a rfl
  have pr := (E.st R r).1
  obtain ⟨N, a1, a2, a3, a4, a, a5, -, a6⟩ := exists_subgroup_ramified_at_one_place eu p2 q _ (E.st P m.1).1 n (by simpa using z _ P 1 (one_mem _))
  have o : (chF E R).IsCoveringGroup N := ⟨a1, a2, fun W w i => a3 W w (fun j => i j.1) fun u k j => i (j ▸ ((chF E R).st P m).2 u k)⟩
  obtain ⟨A, ⟨-, e⟩, rfl⟩ := (lv p X p2 _).1 N o
  obtain ⟨M, b1, b2, b3, b4, s, b5, b6, b7⟩ := exists_subgroup_ramified_at_one_place eu p2 q A pr ⟨P, e.ge m⟩ (by simpa [e] using z _ R 1 (one_mem _))
  obtain ⟨H, le, d1, d2, d3⟩ := exists_open_normal_le_relIndex_eq_pow lv p2 q E (N := M) ⟨b1.trans a1, b2, fun W w i t k j => b3 W w (fun y => i (e.le y).1) (fun u y x => i (x ▸ (E.st R r).2 u (a1 y))) t (o.2.2 W w (fun y => i y.1) t k j) j⟩
    fun t k => by rw [pow_two, pow_mul]; exact b4 _ (a4 t k)
  have f : (a * s * a⁻¹) • a • R = a • R := by simp [mul_smul, b6]
  refine ⟨H, d1, d2, d3, a, a5, s, a1 b5, fun y => b7 (inv_mem_iff.1 ((M.mul_mem_cancel_left (b3 _ (Pl_smul_valuationSubring pr a) (e ▸ z E R a a5) (fun u k j => a6 ((A.J.mul_mem_cancel_left (inv_mem k)).1 ?_)) _
    (o.2.2 _ (Pl_smul_valuationSubring pr a) (z E R a a5) _ (mul_mem (mul_mem a5 (a1 b5)) (inv_mem a5)) f) f)).1 (le y)))⟩
  exact o.2.2 R pr (by simpa using z _ R 1 (one_mem _)) _ (mul_mem (inv_mem (a1 k)) a5) (by rw [mul_smul, ← j, inv_smul_smul])
end ProPGrothendieck.CurvesOverTowers
