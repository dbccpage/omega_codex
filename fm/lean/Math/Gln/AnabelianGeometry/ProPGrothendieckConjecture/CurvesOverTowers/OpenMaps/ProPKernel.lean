import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernelStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CompatiblePairs

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem exists_prime_relIndex_pow_mem {G : Type} [Group G] {J N : Subgroup G} (le : N ≤ J) [(N.subgroupOf J).Normal] (i : N.relIndex J ≠ 0) {y} (m : y ∈ J) (o : y ∉ N) : ∃ B ≤ J, N ≤ B ∧ (N.relIndex B).Prime ∧ N.relIndex B ∣ N.relIndex J ∧ ∃ k : ℕ, y ^ k ∈ B ∧ y ^ k ∉ N := by
  have : Finite (J ⧸ N.subgroupOf J) := Nat.finite_of_card_ne_zero i
  let φ := QuotientGroup.mk' (N.subgroupOf J)
  obtain ⟨l, a, b⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 (mt (QuotientGroup.eq_one_iff (N := N.subgroupOf J) ⟨y, m⟩).1 o))
  have c := orderOf_pow_orderOf_div (orderOf_pos _).ne' b
  generalize _ / l = k at c
  have n : N ≤ ((Subgroup.zpowers (φ ⟨y, m⟩ ^ k)).comap φ).map J.subtype := fun s u => ⟨⟨s, le u⟩, Subgroup.ker_le_comap _ _ ((QuotientGroup.eq_one_iff (N := N.subgroupOf J) ⟨s, le u⟩).2 u), rfl⟩
  have e : N.relIndex (((Subgroup.zpowers (φ ⟨y, m⟩ ^ k)).comap φ).map J.subtype) = l := by
    rw [← Subgroup.relIndex_comap, show N.comap J.subtype = φ.ker from (QuotientGroup.ker_mk' (N.subgroupOf J)).symm, Subgroup.relIndex_ker, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _), Nat.card_zpowers]; exact c
  refine ⟨_, Subgroup.map_subtype_le _, n, e ▸ a, e ▸ b.trans (orderOf_dvd_natCard _), k, ⟨⟨y, m⟩ ^ k, Subgroup.mem_comap.2 (Subgroup.mem_zpowers _), rfl⟩, fun u => a.ne_one (c.symm.trans (orderOf_eq_one_iff.2 ?_))⟩
  exact (QuotientGroup.eq_one_iff (N := N.subgroupOf J) (⟨y, m⟩ ^ k)).2 u
variable {p n : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {A A₁ A₂ D : CurveWithCusps X} {A' A₁' A₂' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {H G : Subgroup X.Au}
theorem k_ext (j : A.J = D.J) (c : A.C = D.C) : A = D := by cases A; cases D; cases j; cases c; rfl
theorem k_up (o : A.IsCoveringGroup H) (l : H ≤ G) (m : G ≤ A.J) : A.IsCoveringGroup G := ⟨m, o.2.1.imp fun _ a => ⟨a.1, fun s u => l (a.2 s u)⟩, fun V v c s u e => l (o.2.2 V v c s u e)⟩
theorem k_tr (a : A.IsCoveringWithSameCusps A₁) (b : A₁.IsCoveringWithSameCusps A₂) : A.IsCoveringWithSameCusps A₂ := ⟨((Op_iff_of_Le a _).1 b.1).1, b.2.trans a.2⟩
theorem k_le (a : A.IsCoveringWithSameCusps A₁) (b : A.IsCoveringWithSameCusps A₂) (l : A₂.J ≤ A₁.J) : A₁.IsCoveringWithSameCusps A₂ := ⟨(Op_iff_of_Le a _).2 ⟨b.1, l⟩, b.2.trans a.2.symm⟩
theorem normalizes_of_mem_geometric {s} (j : s ∈ A.J) : A.NormalisesGroupAndCusps s := ⟨fun _ => (mul_mem_cancel_right (inv_mem j)).trans (mul_mem_cancel_left j), fun V => ⟨fun c => by simpa using (A.st _ c).2 _ (inv_mem j), fun c => (A.st V c).2 s j⟩⟩
theorem k_no (h : ∀ s ∈ H, D.NormalisesGroupAndCusps s) : (D.J.subgroupOf H).Normal := ⟨fun s m g => ((h g g.2).1 s).2 m⟩
theorem normalizes_of_normal_subgroupOf (l : A.IsCoveringWithSameCusps A₁) (h : (A₁.J.subgroupOf A.J).Normal) : ∀ s ∈ A.J, A₁.NormalisesGroupAndCusps s := fun s m => ⟨fun u => ⟨fun o => by simpa [mul_assoc, Subgroup.mem_subgroupOf] using h.conj_mem' ⟨_, l.1.1 o⟩ o ⟨s, m⟩, fun o => h.conj_mem ⟨u, l.1.1 o⟩ o ⟨s, m⟩⟩, l.2 ▸ (normalizes_of_mem_geometric m).2⟩
theorem level_of_level_of_le (g : IsGraphOntoGeometricGroup A A' R) (a : IsPulledBackLevel A A' R A₁ A₁') (b : IsPulledBackLevel A A' R A₂ A₂') (l : A₂'.J ≤ A₁'.J) : IsPulledBackLevel A₁ A₁' R A₂ A₂' :=
  ⟨k_le a.1 b.1 fun s m => (g.2.2.1 s (b.1.1.1 m)).elim fun _ r => (a.2.2 _ r (b.1.1.1 m)).2 (l ((b.2.2 _ r (b.1.1.1 m)).1 m)), k_le a.2.1 b.2.1 l, fun u r m => b.2.2 u r (a.1.1.1 m)⟩
theorem isGraphOntoGeometricGroup_level (g : IsGraphOntoGeometricGroup A A' R) (a : IsPulledBackLevel A A' R A₁ A₁') : IsGraphOntoGeometricGroup A₁ A₁' R := ⟨Hy_of_Le a.2.1 g.1, fun u r m => (a.2.2 u r (a.1.1.1 m)).1 m, fun s m => g.2.2.1 s (a.1.1.1 m), fun s m => (g.2.2.2.1 s (a.2.1.1.1 m)).imp fun _ o => ⟨(a.2.2 _ o.2 o.1).2 m, o.2⟩,
  fun B l => (g.2.2.2.2 B (k_tr a.2.1 l)).imp fun _ b => level_of_level_of_le g a b l.1.1⟩
theorem isGraphOntoGeometricGroup_of_graph (sh : SHj) (p2 : p ≠ 2) (h : A.IsGraphWithCusps A' n R) : IsGraphOntoGeometricGroup A A' R := ⟨h.hy.2, fun g r m => ((h.nm g r).2.2.1 (res_eq_one_iff_fixes_Cs.2 (Fx_le_Fx_of_subset (Set.subset_insert ..) ((exists_transcendental_group_le_fixing_insert A).choose_spec.2 m)))).2, h.su.1, h.su.2,
  fun B l => ((sh p X p2 A X' A' n R h).2 B l).imp fun _ o => o.choose_spec.1⟩
theorem normalizes_level_of_target_normalizes (g : IsGraphOntoGeometricGroup A A' R) (a : IsPulledBackLevel A A' R A₁ A₁') (h : ∀ s ∈ A'.J, A₁'.NormalisesGroupAndCusps s) : ∀ s ∈ A.J, A₁.NormalisesGroupAndCusps s := normalizes_of_normal_subgroupOf a.1 ⟨fun u m s => by
  obtain ⟨⟨_, r⟩, _, t⟩ := And.intro (g.2.2.1 _ u.2) (g.2.2.1 _ s.2)
  exact (a.2.2 _ (mul_mem (mul_mem t r) (inv_mem t)) (s * u * s⁻¹).2).2 (((h _ (g.2.1 _ t s.2)).1 _).2 ((a.2.2 _ r u.2).1 m))⟩
theorem card_eq_prime_pow_rank_add {r c} (e : A.RankCuspCondition r c) : nH A = p ^ (r + c) := by simpa [nH] using e p Fact.out 1 A ⟨⟨le_rfl, A.lv.imp fun _ h => ⟨h.1, fun _ m => h.2.1.ge (Fx_le_Fx_of_subset le_rfl m)⟩, fun _ _ _ _ m _ => m⟩, rfl⟩
theorem relIndex_sup_right_of_normal {G : Type} [Group G] {A D : Subgroup G} [(D.subgroupOf (A ⊔ D)).Normal] : D.relIndex (A ⊔ D) = D.relIndex A := by
  rw [← Subgroup.relIndex_subgroupOf (le_sup_left (a := A) (b := D)), ← Subgroup.relIndex_sup_right (A.subgroupOf _), ← Subgroup.subgroupOf_sup le_sup_left le_sup_right, Subgroup.relIndex_subgroupOf le_rfl]
theorem relIndex_level_eq_of_isGraphOntoGeometricGroup (g : IsGraphOntoGeometricGroup A A' R) (lv : IsPulledBackLevel A A' R A₁ A₁') : A₁.J.relIndex A.J = A₁'.J.relIndex A'.J := by
  have a1 : (R ⊓ A.J.comap (.fst _ _)).map (.fst _ _) = A.J := le_antisymm (by rintro _ ⟨u, o, rfl⟩; exact o.2) fun s m => (g.2.2.1 s m).elim fun _ r => ⟨_, ⟨r, m⟩, rfl⟩
  have a2 : (R ⊓ A.J.comap (.fst _ _)).map (.snd _ _) = A'.J := le_antisymm (by rintro _ ⟨u, o, rfl⟩; exact g.2.1 u o.1 o.2) fun s m => (g.2.2.2.1 s m).elim fun _ r => ⟨_, ⟨r.2, r.1⟩, rfl⟩
  rw [← congrArg A₁'.J.relIndex a2, ← Subgroup.relIndex_comap, ← congrArg A₁.J.relIndex a1, ← Subgroup.relIndex_comap]
  exact congrArg Subgroup.index (SetLike.ext fun u => lv.2.2 _ u.2.1 u.2.2)
theorem apply_eq_one_of_mem_proPKernel {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (ix : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {π : X.Au → Q} (m : ∀ s ∈ A.J, ∀ t ∈ A.J, π (s * t) = π s * π t)
    (h : ∀ O : OpenSubgroup Q, ∃ H, A.IsCoveringGroup H ∧ ∀ s, s ∈ H ↔ s ∈ A.J ∧ π s ∈ O) {s} (k : s ∈ ProPQuotientKernel₂ A) : π s = 1 := by_contra fun o => by
  obtain ⟨O, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton (Ne.symm o)
  obtain ⟨H, a, b⟩ := h O.toOpenSubgroup
  have e : H.subgroupOf A.J = O.toSubgroup.comap (.mk' (fun s : A.J => π s) fun s t => m _ s.2 _ t.2) := SetLike.ext fun s : A.J => (b s).trans (and_iff_right s.2)
  obtain ⟨j, i⟩ := ix O.toOpenSubgroup
  exact u ((b s).1 (Subgroup.mem_sInf.1 k H ⟨a, e ▸ inferInstance, ((Nat.dvd_prime_pow Fact.out).1 (by rw [Subgroup.relIndex, e, Subgroup.index_comap, ← i]; exact Subgroup.relIndex_dvd_index_of_normal ..)).imp fun _ c => c.2⟩)).2 rfl
end ProPGrothendieck.CurvesOverTowers.K
