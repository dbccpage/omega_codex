import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Residues

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology PadicInt
open scoped Pointwise
theorem exists_finite_normal_core_relIndex_eq_pow {G : Type} [Group G] (q k : ℕ) [Fact q.Prime] {J N : Subgroup G} (f : N.relIndex J ≠ 0) (w : ∀ s ∈ J, s ^ q ^ k ∈ N) : ∃ (H : Subgroup G) (T : Set G), T.Finite ∧ T ⊆ J ∧ H ≤ N ∧
    (∀ s ∈ J, (∀ o ∈ T, o⁻¹ * s * o ∈ N) → s ∈ H) ∧ (H.subgroupOf J).Normal ∧ ∃ e, H.relIndex J = q ^ e := by
  have : (N.subgroupOf J).FiniteIndex := ⟨f⟩
  have e : ((N.subgroupOf J).normalCore.map J.subtype).subgroupOf J = _ := Subgroup.comap_map_eq_self_of_injective J.subtype_injective _
  refine ⟨(N.subgroupOf J).normalCore.map J.subtype, Set.range fun x : J ⧸ N.subgroupOf J => x.out.1, Set.finite_range _, by rintro _ ⟨x, rfl⟩; exact x.out.2,
    by rintro _ ⟨s, m, rfl⟩; exact (N.subgroupOf J).normalCore_le m, fun s m h => ⟨⟨s, m⟩, fun g => ?_, rfl⟩, by rw [e]; infer_instance, ?_⟩
  · obtain ⟨o, c, d⟩ : ∃ o : G, o⁻¹ * g.1⁻¹ ∈ N ∧ o⁻¹ * s * o ∈ N := ⟨((g⁻¹ : J) : J ⧸ N.subgroupOf J).out.1, (QuotientGroup.eq (s := N.subgroupOf J)).1 (QuotientGroup.out_eq' ((g⁻¹ : J) : J ⧸ N.subgroupOf J)), h _ ⟨_, rfl⟩⟩
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using mul_mem (mul_mem (inv_mem c) d) c
  · rw [Subgroup.relIndex, e]
    refine IsPGroup.exists_card_eq (G := J ⧸ _) (QuotientGroup.mk_surjective.forall.2 fun s => ⟨k, (QuotientGroup.mk_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 fun g => ?_)⟩)
    rw [← conj_pow]
    exact w _ (g * s * g⁻¹).2
theorem exists_forall_inv_mul_notMem_of_commutator_notMem {G : Type} [Group G] (N I : Subgroup G) [N.Normal] (i : ∀ a ∈ I, ∀ b ∈ I, a * b * a⁻¹ * b⁻¹ ∈ N) {a b : G} (n : a * b * a⁻¹ * b⁻¹ ∉ N) : ∃ g : G, ∀ h ∈ N, h⁻¹ * g ∉ I := by
  by_contra! z
  obtain ⟨⟨h, u, x⟩, l, v, y⟩ := And.intro (z a) (z b)
  have k : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N ↔ (a * b * (a : G ⧸ N)⁻¹ * (b : G ⧸ N)⁻¹ : G ⧸ N) = 1 := fun a b => (QuotientGroup.eq_one_iff _).symm
  have c : ∀ h ∈ N, ∀ a : G, ((h⁻¹ * a : G) : G ⧸ N) = a := fun h u a => by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff h).2 u, inv_one, one_mul]
  exact n ((k a b).2 (by rw [← c h u a, ← c l v b]; exact (k _ _).1 (i _ x _ y)))
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p}
theorem proPKernel_le_of_pow_mem (p2 : p ≠ 2) (k : ℕ) (A : CurveWithCusps X) {N : Subgroup X.Au} (h : A.IsCoveringGroup N) (w : ∀ s ∈ A.J, s ^ p ^ k ∈ N) : ProPQuotientKernel₂ A ≤ N := by
  obtain ⟨H, T, t1, t2, le, k, e⟩ := exists_finite_normal_core_relIndex_eq_pow p k (relIndex_ne_zero_of_Op p2 h) w
  obtain ⟨S, f, hS⟩ := h.2.1
  refine le_trans (sInf_le (show H ∈ {H | A.IsCoveringGroup H ∧ (H.subgroupOf A.J).Normal ∧ ∃ e, H.relIndex A.J = p ^ e} from ⟨⟨le.trans h.1, ⟨S ∪ ⋃ o ∈ T, o '' S, f.union (t1.biUnion fun x _ => f.image _), fun s m => k s (h.1 (hS s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m))) fun o c => hS _ (mem_Fx_iff_forall_apply_eq.2 fun x a => ?_)⟩,
    fun W a b s m r => k s m fun o c => h.2.2 (o⁻¹ • W) (Pl_smul_valuationSubring a _) (fun d => b (by simpa using (A.st _ d).2 _ (t2 c))) _ (mul_mem (mul_mem (inv_mem (t2 c)) m) (t2 c)) (by simp [mul_smul, r])⟩, e⟩)) le
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 m (o x) (a.imp (fun a => .inr (Set.mem_biUnion c ⟨x, a, rfl⟩)) fun a => by rwa [mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 (t2 c)) x a]), ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
theorem inertiaNontrivialAtCusp_of_eulerRankExistsUnique (eu : EulerRankExistsUnique) : InertiaNontrivialAtCusp := by
  intro p _ X p2 A D hy le V v
  obtain ⟨H, o, r, ⟨e, i⟩, a, a1, b, b1, n⟩ := hy p Fact.out
  obtain ⟨D₁, l, rfl⟩ := exists_level_group_eq_of_op p2 o
  obtain ⟨g, hg⟩ := exists_forall_inv_mul_notMem_of_commutator_notMem (D₁.J.subgroupOf D.J) (MulAction.stabilizer D.J V) (fun a u b v' => commutator_stabilizer_mem_of_Op p2 (D.st V v).1 o a.2 u b.2 v') (a := ⟨a, a1⟩) (b := ⟨b, b1⟩) n
  obtain ⟨f, hf, s, m, rs, fs⟩ := exists_Hz_stabilizer_apply_eq_one (D := D₁) eu p2 (l.2 ▸ v) ⟨g.1 • V, l.2 ▸ (D.st V v).2 _ g.2, fun u c d => hg ⟨u, o.1 c⟩ c (by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact d.symm)⟩
  have z1 : f 1 = 0 := by simpa using hf.1 1 (one_mem _) 1 (one_mem _)
  have fp : ∀ u ∈ D₁.J, ∀ k : ℕ, f (u ^ k) = k * f u := fun u c k => by
    induction k with
    | zero => simpa using z1
    | succ k ih => rw [pow_succ, hf.1 _ (pow_mem c k) _ c, ih]; push_cast; ring
  obtain ⟨t, ht, tb⟩ := exists_transcendental_group_le_fixing_insert D
  obtain ⟨M, M0, sM⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (H := A.J) (K := D.J) (fun z => ((kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X p2).2.2 t A.J ht (le.trans tb) (go_geo A).2).1 (Subgroup.relIndex_eq_zero_of_le_right tb z)) (o.1 m)
  refine ⟨s ^ M, sM.2.1, (MulAction.stabilizer X.Au V).pow_mem rs M, fun c => ?_⟩
  have fi : ∀ u ∈ D₁.J, f u⁻¹ = -f u := fun u c => by
    have := hf.1 _ c _ (inv_mem c)
    rw [mul_inv_cancel, z1] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  let N : Subgroup X.Au :=
    { carrier := {u | u ∈ D₁.J ∧ toZModPow M (f u) = 0}
      one_mem' := ⟨one_mem _, by rw [z1, map_zero]⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, by rw [hf.1 _ x.1 _ y.1, map_add, x.2, y.2, add_zero]⟩
      inv_mem' := fun x => ⟨inv_mem x.1, by rw [fi _ x.1, map_neg, x.2, neg_zero]⟩ }
  obtain ⟨H₂, o₂, h₂⟩ := hf.2.2 _ ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ M {0}).mem_nhds (map_zero (toZModPow (p := p) M)))
  have oN : D.IsCoveringGroup N := ((Op_iff_of_Le l N).1 (k_up (G := N) o₂ (fun u c => ⟨o₂.1 c, h₂ u c⟩) fun _ c => c.1)).1
  have kN : ProPQuotientKernel₂ D ≤ N := proPKernel_le_of_pow_mem p2 (e + M) D oN fun u c => by
    have d : u ^ p ^ e ∈ D₁.J := i ▸ Subgroup.pow_index_mem (D₁.J.subgroupOf D.J) ⟨u, c⟩
    rw [pow_add, pow_mul]
    refine ⟨pow_mem d _, ?_⟩
    rw [fp _ d, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have := (kN c).2
  rw [fp s m, fs, mul_one, map_natCast, ZMod.natCast_eq_zero_iff] at this
  exact (Nat.le_of_dvd M0 this).not_gt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
theorem inertiaNontrivialAtCusp_holds : InertiaNontrivialAtCusp := inertiaNontrivialAtCusp_of_eulerRankExistsUnique (eulerRankExistsUnique_of_levelsRanksParameters levelsRanksParameters_holds)
end ProPGrothendieck.CurvesOverTowers.K
