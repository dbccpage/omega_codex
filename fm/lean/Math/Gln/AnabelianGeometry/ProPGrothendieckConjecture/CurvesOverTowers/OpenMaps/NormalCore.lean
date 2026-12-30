import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OrbitOfCusps

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {J J₁ N H : Subgroup G}
theorem exists_relIndex_eq_pow_of_pow_mem [(N.subgroupOf J).Normal] (i : N.relIndex J ≠ 0) (h : ∀ x ∈ J, ∃ k : ℕ, x ^ p ^ k ∈ N) : ∃ e, N.relIndex J = p ^ e := by
  have : Finite (J ⧸ N.subgroupOf J) := Nat.finite_of_card_ne_zero i
  exact IsPGroup.iff_card.1 fun x => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, m⟩ := h x x.2
    exact ⟨k, (QuotientGroup.eq_one_iff (x ^ p ^ k)).2 m⟩
omit [Fact p.Prime] in
theorem pow_mem_of_relIndex_eq_pow [(N.subgroupOf J).Normal] {e : ℕ} (i : N.relIndex J = p ^ e) {x} (m : x ∈ J) : x ^ p ^ e ∈ N := by
  have := (N.subgroupOf J).pow_index_mem ⟨x, m⟩
  rwa [show (N.subgroupOf J).index = _ from i] at this
def relativeNormalCore₂ (J H : Subgroup G) : Subgroup G where
  carrier := {s | s ∈ J ∧ ∀ t ∈ J, t * s * t⁻¹ ∈ H}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun t m => by simpa [mul_assoc] using mul_mem (a.2 t m) (b.2 t m)⟩
  one_mem' := ⟨one_mem _, fun t _ => by simp [one_mem]⟩
  inv_mem' a := ⟨inv_mem a.1, fun t m => by simpa [mul_assoc] using inv_mem (a.2 t m)⟩
theorem relativeNormalCore_le : relativeNormalCore₂ J H ≤ H := fun s m => by simpa using m.2 1 (one_mem _)
instance relativeNormalCore_normal : ((relativeNormalCore₂ J H).subgroupOf J).Normal := ⟨fun s m g => ⟨(g * s * g⁻¹).2, fun t o => by simpa [mul_assoc] using m.2 (t * g) (mul_mem o g.2)⟩⟩
omit [Fact p.Prime] in
theorem pow_add_mem_relativeNormalCore [n : (J₁.subgroupOf J).Normal] [(H.subgroupOf J₁).Normal] {a b : ℕ} (i : J₁.relIndex J = p ^ a) (k : H.relIndex J₁ = p ^ b) {x} (m : x ∈ J) : x ^ p ^ (a + b) ∈ relativeNormalCore₂ J H :=
  ⟨pow_mem m _, fun t o => by
    rw [pow_add, pow_mul, ← conj_pow]
    exact pow_mem_of_relIndex_eq_pow k (n.conj_mem ⟨_, pow_mem m _⟩ (pow_mem_of_relIndex_eq_pow i m) ⟨t, o⟩)⟩
theorem exists_mul_eq_of_mem_sup_of_normal {A K D : Subgroup G} (a : A ≤ D) (k : K ≤ D) [(K.subgroupOf D).Normal] {s} (m : s ∈ A ⊔ K) : ∃ x ∈ A, ∃ y ∈ K, x * y = s := by
  have : (⟨s, sup_le a k m⟩ : D) ∈ A.subgroupOf D ⊔ K.subgroupOf D := by rw [← Subgroup.subgroupOf_sup a k]; exact m
  obtain ⟨x, u, y, v, e⟩ := Subgroup.mem_sup_of_normal_right.1 this
  exact ⟨x, u, y, v, congrArg Subtype.val e⟩
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A A₁ : CurveWithCusps X} {H K : Subgroup X.Au}
theorem Gm_conj_mem (h : PadicSimpsonCocycles.AutomorphismCondition X (· ∈ H)) (u : X.Au) : PadicSimpsonCocycles.AutomorphismCondition X fun s => u⁻¹ * s * u ∈ H := by
  obtain ⟨S, f, k⟩ := h
  refine ⟨(u ·) '' S, f.image _, fun s m => k _ (mem_Fx_iff_forall_apply_eq.2 fun x o => ?_)⟩
  have : s (u x) = u x := mem_Fx_iff_forall_apply_eq.1 m _ (o.imp (fun o => ⟨x, o, rfl⟩) fun ⟨c, e⟩ => ⟨_, e ▸ c_res_eq_apply_c u c⟩)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
theorem Gm_forall_of_finite {ι : Type} [Finite ι] {P : ι → X.Au → Prop} (h : ∀ i, PadicSimpsonCocycles.AutomorphismCondition X (P i)) : PadicSimpsonCocycles.AutomorphismCondition X fun s => ∀ i, P i s := by
  choose S f k using h
  exact ⟨⋃ i, S i, Set.finite_iUnion f, fun s m i => k i s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ (Set.subset_iUnion S i)) m)⟩
def normalPPowerIndexFamily (A : CurveWithCusps X) : Set (Subgroup X.Au) := {H | A.IsCoveringGroup H ∧ (H.subgroupOf A.J).Normal ∧ ∃ e, H.relIndex A.J = p ^ e}
theorem open_geometric_group (A : CurveWithCusps X) : A.IsCoveringGroup A.J := ⟨le_rfl, (go_geo A).2, fun _ _ _ _ m _ => m⟩
theorem J_mem_normalPPowerIndexFamily (A : CurveWithCusps X) : A.J ∈ normalPPowerIndexFamily A := ⟨open_geometric_group A, by rw [Subgroup.subgroupOf_self]; infer_instance, 0, by simp⟩
theorem Kp_le_J (A : CurveWithCusps X) : ProPQuotientKernel₂ A ≤ A.J := sInf_le (J_mem_normalPPowerIndexFamily A)
theorem Op_inf₂ (a : A.IsCoveringGroup H) (b : A.IsCoveringGroup K) : A.IsCoveringGroup (H ⊓ K) := ⟨inf_le_left.trans a.1, Gm_and a.2.1 b.2.1, fun V v c s m e => ⟨a.2.2 V v c s m e, b.2.2 V v c s m e⟩⟩
variable (hp : p ≠ 2)
include hp
theorem inf_mem_normalPPowerIndexFamily (a : H ∈ normalPPowerIndexFamily A) (b : K ∈ normalPPowerIndexFamily A) : H ⊓ K ∈ normalPPowerIndexFamily A := by
  obtain ⟨⟨a1, a2, e, a3⟩, b1, b2, f, b3⟩ := And.intro a b
  have : ((H ⊓ K).subgroupOf A.J).Normal := ⟨fun s m g => ⟨a2.conj_mem s m.1 g, b2.conj_mem s m.2 g⟩⟩
  refine ⟨Op_inf₂ a1 b1, this, exists_relIndex_eq_pow_of_pow_mem (relIndex_ne_zero_of_Op hp (Op_inf₂ a1 b1)) fun x m => ⟨e + f, ?_, ?_⟩⟩
  · rw [pow_add, pow_mul]; exact pow_mem (pow_mem_of_relIndex_eq_pow a3 m) _
  · rw [pow_add, mul_comm, pow_mul]; exact pow_mem (pow_mem_of_relIndex_eq_pow b3 m) _
theorem open_relativeNormalCore (o : A.IsCoveringGroup H) : A.IsCoveringGroup (relativeNormalCore₂ A.J H) := by
  have : Finite (A.J ⧸ H.subgroupOf A.J) := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_Op hp o)
  refine ⟨fun _ m => m.1, (Gm_and (go_geo A).2 (Gm_forall_of_finite fun c : A.J ⧸ H.subgroupOf A.J => Gm_conj_mem o.2.1 c.out.1)).imp fun _ k => ⟨k.1, fun s m => ⟨(k.2 s m).1, fun t u => ?_⟩⟩,
    fun V v c s m e => ⟨m, fun t u => o.2.2 (t • V) (Pl_smul_valuationSubring v t) (mt ((normalizes_of_mem_geometric u).2 V).1 c) _ (mul_mem (mul_mem u m) (inv_mem u)) (by simp [mul_smul, e])⟩⟩
  have a := (k.2 s m).2 ((⟨t, u⟩ : A.J)⁻¹ : A.J)
  have b : _ ∈ H.subgroupOf A.J := QuotientGroup.eq.1 (QuotientGroup.out_eq' (((⟨t, u⟩ : A.J)⁻¹ : A.J) : A.J ⧸ H.subgroupOf A.J))
  generalize Quotient.out _ = w at a b
  have := mul_mem (mul_mem (inv_mem (Subgroup.mem_subgroupOf.1 b)) a) (Subgroup.mem_subgroupOf.1 b)
  simpa [mul_assoc] using this
theorem Kp_eq_of_relIndex_eq_pow (l : A.IsCoveringWithSameCusps A₁) (n : (A₁.J.subgroupOf A.J).Normal) {a : ℕ} (i : A₁.J.relIndex A.J = p ^ a) : ProPQuotientKernel₂ A₁ = ProPQuotientKernel₂ A := by
  refine le_antisymm (le_sInf fun H ⟨o, r, e, k⟩ => (sInf_le ?_).trans (inf_le_left (b := A₁.J))) (le_sInf fun H ⟨o, r, e, k⟩ => (sInf_le ?_).trans (relativeNormalCore_le (J := A.J)))
  · have : ((H ⊓ A₁.J).subgroupOf A₁.J).Normal := ⟨fun s m g => ⟨r.conj_mem ⟨s, l.1.1 s.2⟩ m.1 ⟨g, l.1.1 g.2⟩, (g * s * g⁻¹).2⟩⟩
    exact ⟨op_inf_group_of_le l o, this, exists_relIndex_eq_pow_of_pow_mem (relIndex_ne_zero_of_Op hp (op_inf_group_of_le l o)) fun x m => ⟨e, pow_mem_of_relIndex_eq_pow k (l.1.1 m), pow_mem m _⟩⟩
  · have u := open_relativeNormalCore hp ((Op_iff_of_Le l H).1 o).1
    exact ⟨u, inferInstance, exists_relIndex_eq_pow_of_pow_mem (relIndex_ne_zero_of_Op hp u) fun x m => ⟨_, pow_add_mem_relativeNormalCore i k m⟩⟩
omit hp in
instance proPQuotientKernel_normal₂ (A : CurveWithCusps X) : ((ProPQuotientKernel₂ A).subgroupOf A.J).Normal := ⟨fun s m g => Subgroup.mem_sInf.2 fun H h => h.2.1.conj_mem s (Subgroup.mem_sInf.1 m H h) g⟩
omit hp in
theorem exists_inf_le_of_inf_sInf_le (A : CurveWithCusps X) {F : Set (Subgroup X.Au)} (ne : F.Nonempty) (dr : ∀ H ∈ F, ∀ K ∈ F, ∃ L ∈ F, L ≤ H ∧ L ≤ K) (op : ∀ H ∈ F, PadicSimpsonCocycles.AutomorphismCondition X (· ∈ H)) {U : Subgroup X.Au} (u : PadicSimpsonCocycles.AutomorphismCondition X (· ∈ U))
    (le : A.J ⊓ sInf F ≤ U) : ∃ H ∈ F, A.J ⊓ H ≤ U := by
  obtain ⟨S, f, j, t, t1, t2⟩ := A.lv
  have a := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim (adjoin (Qb p) S) (subset_adjoin _ _ t1) t2
  replace j := (range_adjoin_eq_Fx_union_Cs (K := Qb p) S).trans j.symm
  generalize adjoin (Qb p) S = L at *
  have := a.2
  have := compactSpace_Ge L
  have := ne.to_subtype
  obtain ⟨H, e⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (isCompact_univ) (fun H : F => ((H.1.comap (restrictScalarsToAutOnGe L) : Set (Ge L)) \ (U.comap (restrictScalarsToAutOnGe L) : Set (Ge L))))
    (fun H => ((H.1.comap (restrictScalarsToAutOnGe L)).isClosed_of_isOpen (isOpen_comap_restrictScalarsToAutOnGe (op _ H.2))).sdiff (isOpen_comap_restrictScalarsToAutOnGe u))
    (Set.eq_empty_iff_forall_notMem.2 fun x m => (Set.mem_iInter.1 m.2 ⟨_, ne.some_mem⟩).2 (le ⟨j.le ⟨x, rfl⟩, Subgroup.mem_sInf.2 fun H h => (Set.mem_iInter.1 m.2 ⟨H, h⟩).1⟩))
    (fun H K => (dr _ H.2 _ K.2).elim fun L l => ⟨⟨L, l.1⟩, fun x m => ⟨l.2.1 m.1, m.2⟩, fun x m => ⟨l.2.2 m.1, m.2⟩⟩)
  refine ⟨H, H.2, fun s m => by_contra fun o => ?_⟩
  obtain ⟨x, rfl⟩ := j.ge m.1
  exact Set.eq_empty_iff_forall_notMem.1 e x ⟨trivial, m.2, o⟩
theorem exists_level_J_eq_kernel {l : X.Au → ZMod (p ^ 1)} (h : A.IsHomExtendedByZero (pure 0) l) : ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ (∀ s, s ∈ A₁.J ↔ s ∈ A.J ∧ l s = 0) ∧ (A₁.J.subgroupOf A.J).Normal ∧ (∃ e, A₁.J.relIndex A.J = p ^ e) ∧ (l ≠ 0 → A₁.J.relIndex A.J = p) := by
  let φ : A.J →* Multiplicative (ZMod (p ^ 1)) := .mk' (fun s => .ofAdd (l s)) fun s t => congrArg _ (h.1 _ s.2 _ t.2)
  have me : ∀ s, s ∈ φ.ker.map A.J.subtype ↔ s ∈ A.J ∧ l s = 0 := fun s => ⟨by rintro ⟨x, a, rfl⟩; exact ⟨x.2, a⟩, fun a => ⟨⟨s, a.1⟩, a.2, rfl⟩⟩
  obtain ⟨H, o, k⟩ := h.2.2 {0} rfl
  obtain ⟨A₁, a, b⟩ := exists_level_group_eq_of_op hp (k_up o (fun s m => (me s).2 ⟨o.1 m, k s m⟩) (Subgroup.map_subtype_le _))
  have c : A₁.J.subgroupOf A.J = φ.ker := b ▸ Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective _
  have d := (Nat.dvd_prime Fact.out).1 (show A₁.J.relIndex A.J ∣ p by
    rw [Subgroup.relIndex, c, Subgroup.index_ker]
    simpa using Subgroup.card_subgroup_dvd_card φ.range)
  refine ⟨A₁, a, b ▸ me, c ▸ inferInstance, d.elim (fun d => ⟨0, d⟩) fun d => ⟨1, d.trans (pow_one p).symm⟩, fun n => d.resolve_left fun d => n (funext fun s => ?_)⟩
  by_cases m : s ∈ A.J
  · exact ((me s).1 (b ▸ Subgroup.relIndex_eq_one.1 d m)).2
  · exact h.2.1 s m
theorem apply_eq_zero_of_Hm_of_mem_Kp {l : X.Au → ZMod (p ^ 1)} (h : A.IsHomExtendedByZero (pure 0) l) {s} (m : s ∈ ProPQuotientKernel₂ A) : l s = 0 := by
  obtain ⟨A₁, a, b, c, d, -⟩ := exists_level_J_eq_kernel hp h
  exact ((b s).1 (Subgroup.mem_sInf.1 m _ ⟨a.1, c, d⟩)).2
end ProPGrothendieck.CurvesOverTowers.K
