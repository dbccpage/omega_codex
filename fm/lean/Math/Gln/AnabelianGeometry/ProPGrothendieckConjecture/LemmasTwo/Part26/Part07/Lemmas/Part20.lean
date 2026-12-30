import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology ProPGrothendieck.CurveTowers
theorem tw_in {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N : Subfield X.T.KK} {θ : RingAut X.T.KK} {c : MulAut X.P} (th : X.IsTameGenerator N θ c) {z : X.P} (hz : z ∈ X.DecompositionSet₂ X.v) : c z * z⁻¹ ∈ X.TowerInertiaSet X.v := by
  show ∀ a, X.v a ≤ 1 → X.v (X.T.af (c z * z⁻¹) a - a) < 1
  intro a ha
  replace hz : ∀ a, X.v (X.T.af z a) = X.v a := hz
  have na := X.gd.1
  have h1 : ∀ a, X.v a ≤ 1 → X.v (θ a - a) < 1 := fun a => (th.2 a).1
  have h2 : ∀ a, X.v a ≤ 1 → X.v (θ a) ≤ 1 := fun a h => by
    have := na (θ a - a) a
    rw [sub_add_cancel] at this
    exact this.trans (max_le (h1 a h).le h)
  have h3 : ∀ (m : ℕ) a, X.v a ≤ 1 → X.v ((θ ^ m) a) ≤ 1 := fun m => m.rec (fun _ h => h) fun m k a h => by rw [pow_succ']; exact h2 _ (k a h)
  obtain ⟨b, hb⟩ : ∃ b, X.T.af z b = a := ⟨X.T.af z⁻¹ a, by rw [← M.towerAction_mul_apply, mul_inv_cancel, map_one]; rfl⟩
  have vb : X.v b ≤ 1 := by rw [← hz b, hb]; exact ha
  obtain ⟨m, pm, hm⟩ := th.1.2.2.2 b
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h0 => pm (h0 ▸ dvd_zero p)
  obtain ⟨b', vb', e1⟩ : ∃ b', X.v b' ≤ 1 ∧ θ b' = b := ⟨(θ ^ m) b, h3 m b vb, by rw [pow_succ'] at hm; exact hm⟩
  have e2 : X.T.af (c z * z⁻¹) a = θ (X.T.af z b') := calc
    _ = X.T.af (c z) (X.T.af z⁻¹ (X.T.af z b)) := by rw [M.towerAction_mul_apply, hb]
    _ = X.T.af (c z) b := by rw [← M.towerAction_mul_apply z⁻¹ z, inv_mul_cancel, map_one]; rfl
    _ = X.T.af (c z) (θ b') := by rw [e1]
    _ = θ (X.T.af z b') := (DFunLike.congr_fun (th.1.2.2.1 z) b').symm
  have d1 : X.v (X.T.af z b' - a) < 1 := by rw [← hb, ← map_sub, hz, ← e1, X.v.map_sub]; exact h1 b' vb'
  have := na (θ (X.T.af z b') - X.T.af z b') (X.T.af z b' - a)
  rw [sub_add_sub_cancel] at this
  rw [e2]
  exact this.trans_lt (max_lt (h1 _ ((hz b').trans_le vb')) d1)
theorem tw_w {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N Φ c} (h : X.ActsWithOrderPrimeToP N Φ c) : ∀ W ∈ 𝓝 (1 : X.P), ∃ m, ¬ p ∣ m ∧ ∀ n d, d⁻¹ * (c ^ (m * n)) d ∈ W := fun W u => by
  classical
  obtain ⟨W', w1, w2, w3⟩ := mem_nhds_iff.1 u
  let S (a : X.T.KK) : Subgroup X.P := (MulAction.stabilizer _ a).comap X.T.af
  obtain ⟨s, e⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (w2.isClosed_compl.isCompact) (fun a => (S a : Set X.P)) (fun a => (S a).isClosed_of_isOpen (X.T.lin.2 a))
    (Set.eq_empty_of_forall_notMem fun d o => o.1 (X.T.inj (a₁ := d) (a₂ := 1) (RingEquiv.ext fun a => by rw [map_one]; exact Set.mem_iInter.1 o.2 a) ▸ w3))
  have f : (⋃ a ∈ s, Set.range (X.T.af · a)).Finite := s.finite_toSet.biUnion fun a _ => ((IsLocallyConstant.iff_eventually_eq _).2 fun x => (((X.T.lin.2 a).preimage (continuous_const_mul x⁻¹)).eventually_mem (show x ∈ _ by simp)).mono fun y o => by
    rw [← mul_inv_cancel_left x y, map_mul]; exact congrArg (X.T.af x) o).range_finite
  choose m m0 m1 using h.2.2.2
  have k (n : ℕ) : ∀ d, Φ ^ n * X.T.af d = X.T.af ((c ^ n) d) * Φ ^ n := n.rec (by simp) fun n b d => by rw [pow_succ, mul_assoc, h.2.2.1, ← mul_assoc, b, mul_assoc, pow_succ]; rfl
  refine ⟨∏ a ∈ f.toFinset, m a, fun o => (hp.out.prime.exists_mem_finset_dvd o).elim fun a b => m0 a b.2, fun n d => w1 (by_contra fun o => e.le ⟨o, Set.mem_iInter₂.2 fun a b => ?_⟩)⟩
  have v (x) : (Φ ^ ((∏ a ∈ f.toFinset, m a) * n)) (X.T.af x a) = X.T.af x a := by
    obtain ⟨j, t⟩ := (Finset.dvd_prod_of_mem m (f.mem_toFinset.2 (Set.mem_biUnion b ⟨x, rfl⟩))).mul_right n
    rw [t, pow_mul]; exact pow_mem (show Φ ^ _ ∈ MulAction.stabilizer _ _ from m1 _) j
  have := v 1
  rw [map_one] at this
  show X.T.af _ a = a
  rw [map_mul, map_inv]
  exact (X.T.af d).symm_apply_eq.2 ((congrArg _ this.symm).trans ((DFunLike.congr_fun (k _ d) a).symm.trans (v d)))
theorem primeToP_order_of_tower_action {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N Φ c} (h : X.ActsWithOrderPrimeToP N Φ c) : HasOrderPrimeToP p c := ⟨h.2.1, fun U => by
  obtain ⟨m, m0, m1⟩ := tw_w h U (U.isOpen.mem_nhds U.one_mem)
  exact ⟨m, m0, fun y => by simpa using U.inv_mem (m1 1 y⁻¹)⟩⟩
section
variable {P : Type} [Group P] (c : MulAut P) (U : Subgroup P)
def tw_k (h : ∀ y, c y ∈ U ↔ y ∈ U) : MulAut U where
  toFun d := ⟨c d, (h d).2 d.2⟩
  invFun d := ⟨c⁻¹ d, (h _).1 (by simp)⟩
  left_inv d := Subtype.ext (by simp)
  right_inv d := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (map_mul c a.1 b.1)
theorem coe_restrict_aut_pow_apply (h : ∀ y, c y ∈ U ↔ y ∈ U) (n : ℕ) (d : U) : ((tw_k c U h ^ n) d).1 = (c ^ n) d.1 := by
  induction n generalizing d with
  | zero => rfl
  | succ n k => rw [pow_succ, pow_succ]; exact k _
variable [TopologicalSpace P]
def tw_K : Set (U →* U) := {κ | Continuous κ ∧ ((∀ d, (κ d).1 = c d) ∨ ∃ s, ∀ d, (κ d).1 = s * d * s⁻¹)}
variable {c U} [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {p q : ℕ}
theorem tw_core (hq : q.Prime) (pq : HasOrderPrimeToP p c) (oU : IsOpen (U : Set P)) {T : Set U} (o : IsOpen T) (m : 1 ∈ T) {S : Set U} (hS : ∀ κ ∈ tw_K c U, ∀ d ∈ S, κ d ∈ S) :
    ∃ Q : Subgroup U, IsOpenNormalOfPrimePowerIndex q Q ∧ S ⊆ Q ∧ (∀ L : Subgroup U, IsOpenNormalOfPrimePowerIndex q L → T ⊆ L → S ⊆ L → Q ≤ L) ∧ ∀ κ ∈ tw_K c U, ∀ d ∈ Q, κ d ∈ Q := by
  have := Fact.mk hq
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  obtain ⟨W, oW, nW, cW, sW⟩ := exists_stable_open_normal_subgroup_subset pq (oU.isOpenMap_subtype_val _ o) ⟨1, m, rfl⟩
  have o' : IsOpen (W.subgroupOf U : Set U) := oW.preimage continuous_subtype_val
  have := (W.subgroupOf U).quotient_finite_of_isOpen o'
  have := (W.subgroupOf U).finiteIndex_of_finite_quotient
  refine ⟨tw_Q q (W.subgroupOf U) S, tw_lq hq o' Subgroup.FiniteIndex.index_ne_zero, tw_sub, fun L h t s => tw_le h (fun d w => t ?_) s, fun κ k => tw_st κ k.1 (fun d w => ?_) (hS κ k)⟩
  · obtain ⟨d', a, b⟩ := sW w
    exact Subtype.ext b ▸ a
  · show (κ d).1 ∈ W
    rcases k.2 with e | ⟨s, e⟩
    · exact e d ▸ cW _ w
    · exact e d ▸ nW.conj_mem _ w s
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
