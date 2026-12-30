import Gln.GaussianModel.AllRanks.Ball.GreenBetweenBalls

noncomputable section
namespace Grand.Ball
open Filter Topology Set
open scoped Pointwise

theorem exists_compact_open {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] (t : ∀ x : G, IsOfFinAddOrder x) :
    ∃ C : Set G, IsCompact C ∧ IsOpen C ∧ 0 ∈ C := by
  obtain ⟨W, c, m⟩ := exists_compact_mem_nhds (0 : G)
  have near (x : G) : {y | y - x ∈ W} ∈ 𝓝 x := (continuous_sub_right x).tendsto' x 0 (sub_self x) m
  obtain ⟨F, -, s⟩ := (c.add c).elim_nhds_subcover _ fun x _ => near x
  let H := AddSubgroup.closure (F : Set G)
  have : Finite H := AddCommGroup.finite_of_fg_isAddTorsion H fun x => AddSubmonoid.isOfFinAddOrder_coe.1 (t x)
  refine ⟨(H : Set G) + W, (toFinite _).isCompact.add c, isOpen_iff_mem_nhds.2 ?_, 0, H.zero_mem, 0, mem_of_mem_nhds m, add_zero _⟩
  rintro _ ⟨h, a, w, b, rfl⟩
  filter_upwards [near (h + w)] with y k
  obtain ⟨f, i, j⟩ := mem_iUnion₂.1 (s (add_mem_add b k))
  exact ⟨h + f, H.add_mem a (AddSubgroup.subset_closure i), _, j, by beta_reduce; abel⟩

variable {X : Type*} [Space X] {e f : Idem X}

@[ext] structure Grp (e : Idem X) where
  val : X
  prop : val + -val = e

namespace Grp

@[simp] theorem ball_add (x : Grp e) : e.1 + x.1 = x.1 := by simpa only [x.2] using add_neg_add x.1
@[simp] theorem add_ball (x : Grp e) : x.1 + e = x.1 := (add_comm ..).trans x.ball_add

instance instZero : Zero (Grp e) := ⟨⟨e, by rw [e.2.neg, e.2]⟩⟩
instance instAdd : Add (Grp e) := ⟨fun x y => ⟨x.1 + y.1, by rw [neg_sum, add_add_add_comm, x.2, y.2, e.2]⟩⟩
instance instNeg : Neg (Grp e) := ⟨fun x => ⟨-x.1, by rw [← neg_sum, x.2, e.2.neg]⟩⟩

instance instAddCommGroup : AddCommGroup (Grp e) where
  add_assoc _ _ _ := Grp.ext (add_assoc ..)
  zero_add x := Grp.ext x.ball_add
  add_zero x := Grp.ext x.add_ball
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := Grp.ext ((add_comm ..).trans x.2)
  add_comm _ _ := Grp.ext (add_comm ..)

@[simp] theorem val_zero : (0 : Grp e).1 = e := rfl
@[simp] theorem val_add (x y : Grp e) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem val_neg (x : Grp e) : (-x).1 = -x.1 := rfl

instance instTopologicalSpace : TopologicalSpace (Grp e) := .induced val inferInstance
theorem isEmbedding_val : IsEmbedding (val (e := e)) := ⟨⟨rfl⟩, fun _ _ => Grp.ext⟩
@[fun_prop] theorem continuous_val : Continuous (val (e := e)) := continuous_induced_dom
instance instT2Space : T2Space (Grp e) := isEmbedding_val.t2Space

instance : IsTopologicalAddGroup (Grp e) where
  continuous_add := continuous_induced_rng.2 <| continuous_iff_continuousAt.2 fun p => by
    simpa [add_assoc, ContinuousAt, Function.comp_def] using e.2.tendsto_add (x := p.1.1) (by rw [p.1.2, e.2]) ((continuous_val.comp continuous_fst).tendsto p)
      ((continuous_val.comp continuous_snd).tendsto p)
  continuous_neg := continuous_induced_rng.2 continuous_val.neg

theorem add_smul (x : Grp e) {k l m : ℚˣ} (s : (k + l : ℚ) = m) (i : Idem.act k e ≤ e) : m • x.1 + e = k • x.1 + l • x.1 + e := e.2.add_smul s (by rwa [x.2])

theorem val_nsmul (x : Grp e) (m : ℕ) : ((m + 1) • x).1 = Units.mk0 (m + 1 : ℚ) m.cast_add_one_ne_zero • x.1 + e := by
  induction m with
  | zero => simp
  | succ m i => rw [succ_nsmul', val_add, i, eq_comm, x.add_smul (k := 1) (l := .mk0 _ m.cast_add_one_ne_zero) (by simp [add_comm]) (by simp), one_smul, add_assoc]

end Grp

variable (X) in
@[ext] structure Jump where
  lo : Idem X
  hi : Idem X
  cov : lo ⋖ hi

namespace Jump
variable (J : Jump X) {x : X}

abbrev Q := Grp J.lo

@[simp] theorem lo_add_hi : J.lo.1 + J.hi = J.hi := J.cov.le
@[simp] theorem hi_add_lo : J.hi.1 + J.lo = J.hi := (add_comm ..).trans J.lo_add_hi

theorem hi_add_ne (y : J.Q) : J.hi.1 + x ≠ y.1 := fun k => J.cov.lt.not_ge <| by
  have := y.2
  rw [← k] at this
  rw [Idem.le_def, ← this, ← add_assoc, J.hi.2.add_left]

theorem exists_val (a : J.lo.1 + x = x) (b : J.hi.1 + x ≠ x) : ∃ y : J.Q, y.1 = x := by
  have l : J.lo ≤ ⟨_, isBall_add_neg x⟩ := by rw [Idem.le_def, ← add_assoc, a]
  refine ⟨⟨x, congr($(l.antisymm' (J.cov.le_of_lt (lt_of_not_ge fun (k : _ = x + -x) => b ?_))).1)⟩, rfl⟩
  rw [← add_neg_add x, ← add_assoc, k]

theorem range_val : range (Grp.val (e := J.lo)) = {x | J.hi.1 + x ≠ x} ∩ {x | J.lo.1 + x = x} :=
  subset_antisymm (range_subset_iff.2 fun y => ⟨J.hi_add_ne y, y.ball_add⟩) fun _ k => J.exists_val k.2 k.1

instance : LocallyCompactSpace J.Q := Grp.isEmbedding_val.isInducing.locallyCompactSpace
  ⟨_, _, isOpen_ne_fun (continuous_const_add _) continuous_id, isClosed_eq (continuous_const_add _) continuous_id, J.range_val⟩

def N : AddSubgroup J.Q where
  carrier := {x | J.hi.1 + x.1 = J.hi}
  zero_mem' := J.hi_add_lo
  add_mem' {x y} (a : _ = _) (b : _ = _) := by simp [← add_assoc, a, b]
  neg_mem' {x} (a : _ = _) := by simpa [J.hi.2.neg] using congr(-$a)

theorem not_torsion : ¬∀ x : J.N, IsOfFinAddOrder x := fun t => by
  have : LocallyCompactSpace J.N := IsClosed.locallyCompactSpace (s := (J.N : Set J.Q)) (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨C, c, o, z⟩ := exists_compact_open t
  have emb : IsEmbedding fun x : J.N => x.1.1 := Grp.isEmbedding_val.comp .subtypeVal
  obtain ⟨O, oO, rfl⟩ := emb.isOpen_iff.1 o
  obtain ⟨g, d, -, g₀, g₁⟩ := exists_bump (Z := Oᶜ ∪ range (J.hi.1 + ·)) (oO.isClosed_compl.union (isClosed_range_add J.hi.1)) (c.image emb.continuous).isClosed
    (disjoint_right.2 <| by rintro _ ⟨y, m, rfl⟩ (k | ⟨_, k⟩); exacts [k m, J.hi_add_ne y k])
  have g₂ (x) : g (J.lo + (J.hi + x)) = 0 := g₀.self_of_nhdsSet _ (.inr ⟨_, add_left_comm ..⟩)
  obtain ⟨χ, dχ, i, χ₀, χ₁⟩ := exists_bump (((isClosed_Icc (a := 1 / 3) (b := 2 / 3)).preimage (T J.lo.1 g).continuous).isCompact.image (continuous_const_add J.hi.1)).isClosed
    (isClosed_singleton (x := J.hi.1)) <| disjoint_singleton_right.2 fun ⟨x, ⟨a, b⟩, (k : _ + x = _)⟩ => by
      have n : ¬(J.lo.1 + x ∉ O ∨ ∃ y, J.hi.1 + y = J.lo + x) := fun m => by norm_num [g₀.self_of_nhdsSet _ m] at a
      push Not at n
      obtain ⟨y, v⟩ := J.exists_val (J.lo.2.add_left x) (n.2 _)
      have m : y ∈ J.N := show _ = _ by rwa [v, ← add_assoc, hi_add_lo]
      norm_num [g₁ _ ⟨⟨y, m⟩, show y.1 ∈ O from v ▸ n.1, v⟩] at b
  have dq := T_mem J.hi.1 dχ
  obtain ⟨h, dh, v⟩ : ∃ h ∈ D X, ∀ x, h x = min (χ (J.hi + x)) (max (3 * g (J.lo + x) - 1) 0) :=
    ⟨_, inf_mem dq (sup_mem (sub_mem ((D X).smul_mem 3 (T_mem J.lo.1 d)) one_mem_D) (zero_mem _)), fun _ => rfl⟩
  have zero (x) : h (J.hi + x) = 0 := by simp [v, g₂, (i _).1]
  have := Δ_local (f := h) (sub_mem dh dq) 0 fun x => by
    have : 1 / 3 ≤ g (J.lo + x) → g (J.lo + x) ≤ 2 / 3 → χ (J.hi + x) = 0 := fun a b => χ₀.self_of_nhdsSet _ ⟨x, ⟨a, b⟩, rfl⟩
    obtain ⟨a, b⟩ := i (J.hi + x)
    rw [ContinuousMap.sub_apply, T_apply, v]
    generalize χ _ = s, g _ = t at this a b ⊢; clear * - this a b; grind
  rw [map_sub, sub_apply, J.hi.2.orth dq (J.hi.2.T_T _) zero, sub_zero] at this
  have := eq_far dh this.le 0
  rw [← add_far J.hi.1, zero] at this
  norm_num [v, χ₁ _ rfl, g₁ J.lo ⟨0, z, rfl⟩] at this

theorem act_hi (k) : Idem.act k J.hi = J.hi := by
  have le (m : ℕ) : Idem.act (.mk0 _ m.cast_add_one_ne_zero) J.hi ≤ J.hi := by
    induction m with
    | zero => simp
    | succ m i => exact Idem.act_add_le (l := 1) (by simp) i (by simp)
  have nat (m : ℕ) (n : (m : ℚ) ≠ 0) : Idem.act (.mk0 _ n) J.hi = J.hi := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.cast_ne_zero.1 n)
    push_cast
    refine (le m).eq_of_not_lt fun l => J.not_torsion fun x => isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m + 1, m.succ_pos, Subtype.ext (Grp.ext ((x.1.val_nsmul m).trans ?_))⟩
    have a : _ = _ := J.cov.le_of_lt l
    have b : _ = _ := x.2
    show _ = J.lo.1
    generalize x.1.1 = y at b
    rw [← a, Idem.val_act, ← add_assoc, ← smul_add, add_comm y, b]
  have int (m : ℤ) (n : (m : ℚ) ≠ 0) : Idem.act (.mk0 _ n) J.hi = J.hi := by
    obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact nat m n
    · rw [show Units.mk0 _ n = -1 * .mk0 (m : ℚ) (by simpa using n) by ext; simp, Idem.act_mul, nat, Idem.act_neg_one]
  have := int k.1.num (by simp)
  rwa [show Units.mk0 (k.1.num : ℚ) _ = k * .mk0 (k.1.den : ℚ) (by simp) by ext; simp, Idem.act_mul, nat] at this

theorem act_lo (k) : Idem.act k J.lo = J.lo := (J.act_hi k ▸ (apply_covBy_apply_iff (Idem.act k)).2 J.cov).unique_left J.cov
@[simp] theorem smul_lo (k : ℚˣ) : k • J.lo.1 = J.lo := congr($(J.act_lo k).1)

instance : SMul ℚ J.Q := ⟨fun k x => if n : k = 0 then 0 else ⟨Units.mk0 k n • x.1, by rw [neg_def, smul_comm, ← smul_add, ← neg_def, x.2, smul_lo]⟩⟩

theorem val_smul (k : ℚˣ) (x : J.Q) : ((k : ℚ) • x).1 = k • x.1 := (congrArg Grp.val (dite_eq_right k.ne_zero)).trans (by simp)

instance : Module ℚ J.Q := by
  have z (x : J.Q) : (0 : ℚ) • x = 0 := dite_eq_left rfl
  have c (k : ℚ) : k = 0 ∨ ∃ u : ℚˣ, k = u := GroupWithZero.eq_zero_or_unit k
  refine .ofMinimalAxioms (fun k x y => ?_) (fun k l x => ?_) (fun k l x => ?_) fun x => Grp.ext ((J.val_smul 1 x).trans (one_smul ..))
  · obtain rfl | ⟨k, rfl⟩ := c k
    · simp [z]
    · ext; simp [val_smul]
  · obtain rfl | ⟨k, rfl⟩ := c k
    · simp [z]
    obtain rfl | ⟨l, rfl⟩ := c l
    · simp [z]
    obtain s | ⟨m, s⟩ := c (k + l) <;> rw [s] <;> ext
    · obtain rfl : l = k * -1 := by ext; simp; linarith
      rw [z, Grp.val_add, val_smul, val_smul, mul_smul, ← smul_add, ← neg_def, x.2, smul_lo]; rfl
    · simpa [← val_smul, add_assoc] using x.add_smul s (J.act_lo k).le
  · obtain rfl | ⟨k, rfl⟩ := c k
    · simp [z]
    obtain rfl | ⟨l, rfl⟩ := c l <;> ext
    · simp [z, val_smul]
    · simp only [← Units.val_mul, val_smul, mul_smul]

instance : ContinuousConstSMul ℚ J.Q := ⟨fun k => by
  obtain rfl | ⟨k, rfl⟩ := GroupWithZero.eq_zero_or_unit k
  · simpa using continuous_const
  · exact continuous_induced_rng.2 ((Grp.continuous_val.const_smul k).congr fun x => (J.val_smul k x).symm)⟩

def j : V X →ₗ[ℚ] J.Q := AddMonoidHom.toRatLinearMap <| .mk' (fun u => ⟨J.lo + tor u, by simp [add_add_add_comm _ (tor u), J.lo.2.neg, J.lo.2.eq]⟩)
  fun u v => Grp.ext (by simp [add_add_add_comm _ (tor u), J.lo.2.eq])

@[simp] theorem val_j (u) : (J.j u).1 = J.lo + tor u := rfl
theorem continuous_j : Continuous J.j := continuous_induced_rng.2 ((continuous_const_add _).comp continuous_tor)

end Jump
end Grand.Ball
