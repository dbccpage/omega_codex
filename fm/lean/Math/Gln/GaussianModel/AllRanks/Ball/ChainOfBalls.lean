import Gln.GaussianModel.AllRanks.Ball.DirichletEnergy

noncomputable section
namespace Grand.Ball
open Filter Topology Set
open Space (A L)

variable {X : Type*} [Space X] {g h : C(X, ℝ)} {e f x y : X}

def IsBall (e : X) : Prop := e + e = e

theorem isClosed_range_add (x : X) : IsClosed (range (x + ·)) := (isCompact_range (continuous_const_add x)).isClosed

theorem add_neg_add (x : X) : x + -x + x = x := by
  obtain ⟨y, k : x + -x + y = x⟩ : x ∈ range (x + -x + ·) := by
    by_contra n
    obtain ⟨h, d, -, a, b⟩ := exists_bump (isClosed_range_add _) isClosed_singleton (disjoint_singleton_right.2 n)
    have z : T (-x + x) h = 0 := by ext y; exact a.self_of_nhdsSet _ ⟨y, by rw [add_comm (-x)]; rfl⟩
    simpa [b x rfl, a.self_of_nhdsSet far ⟨far, add_far _⟩] using eq_far (T_mem x d) (by simp [Δ_T x d, T_T, z]) 0
  refine eq_of_forall fun h => D_induction h (isClosed_eq (by fun_prop) (by fun_prop)) fun h d => ?_
  have a := T_mem x d
  have b := T_mem (-x) a
  have l := Δ_T_le y b
  rw [show T y (T (-x) (T x h)) = T x h by rw [T_T, T_T, show y + -x + x = x from Eq.trans (by ac_rfl) k]] at l
  have := eq_far (sub_mem (T_mem x b) a) (by simp only [map_sub, sub_apply, Δ_symm a (T_mem x b), Δ_T x b (T x h)]; linarith [Δ_T_le x b]) 0
  simpa [sub_eq_zero, add_assoc] using this

theorem isBall_add_neg (x : X) : IsBall (x + -x) := by rw [IsBall, ← add_assoc, add_neg_add]
theorem isBall_zero : IsBall (0 : X) := add_zero _
theorem isBall_far : IsBall (far : X) := add_far _

namespace IsBall
variable (b : IsBall e)
include b

theorem eq : e + e = e := b
theorem add_left (x : X) : e + (e + x) = e + x := by rw [← add_assoc, b]
theorem add_right (x : X) : x + e + e = x + e := by rw [add_assoc, b]
theorem smul (k : ℚˣ) : IsBall (k • e) := by rw [IsBall, ← smul_add, b]
theorem add (c : IsBall f) : IsBall (e + f) := by rw [IsBall, add_add_add_comm, b, c]
theorem T_T (h) : T e (T e h) = T e h := by rw [Ball.T_T, b]

theorem neg : -e = e := by
  have : e + -e = e := by simpa [add_right_comm e (-e), b.eq] using add_neg_add e
  rw [← this, neg_sum, neg_neg, add_comm]

theorem Δ_eq (d : h ∈ D X) (i : T e h = h) (g) : Δ h (T e g) = Δ h g := by rw [← b.neg, ← Δ_T e d, i]
theorem orth (d : h ∈ D X) (i : T e h = h) (z : ∀ x, g (e + x) = 0) : Δ h g = 0 := by rw [← b.Δ_eq d i, show T e g = 0 from ContinuousMap.ext z, map_zero]

theorem exists_between (c : IsBall f) (n : e + f ≠ e) : ∃ g ∈ D X, (∀ x, g x ∈ Icc 0 1) ∧ T e g = g ∧ (∀ x, g (f + x) = 0) ∧ g 0 = 1 := by
  obtain ⟨h, d, i, z, o⟩ := exists_bump (isClosed_range_add f) (isClosed_singleton (x := e))
    (disjoint_singleton_right.2 fun ⟨x, k⟩ => n (by rw [← k, add_comm, c.add_left]))
  exact ⟨T e h, T_mem e d, fun _ => i _, b.T_T h, fun x => z.self_of_nhdsSet _ ⟨e + x, add_left_comm ..⟩, o _ (add_zero e)⟩

theorem total (c : IsBall f) : e + f = f ∨ f + e = e := by
  by_contra! n
  obtain ⟨g, d, l, i, z, o⟩ := b.exists_between c (add_comm f e ▸ n.2)
  obtain ⟨g', d', l', i', z', o'⟩ := c.exists_between b (add_comm e f ▸ n.1)
  have m := sub_mem (add_mem d d') one_mem_D
  have u := b.orth (g := (g + g' - 1) ⊔ 0) d i fun x => by simp [z', (l _).2]
  have v := c.orth (g := (g + g' - 1) ⊔ 0) d' i' fun x => by simp [z, (l' _).2]
  simpa [o, o', add_far f ▸ z far, add_far e ▸ z' far] using eq_far (sup_mem m (zero_mem _)) (by simp [Δ_sup m, u, v]) 0

theorem tendsto_add {ι} {l : Filter ι} {u v : ι → X} (k : x + -x + e = e) (s : Tendsto u l (𝓝 x)) (t : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => u i + v i + e) l (𝓝 (x + y + e)) := by
  have key {h} (d : h ∈ D X) (i : T e h = h) : Tendsto (fun i => h (u i + v i)) l (𝓝 (h (x + y))) := Metric.tendsto_nhds.2 fun ε p => by
    obtain ⟨C, q⟩ := exists_unit X
    obtain ⟨q, dq, -, near, -⟩ := q h h (ε / 4) (by positivity)
    obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt (a := ε / 4) (by positivity) (en q)
    have iso : Δ (T x h) (T x h) = Δ h h := by rw [Δ_T x d]; congr 1; rw [← i, Ball.T_T, Ball.T_T, add_comm (-x), k]
    filter_upwards [(((continuous_apply_T (Δ (T x h)) h).tendsto x).comp s).eventually_const_lt (sub_lt_self _ (half_pos (pow_pos pos 2))),
      Metric.tendsto_nhds.1 (((T x h).continuous.tendsto y).comp t) (ε / 4) (by positivity)] with i a c
    have small : en (T (u i) h - T x h) ≤ δ := Real.sqrt_le_iff.2 ⟨pos.le, by
      simp only [Function.comp, map_sub, sub_apply, Δ_symm (T_mem (u i) d) (T_mem x d)] at a ⊢; linarith [Δ_T_le (u i) d]⟩
    have p := (abs_le_norm _ (v i)).trans ((norm_conv_Δ dq (sub_mem (T_mem (u i) d) (T_mem x d))).trans (mul_le_mul_of_nonneg_left small (energyNorm_nonneg q)))
    have r := (abs_le_norm _ (u i + v i)).trans near
    have r' := (abs_le_norm _ (x + v i)).trans near
    simp only [map_sub, ← T_conv, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, T_apply, Function.comp, Real.dist_eq,
      abs_le, abs_lt] at p r r' c ⊢
    constructor <;> linarith [p.1, p.2, r.1, r.2, r'.1, r'.2, c.1, c.2]
  refine (nhds_basis_opens _).tendsto_right_iff.2 fun U ⟨m, o⟩ => ?_
  obtain ⟨h, d, -, z, one⟩ := exists_bump o.isClosed_compl isClosed_singleton (disjoint_singleton_right.2 (not_not.2 m))
  filter_upwards [(key (T_mem e d) (b.T_T h)).eventually_ne (b₂ := 0) (by simp [one _ (add_comm e _)])] with i n
  by_contra c
  exact n (by rw [T_apply, add_comm, z.self_of_nhdsSet _ c])

theorem add_smul {k l m : ℚˣ} (s : (k + l : ℚ) = m) (i : k • (x + -x) + e = e) : m • x + e = k • x + l • x + e := by
  have : (comap pt (𝓝 x)).NeBot := comap_neBot fun _ => denseRange_pt.mem_nhds
  have t : Tendsto pt (comap pt (𝓝 x)) (𝓝 x) := tendsto_comap
  refine tendsto_nhds_unique (((continuous_add_const e).tendsto _).comp (t.const_smul m))
    ((b.tendsto_add (by rwa [neg_def, smul_comm, ← smul_add]) (t.const_smul k) (t.const_smul l)).congr fun a => ?_)
  simp only [Function.comp, smul_pt, ← pt_add, ← _root_.add_smul, s]

end IsBall

theorem isClosed_isBall : IsClosed {e : X | IsBall e} := isClosed_of_closure_subset fun x m => by
  have (f) (b : IsBall f) : x + f = f ∨ f + x = x :=
    closure_minimal (fun e (c : IsBall e) => c.total b) ((isClosed_eq (continuous_add_const f) continuous_const).union (isClosed_eq (continuous_const_add f) continuous_id)) m
  exact (closure_minimal this ((isClosed_eq (continuous_const_add x) continuous_id).union (isClosed_eq (continuous_add_const x) continuous_const)) m).elim id id

variable (X) in
abbrev Idem := {e : X // IsBall e}

namespace Idem
variable {e f : Idem X}

instance instLinearOrder : LinearOrder (Idem X) where
  le e f := e.1 + f = f
  le_refl e := e.2
  le_trans a b c (h : _ = _) (k : _ = _) := show _ = _ by rw [← k, ← add_assoc, h]
  le_antisymm a b (h : _ = _) (k : _ = _) := Subtype.ext (by rw [← h, add_comm, k])
  le_total a b := a.2.total b.2
  toDecidableLE := Classical.decRel _

instance : BoundedOrder (Idem X) where
  top := ⟨far, isBall_far⟩
  le_top e := add_far e.1
  bot := ⟨0, isBall_zero⟩
  bot_le e := zero_add e.1

theorem le_def : e ≤ f ↔ e.1 + f = f := .rfl
@[simp] theorem val_top : (⊤ : Idem X).1 = far := rfl
@[simp] theorem val_bot : (⊥ : Idem X).1 = 0 := rfl
instance instNontrivial : Nontrivial (Idem X) := ⟨⊥, ⊤, fun e => zero_ne_far congr(($e).1)⟩
instance : CompactSpace (Idem X) := isCompact_iff_compactSpace.1 isClosed_isBall.isCompact
instance : ClosedIicTopology (Idem X) := ⟨fun f => isClosed_eq ((continuous_add_const f.1).comp continuous_subtype_val) continuous_const⟩
instance : ClosedIciTopology (Idem X) := ⟨fun e => isClosed_eq ((continuous_const_add e.1).comp continuous_subtype_val) continuous_subtype_val⟩

def act (k : ℚˣ) : Idem X ≃o Idem X where
  toFun e := ⟨_, e.2.smul k⟩
  invFun e := ⟨_, e.2.smul k⁻¹⟩
  left_inv e := by simp
  right_inv e := by simp
  map_rel_iff' := by simp [le_def, ← smul_add]

@[simp] theorem val_act (k) (e : Idem X) : (act k e).1 = k • e.1 := rfl
@[simp] theorem act_one (e : Idem X) : act 1 e = e := Subtype.ext (one_smul ..)
theorem act_neg_one (e : Idem X) : act (-1) e = e := Subtype.ext e.2.neg
theorem act_mul (k l) (e : Idem X) : act (k * l) e = act k (act l e) := Subtype.ext (mul_smul ..)

theorem act_add_le {k l m : ℚˣ} (s : (k + l : ℚ) = m) (a : act k e ≤ f) (b : act l e ≤ f) : act m e ≤ f := by
  simp only [le_def, val_act] at a b ⊢
  rw [f.2.add_smul s (by rwa [e.2.neg, e.2]), add_assoc, b, a]

theorem exists_between (l : e < f) : ∃ g ∈ D X, (∀ x, g x ∈ Icc 0 1) ∧ T e.1 g = g ∧ (∀ x, g (f + x) = 0) ∧ g 0 = 1 :=
  e.2.exists_between f.2 fun k => l.not_ge ((add_comm ..).trans k)

theorem add_ne_pt (n : e ≠ ⊥) (x a) : e.1 + x ≠ pt a := fun k => n <| Subtype.ext <| by
  have : e.1 + (x + -pt a) = 0 := by rw [← add_assoc, k, pt_add_neg]
  simpa [this] using e.2.add_left (x + -pt a)

theorem add_pt_ne (n : e ≠ ⊤) (a) : e.1 + pt a ≠ far := fun k => n <| Subtype.ext <| by simpa [add_assoc] using congr($k + -pt a)

end Idem
end Grand.Ball
