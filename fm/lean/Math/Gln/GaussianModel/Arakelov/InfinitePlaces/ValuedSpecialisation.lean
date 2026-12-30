import Gln.GaussianModel.QuaternionForms.Specialisation.Scale.Splitting
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Completion.Main
import Gln.GaussianModel.QuaternionForms.ValuedField.Splitting.Main

noncomputable section
namespace Arakelov.Arch
open QuaternionForms QuaternionForms.Special.Place GaussianFoundations.Laurent Filter Topology Set
variable {K k : Type} [CField K] [OpField k] {z : Special K k}

variable (z) in
structure Depths where
  r : ℝ → K → ℝ
  nonneg (s a) : 0 ≤ r s a
  le_norm (s a) : r s a ≤ ‖a‖
  mono (a) : Monotone (r · a)
  add (s a b) : r s (a + b) ≤ r s a + r s b
  mul (s t a b) : r (s + t) (a * b) ≤ r s a + r t b
  smul (g : Sym) (s a) : r s (g • a) = r s a
  finite {a} : a ∈ z.finite ↔ r 0 a ≤ 0
  vanishes {s a} : r s a ≤ 0 → 0 < s → z.Vanishes a
  pure (s) : ∃ u : Kˣ, r s u ≤ 0 ∧ r (-s) u⁻¹.1 ≤ 0
  smith (s a) : ∃ c, c * a * c = c ∧ r (-s) c ≤ 0 ∧ ‖a * c * a‖ = r s a ∧ ∀ t ≥ s, r t (a - a * c * a) + r s a ≤ r t a

namespace Depths
variable (D : Depths z) {a b : K} {s t : ℝ}

theorem peel (s a) : ∃ q, ‖q‖ = D.r s a ∧ ∀ t ≥ s, D.r t (a - q) + D.r s a ≤ D.r t a := (D.smith s a).elim fun _ h => ⟨_, h.2.2⟩
theorem mul_le {u} (h : D.r s a ≤ 0) (k : D.r t b ≤ 0) (l : u ≤ s + t := by linarith) : D.r u (a * b) ≤ 0 := (D.mono _ l).trans ((D.mul ..).trans (add_nonpos h k))
theorem le_add (s a b) : D.r s a ≤ D.r s (a - b) + D.r s b := by simpa using D.add s (a - b) b

def scale : z.Scale where
  Has s t a := IsUnit a ∧ D.r s a ≤ 0 ∧ D.r (-t) (Ring.inverse a) ≤ 0
  isUnit := And.left
  smul := by
    rintro s t _ g ⟨⟨u, rfl⟩, h, k⟩
    exact ⟨u.isUnit.map (MulSemiringAction.toRingHom _ K g), by rwa [D.smul], (congrArg _ (Ring.inverse_unit (u.map (MulSemiringAction.toRingHom _ K g).1))).trans_le (by simpa [D.smul] using k)⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨⟨u, rfl⟩, a, b⟩ ⟨⟨w, rfl⟩, c, d⟩ -
    exact ⟨(u * w).isUnit, D.mul_le a c, by rw [← Units.val_mul]; rw [Ring.inverse_unit] at *; exact D.mul_le d b⟩
  inverse := by rintro _ _ _ ⟨⟨u, rfl⟩, h⟩; simpa using h.symm
  exists_has {s _} l := (D.pure s).elim fun u h => ⟨s, s, u, le_rfl, l.le, by simpa⟩
  vanishes h := D.vanishes h.2.1

theorem le_val (h : D.r s a ≤ 0) : s ≤ D.scale.val a := D.scale.le_val_iff.2 fun _ _ _ k _ _ => D.finite.2 (D.mul_le h k.2.1)

theorem of_lt (h : s < D.scale.val a) : D.r s a ≤ 0 := by
  obtain ⟨⟨u, x, y⟩, t, l, h⟩ := And.intro (D.pure s) (EReal.exists_between_coe_real h)
  simpa using D.mul_le (u := s) (D.finite.1 (D.scale.vanishes_of_pos ((EReal.coe_pos.2 (sub_pos.2 (EReal.coe_lt_coe_iff.1 l))).trans_le (D.scale.le_val_mul h.le (D.le_val y) le_rfl))).1) x

theorem mem_tight : a ∈ D.scale.tight ↔ ∀ ε > 0, ∃ s, D.r s a ≤ ε := by
  rw [← SetLike.mem_coe, D.scale.coe_tight, Metric.mem_closure_iff]
  refine ⟨fun h ε p => ?_, fun h ε p => ?_⟩
  · obtain ⟨b, m, d⟩ := h ε p
    exact (EReal.exists_between_coe_real m).imp fun s l => by grw [D.le_add s a b, D.of_lt l.2, D.le_norm, ← dist_eq_norm, d, add_zero]
  obtain ⟨s, l⟩ := h _ (half_pos p)
  obtain ⟨q, e, k⟩ := D.peel s a
  exact ⟨a - q, (EReal.bot_lt_coe s).trans_le (D.le_val (by simpa using k s le_rfl)), by simp; linarith⟩

def rank (a : K) := ⨆ s, D.r s a

theorem tendsto (a) : Tendsto (D.r · a) atTop (𝓝 (D.rank a)) := tendsto_atTop_ciSup (D.mono a) ⟨_, forall_mem_range.2 (D.le_norm · a)⟩
theorem le_rank (s a) : D.r s a ≤ D.rank a := (D.mono a).ge_of_tendsto (D.tendsto a) s
theorem rank_le (a) : D.rank a ≤ ‖a‖ := ciSup_le (D.le_norm · a)
theorem rank_add (a b) : D.rank (a + b) ≤ D.rank a + D.rank b := ciSup_le fun s => by grw [D.add, D.le_rank, D.le_rank]
theorem rank_sub (a b) : D.rank a ≤ D.rank b + ‖a - b‖ := by grw [← D.rank_le, ← D.rank_add, add_sub_cancel]

theorem rank_mul (h : b ∈ D.scale.tight) (a) : D.rank (a * b) ≤ D.rank a ∧ D.rank (b * a) ≤ D.rank a := by
  constructor <;> refine ciSup_le fun s => le_of_forall_pos_le_add fun ε p => (D.mem_tight.1 h ε p).elim fun t l => ?_
  · grw [← sub_add_cancel s t, D.mul, l, D.le_rank]
  · grw [← add_sub_cancel t s, D.mul, l, D.le_rank, add_comm]

theorem exists_finite (a) : ∃ p, ‖p‖ ≤ D.rank a ∧ ∀ s, D.r s (a - p) ≤ 0 := by
  have c : Continuous D.rank := (LipschitzWith.of_le_add fun a b => dist_eq_norm a b ▸ D.rank_sub a b).continuous
  obtain ⟨p, m, max⟩ := Special.Place.exists_maximal (A := {p | ‖p‖ + D.rank (a - p) ≤ D.rank a}) (isClosed_le (by fun_prop) (by fun_prop)) ⟨0, by simp⟩
  rw [mem_ofPred_eq] at m
  refine ⟨p, by linarith [(D.nonneg 0 _).trans (D.le_rank _ (a - p))], fun s => ?_⟩
  obtain ⟨q, e, k⟩ := D.peel s (a - p)
  replace k := le_of_tendsto_of_tendsto ((D.tendsto _).add_const _) (D.tendsto _) (eventually_atTop.2 ⟨s, k⟩)
  have l := D.rank_sub a (a - (p + q)); have := norm_add_le p q
  rw [sub_sub] at k; rw [sub_sub_cancel] at l
  simp [← e, max q (by rw [mem_ofPred_eq]; linarith) (by linarith)]

theorem rank_idem (h : a ∈ D.scale.tight) (i : a * a = a) : D.rank a = ‖a‖ := by
  obtain ⟨p, l, k⟩ := D.exists_finite a
  obtain ⟨b, -, e, -⟩ := (D.vanishes (s := 1) (a := a * (a - p) * a) (by grw [D.le_rank, (D.rank_mul h _).1, (D.rank_mul h _).2]; exact ciSup_le k) one_pos).exists_inverse
  refine (D.rank_le a).antisymm (le_trans ?_ ((rank_mul_le_left _ (a * b)).trans ((rank_mul_le_right a p).trans l)))
  exact (congrArg _ (by simpa [mul_sub, sub_mul, ← mul_assoc, i] using congr(a * $e))).ge

theorem rank_const (h : a ∈ consts K) : D.rank a = ‖a‖ := by
  obtain ⟨b, m, e⟩ := CField.regular_const h
  refine (D.rank_le a).antisymm (le_trans ?_ (D.rank_mul (D.scale.tight.const_mem m) a).1)
  grw [D.rank_idem (D.scale.tight.const_mem (mul_mem h m)) (by rw [← mul_assoc, e]), ← rank_mul_le_left (a * b) a, e]

def const : Const K →+* D.scale.tight.Ty := Subring.inclusion D.scale.tight.const_le

theorem apart {a b : D.scale.tight.Ty} : a ⫫ b → (a : K) ⫫ (b : K) := .imp fun _ => .imp (·.of fun _ e => congr(($e : K))) (·.of fun _ e => congr(($e : K)))

theorem swaps (g : Sym) {T : Set _} (x : ℕ → D.scale.tight.Ty) (c : T.Countable) (f : ∀ s ∈ T, g s = s) : ∃ θ, IsUnit θ ∧ Lies Tᶜ (D.const θ) ∧ ∀ n, D.const θ * x n = g • x n * D.const θ :=
  have ⟨θ, m, u, l, e⟩ := CField.swaps_const g T (fun n => (x n : K)) c f; ⟨.mk θ m, Const.isUnit_coe.1 u, l.of fun _ e => by ext; exact e, fun n => Subtype.ext (e n)⟩

def preField : PreField D.scale.tight.Ty where
  rank a := D.rank a
  one := (D.rank_idem (one_mem _) (mul_one 1)).trans norm_one
  add_le _ _ := D.rank_add ..
  mul_le_left _ b := (D.rank_mul b.mem _).1
  mul_le_right a _ := (D.rank_mul a.mem _).2
  add {e f} a b c d := by
    rw [D.rank_idem e.mem (mod_cast a), D.rank_idem f.mem (mod_cast b), D.rank_idem (e + f).mem (by norm_cast; simp [mul_add, add_mul, *])]
    exact GaussianFoundations.Laurent.rank_add (R := K) congr(($a : K)) congr(($b : K)) congr(($c : K)) congr(($d : K))
  regular a ε p := by
    obtain ⟨s, l⟩ := ((D.tendsto a).eventually_const_lt (sub_lt_self _ p)).exists
    obtain ⟨c, q, m, -, k⟩ := D.smith s a
    exact ⟨.mk c (D.mem_tight.2 fun _ p => ⟨_, m.trans p.le⟩), Subtype.ext q, lt_of_add_lt_add_right (a := D.r s a) <|
      (le_of_tendsto_of_tendsto ((D.tendsto _).add_const _) (D.tendsto _) (eventually_atTop.2 ⟨s, k⟩)).trans_lt (by linarith)⟩
  lies := Nominal.lies
  commute h := Subtype.ext (D.apart h).commute
  tensor {e f} a b h := by
    replace a : (e * e : K) = e := mod_cast a; replace b : (f * f : K) = f := mod_cast b
    rw [D.rank_idem e.mem a, D.rank_idem f.mem b, D.rank_idem (e * f).mem (IsIdempotentElem.mul_of_commute (D.apart h).commute a b)]
    exact (D.apart h).rank_mul
  exists_fraction := have ⟨c, m, h⟩ := CField.fraction_const (E := K); ⟨D.const (.mk c m), by rwa [← D.rank_const m] at h⟩
  swaps g T x c f := have ⟨θ, u, l, e⟩ := D.swaps g x c f; ⟨_, u.map D.const, l, e⟩

def Field := D.preField.Completion
instance : OpField D.Field := D.preField.instOpFieldCompletion
def of : D.scale.tight.Ty →ᵣ D.Field := ⟨D.preField.of, D.preField.of_smul⟩
theorem norm_of (a) : ‖D.of a‖ = D.rank a := D.preField.rank_of a
theorem dist_of (a b) : dist (D.of a) (D.of b) ≤ dist (a : K) b := by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_of]; exact D.rank_le _

theorem exists_lift (a) : ∃ p, D.of p = D.of a ∧ ‖(p : K)‖ ≤ ‖D.of a‖ := have ⟨p, l, k⟩ := D.exists_finite a
  ⟨.mk p (by simpa using sub_mem a.mem (D.mem_tight.2 fun _ p => ⟨0, (k 0).trans p.le⟩)), .symm (D.preField.of_eq_of.2 ((D.preField.nonneg _).antisymm' (by exact ciSup_le k))), l.trans (D.norm_of a).ge⟩

theorem surjective : Function.Surjective D.of := fun x => by
  obtain ⟨y, t, m, -, l⟩ := controlled_sum_of_mem_closure (s := D.of.toAddMonoidHom.range) (D.preField.denseRange_of x) (b := ((1 / 2) ^ ·)) fun _ => by positivity
  choose p e k using fun n => (m n).elim fun a (e : D.of a = _) => e ▸ D.exists_lift a
  obtain ⟨a, s⟩ := Summable.of_norm_bounded_eventually_nat (f := fun n => (p n : K)) summable_geometric_two ((eventually_gt_atTop 0).mono fun n h => (k n).trans (l n h).le)
  have eq (n) : ∑ i ∈ .range n, (p i : K) = (∑ i ∈ .range n, p i :) := (map_sum D.scale.tight.subtype ..).symm
  refine ⟨.mk a (D.scale.isClosed_tight.mem_of_tendsto s (.of_forall fun _ => sum_mem fun n _ => (p n).mem)), tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_iff_dist_tendsto_zero.1 (s.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))))) t⟩
  simp only [← e, ← map_sum, eq, Function.comp]; exact D.dist_of ..

def ofConst : Const K →ₒ D.Field := ⟨D.of.toRingHom.comp D.const, fun g c => D.preField.of_smul g (D.const c), fun c => (D.norm_of _).trans (D.rank_const c.mem)⟩

instance : CField D.Field where
  const := D.ofConst.range
  isClosed_const := D.ofConst.isometry.isClosedEmbedding.isClosed_range
  smul_const g := by rintro _ ⟨c, rfl⟩; exact ⟨g • c, D.ofConst.map_smul' ..⟩
  regular_const := by rintro _ ⟨c, rfl⟩; obtain ⟨d, e⟩ := OpField.regular c; exact ⟨_, ⟨d, rfl⟩, by rw [← map_mul, ← map_mul, e]⟩
  fraction_const := have ⟨c, h⟩ := OpField.exists_fraction (R := Const K); ⟨D.ofConst c, ⟨c, rfl⟩, by simpa only [norm_map] using h⟩
  swaps_const g T x c f := by
    obtain ⟨x, rfl⟩ := D.surjective.comp_left x
    obtain ⟨θ, u, l, e⟩ := D.swaps g x c f
    exact ⟨D.of (D.const θ), ⟨θ, rfl⟩, (u.map _).map _, l.of fun g e => (D.of.map_smul' ..).symm.trans (congrArg _ e), fun n => by simpa using congrArg D.of (e n)⟩

def val (x : D.Field) := D.scale.val (D.surjective x).choose

theorem val_of (a) : D.val (D.of a) = D.scale.val a :=
  have k {a b} (e : D.of a = D.of b) : D.scale.val b ≤ D.scale.val a := Special.Place.le_of_reals fun s l => D.le_val <| by
    grw [D.le_add s _ b, D.of_lt l, D.le_rank, add_zero]; exact (D.preField.of_eq_of.1 e).le
  (k (D.surjective _).choose_spec.symm).antisymm (k (D.surjective _).choose_spec)

theorem tight_of_le (h : s ≤ D.scale.val a) : ∃ b : D.scale.tight.Ty, b = a := ⟨.mk a (D.scale.coe_tight.ge (subset_closure ((EReal.bot_lt_coe s).trans_le h))), rfl⟩

theorem exists_unit (u : Kˣ) (h : s ≤ D.scale.val u) (k : t ≤ D.scale.val u⁻¹.1) : ∃ w : D.scale.tight.Tyˣ, w.1 = u.1 ∧ w⁻¹.1 = u⁻¹.1 :=
  have ⟨⟨a, x⟩, b, y⟩ := And.intro (D.tight_of_le h) (D.tight_of_le k); ⟨⟨a, b, by ext; simp [x, y], by ext; simp [x, y]⟩, x, y⟩

theorem mem_closure {e : EReal} {a : D.scale.tight.Ty} (h : (a : K) ∈ closure {c | e < D.scale.val c}) : D.of a ∈ closure {c | e < D.val c} := Metric.mem_closure_iff.2 fun ε p =>
  have ⟨b, l, d⟩ := Metric.mem_closure_iff.1 h ε p
  ⟨D.of (.mk b (D.scale.coe_tight.ge (subset_closure (bot_lt_of_lt (α := EReal) l)))), lt_of_lt_of_eq l (D.val_of (.mk b _)).symm, (D.dist_of ..).trans_lt d⟩

instance : VField D.Field where
  v := D.val
  isValuation := {
    zero := by rw [← map_zero D.of, val_of]; exact D.scale.val_zero
    const := by rintro _ ⟨c, rfl⟩ n; exact (D.val_of _).trans (D.scale.val_const c.mem fun z => n (by rw [show c = 0 from Const.ext z, map_zero]))
    add := D.surjective.forall₂.2 fun _ _ => by simpa only [← map_add, val_of] using! D.scale.val_add ..
    mul := D.surjective.forall₂.2 fun _ _ => by simpa only [← map_mul, val_of] using! D.scale.val_mul ..
    dense := D.surjective.forall.2 fun a => D.mem_closure (D.scale.coe_tight.le a.mem)
    small {ε} p := by
      obtain ⟨u, h, k⟩ := D.pure (ε / 2)
      obtain ⟨w, x, y⟩ := D.exists_unit u (D.le_val h) (D.le_val k)
      exact ⟨w.map D.of, (EReal.coe_pos.2 (half_pos p)).trans_le ((x ▸ D.le_val h).trans (D.val_of _).ge), (EReal.coe_lt_coe (by linarith)).trans_le ((y ▸ D.le_val k).trans (D.val_of _).ge)⟩
    split := D.surjective.forall.2 fun a s => by
      obtain ⟨b, q, m, n, l, c⟩ := D.scale.exists_split a s
      obtain ⟨e, i, r⟩ := exists_const_idem (Const K) b
      obtain ⟨g, m₁, m₂, A⟩ := exists_conj z.entire_le m (by rw [← mul_assoc, assoc' q]) i (r.trans (rank_quasi_mul q).symm)
      obtain ⟨k, n₁, n₂, B⟩ := exists_conj z.entire_le n (by rw [← mul_assoc, q]) i (r.trans (rank_mul_quasi q).symm)
      have d : g * ((a : K) - (a : K) * b * (a : K)) * k⁻¹.1 ∈ closure {c | s < D.scale.val c} := map_mem_closure (f := (g.1 * · * k⁻¹.1)) (by fun_prop) c fun c h =>
        lt_of_lt_of_le (α := EReal) h ((D.scale.le_val_left m₁ c).trans (D.scale.le_val_right n₂ _))
      obtain ⟨b', rfl⟩ := D.tight_of_le l
      obtain ⟨G, g₁, g₂⟩ := D.exists_unit (s := 0) (t := 0) g (D.scale.val_nonneg m₁) (D.scale.val_nonneg m₂)
      obtain ⟨H, k₁, k₂⟩ := D.exists_unit (s := 0) (t := 0) k (D.scale.val_nonneg n₁) (D.scale.val_nonneg n₂)
      have eq : (D.const e : K) = e := rfl
      refine ⟨G.map D.of, H⁻¹.map D.of, ?_, ?_, ?_, ?_, D.of (D.const e), ⟨e, rfl⟩, ?_, D.of (G * (a * b' * a) * H⁻¹.1), D.of (G * (a - a * b' * a) * H⁻¹.1), D.of (H * b' * G⁻¹.1), ?_, ?_, ?_, ?_, ?_, ?_,
        D.mem_closure (by simpa [g₁, k₂] using d)⟩ <;> try simp only [← map_inv, inv_inv, Units.coe_map, MonoidHom.coe_coe, ← map_mul D.of, ← map_add, val_of]
      iterate 4 exact D.scale.val_nonneg (by simpa only [g₁, g₂, k₁, k₂])
      · rw [← map_mul, i]
      · congr 1; noncomm_ring
      iterate 2 · (try simp only [← map_one D.of, ← map_sub, ← map_mul]); refine congrArg _ ?_; ext; push_cast [eq, g₁, k₂]; nth_rw 1 [← A]; simp [← B, ← mul_assoc, assoc' q, mul_sub, sub_mul]
      · refine congrArg _ ?_; ext; simp [eq, g₁, g₂, k₁, k₂, ← A, ← mul_assoc, assoc' q]
      · simpa [k₁, g₂] using l.trans ((D.scale.le_val_left n₁ _).trans (D.scale.le_val_right m₂ _))
      · simpa [g₁, k₂] using closure_minimal (ofPred_subset_ofPred.2 fun _ => le_of_lt) (D.scale.isClosed_le_val s) d }

theorem exists_field : ∃ (E : Type) (_ : VField E) (_ : VComplete E) (φ : D.scale.tight.Ty →ᵣ E), ∀ (a : D.scale.tight.Ty) s, D.r s a ≤ rks s (φ a) ∧ ∀ t > s, rks s (φ a) ≤ D.r t a := by
  refine ⟨Completed D.Field, _, inferInstance, ⟨(Completed.of _).toRingHom.comp D.of.toRingHom, by simp⟩, fun a s => ?_⟩
  erw [(Completed.of D.Field).rks_map (a := D.of a)]
  refine ⟨Valued.Basic.le_rks (D.surjective.forall.2 fun b l => ?_), fun t l => ?_⟩
  · grw [D.le_add s _ b, D.of_lt (l.trans_eq (D.val_of b)), D.le_rank, ← map_sub, norm_of]; simp
  obtain ⟨q, e, k⟩ := D.peel t a
  replace k := D.le_val (add_le_iff_nonpos_left.1 (k t le_rfl))
  obtain ⟨b, h⟩ := D.tight_of_le k
  grw [rks_le (b := D.of b) ((EReal.coe_lt_coe l).trans_le ((h ▸ k).trans (D.val_of b).ge)), ← dist_eq_norm, D.dist_of]; simp [h, e]

end Depths
end Arakelov.Arch
