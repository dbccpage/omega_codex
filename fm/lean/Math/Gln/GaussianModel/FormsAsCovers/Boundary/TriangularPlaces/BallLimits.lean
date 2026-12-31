import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.BallPoints

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
variable {n : ℕ} {P : Type}

variable (n P) in
structure Run where
  c : P → Chain n
  whole (p) : Whole (c p)
  U : Ultrafilter P
  ρ : P → ℝ
  pos : ∀ᶠ p in U, 0 < ρ p

namespace Run
variable (R : Run n P) {u v a b s : P → ℝ} {x y : Fin n → 𝔸} {K O : Set (Fin n → 𝔸)} {r r' : ℚ} {C κ : ℝ}

abbrev mirror : Run n P := { R with c := fun p => (R.c p).mirror, whole := fun p => (R.whole p).mirror }

def Big (u : P → ℝ) : Prop := ∃ ε > 0, ∀ᶠ p in R.U, ε * R.ρ p ≤ u p

def Far (a b : P → ℝ) : Prop := R.Big fun p => bumpMass (R.c p) (b p) - bumpMass (R.c p) (a p)

def NegligiblePeriods (s : P → ℝ) : Prop := ∀ r ≠ 0, ¬R.Big fun p => period (R.c p) r (s p)

variable {R}

theorem Big.pos : R.Big u → ∀ᶠ p in R.U, 0 < u p | ⟨_, e, h⟩ => h.mp (R.pos.mono fun _ p => (mul_pos e p).trans_le)

theorem Big.of_le_mul : R.Big u → 0 < C → (∀ᶠ p in R.U, u p ≤ C * v p) → R.Big v
  | ⟨ε, e, h⟩, c, l => ⟨C⁻¹ * ε, by positivity, by filter_upwards [h, l] with p a b; rw [mul_assoc, inv_mul_le_iff₀ c]; exact a.trans b⟩

theorem Big.mono (h : R.Big u) (l : ∀ᶠ p in R.U, u p ≤ v p) : R.Big v := h.of_le_mul one_pos (by simpa using l)

theorem Big.of_le (h : R.Big u) (l : ∀ p, u p ≤ v p) : R.Big v := h.mono (.of_forall l)

theorem Big.const_mul (h : R.Big u) (c : 0 < C) : R.Big fun p => C * u p := h.of_le_mul (inv_pos.2 c) (by simp [c.ne'])

theorem Big.or : R.Big (fun p => u p + v p) → R.Big u ∨ R.Big v
  | ⟨ε, e, h⟩ => (Ultrafilter.eventually_or.1 (h.mono fun p l => show ε / 2 * R.ρ p ≤ u p ∨ ε / 2 * R.ρ p ≤ v p by grind)).imp
    (⟨_, half_pos e, ·⟩) (⟨_, half_pos e, ·⟩)

theorem Big.sub (h : R.Big u) (k : ¬R.Big v) : R.Big fun p => u p - v p := (Big.or (v := v) (h.of_le (by simp))).resolve_right k

theorem Big.lt (h : R.Big u) (k : ¬R.Big v) : ∀ᶠ p in R.U, v p < u p := (h.sub k).pos.mono fun _ => sub_pos.1

namespace Far

theorem lt (h : R.Far a b) : ∀ᶠ p in R.U, a p < b p := (Big.pos h).mono fun _ l => (strictMono_reparam _).lt_iff_lt.1 (sub_pos.1 l)

theorem le (h : R.Far a b) : a ≤ᶠ[R.U] b := h.lt.mono fun _ => le_of_lt

theorem trans_le (h : R.Far a b) (l : b ≤ᶠ[R.U] s) : R.Far a s := Big.mono h (l.mono fun _ l => by gcongr)

theorem of_le (h : R.Far b s) (l : a ≤ᶠ[R.U] b) : R.Far a s := Big.mono h (l.mono fun _ l => by gcongr)

protected theorem trans (h : R.Far a b) (k : R.Far b s) : R.Far a s := h.trans_le k.le

protected theorem mirror (h : R.Far a b) : R.mirror.Far (-b) (-a) := by
  obtain ⟨C, c, k⟩ := exists_mirror_le n
  refine Big.of_le_mul h c (h.le.mono fun p l => ?_)
  have := k (R.c p).mirror (-b p) (-a p)
  rw [neg_neg, neg_neg, abs_of_nonneg (sub_nonneg.2 (bumpMass_mono _ (neg_le_neg l)))] at this
  exact (le_abs_self _).trans this

theorem exists_between (h : R.Far a b) : ∃ s, R.Far a s ∧ R.Far s b := by
  choose s e using fun p => surjective_reparam (R.c p) ((bumpMass (R.c p) (a p) + bumpMass (R.c p) (b p)) / 2)
  exact ⟨s, by constructor <;> exact Big.of_le_mul h two_pos (.of_forall fun p => by linarith [e p])⟩

end Far

theorem Big.exists_far {φ} : R.Big (fun p => (R.c p).upto (b p) φ) → ∃ a, R.Far a b ∧ R.Big fun p => (R.c p).upto (a p) φ := fun ⟨ε, e, h⟩ => by
  obtain ⟨C, c, l⟩ := exists_lipschitz φ
  choose a k using fun p => surjective_reparam (R.c p) (bumpMass (R.c p) (b p) - ε / 2 / C * R.ρ p)
  refine ⟨a, ⟨ε / 2 / C, by positivity, by simp [k]⟩, ε / 2, by positivity, ?_⟩
  filter_upwards [h, R.pos] with p h _
  have := (le_abs_self _).trans (l (R.c p) (a p) (b p))
  rw [k, sub_sub_cancel, abs_of_pos (by positivity), ← mul_assoc, mul_div_cancel₀ _ c.ne'] at this
  linarith

theorem calm_of_forall_prime_not_big_period (h : ∀ q : ℕ, q.Prime → ¬R.Big fun p => period (R.c p) q (s p)) : R.NegligiblePeriods s := by
  let Q (r : ℚ) := r ≠ 0 → ¬R.Big fun p => period (R.c p) r (s p)
  have mul {r r'} (a : Q r) (b : Q r') : Q (r * r') := fun z k => by
    obtain ⟨z, z'⟩ := mul_ne_zero_iff.1 z
    obtain ⟨C, c, l⟩ := exists_period_scale n z'
    refine a z ((k.sub (b z')).of_le_mul c (.of_forall fun p => le_trans ?_ (l _ _ z)))
    rw [period, (R.c p).fwd.scale_mul z z', sub_le_iff_le_add]; exact abs_sub_le ..
  have inv {r} (a : Q r) : Q r⁻¹ := fun z k => by
    obtain ⟨C, c, l⟩ := exists_period_scale n z
    replace z : r ≠ 0 := by simpa using z
    exact a z (k.of_le_mul c (.of_forall fun p => le_trans (by rw [period, period, scale_inv _ z, abs_sub_comm]) (l _ _ z)))
  have neg : Q (-1) := fun _ k => by simpa [period, scale_neg_one] using k.pos.exists
  have nat (m : ℕ) : Q m := by
    induction m using induction_on_primes with
    | zero => simp [Q]
    | one => simpa using mul neg neg
    | prime_mul q m pp ih => exact Nat.cast_mul (α := ℚ) .. ▸ mul (fun _ => h q pp) ih
  intro r
  have int : Q r.num := by obtain ⟨m, e | e⟩ := r.num.eq_nat_or_neg <;> rw [e]; exacts [nat m, by simpa using mul neg (nat m)]
  have := mul int (inv (nat r.den))
  rwa [← div_eq_mul_inv, Rat.num_div_den] at this

protected theorem NegligiblePeriods.mirror (h : R.NegligiblePeriods s) : R.mirror.NegligiblePeriods (-s) := fun r z k => by
  obtain ⟨C, c, l⟩ := exists_mirror_le n
  refine h r⁻¹ (inv_ne_zero z) (Big.of_le_mul (R := R) k c (.of_forall fun p => ?_))
  rw [period, period, Pi.neg_apply, scale_mirror _ z, abs_sub_comm (bumpMass (R.c p) _)]; exact l ..

theorem NegligiblePeriods.lt (h : R.NegligiblePeriods a) (f : R.Far a b) (z : r ≠ 0) : ∀ᶠ p in R.U, (R.c p).fwd.scale r (a p) < b p :=
  (Big.lt f (h r z)).mono fun p l => (strictMono_reparam (R.c p)).lt_iff_lt.1 ((sub_lt_sub_iff_right _).1 ((le_abs_self _).trans_lt l))

variable (R) in
def Has (s : P → ℝ) (x : Fin n → 𝔸) : Prop := ∀ O ∈ 𝓝 x, ∃ r ≠ 0, ∀ᶠ p in R.U, ∃ u ∈ O, u ∈ points (R.c p) ((R.c p).fwd.scale r (s p))

variable (R) in
theorem exists_scale_ge (s : P → ℝ) (z : r ≠ 0) (z' : r' ≠ 0) :
    ∃ q ≠ 0, ∀ᶠ p in R.U, (R.c p).fwd.scale r (s p) ≤ (R.c p).fwd.scale q (s p) ∧ (R.c p).fwd.scale r' (s p) ≤ (R.c p).fwd.scale q (s p) :=
  (R.U.eventually_or.1 (.of_forall fun p => le_total ((R.c p).fwd.scale r (s p)) ((R.c p).fwd.scale r' (s p)))).elim
    (fun h => ⟨r', z', by simpa using h⟩) fun h => ⟨r, z, by simpa using h⟩

theorem Has.keeps (h : R.Has s x) (k : R.Has s y) (l : κ < 1) (o : O ∈ 𝓝 (x - y)) :
    ∃ r ≠ 0, ∀ᶠ p in R.U, ∃ u ∈ O, Keeps (R.c p) ((R.c p).fwd.scale r (s p)) κ u := by
  obtain ⟨W, w, V, v, add⟩ := mem_nhds_prod_iff.1 (continuous_add.tendsto' (0, x - y) _ (zero_add _) o)
  obtain ⟨X, mx, Y, my, sub⟩ := mem_nhds_prod_iff.1 (continuous_sub.tendsto (x, y) v)
  obtain ⟨r, z, h⟩ := h X mx
  obtain ⟨r', z', k⟩ := k Y my
  obtain ⟨q, q0, le⟩ := R.exists_scale_ge s z z'
  obtain ⟨d, d0, e⟩ := exists_sub w l
  obtain ⟨m, m0, le'⟩ := R.exists_scale_ge s q0 (mul_ne_zero d0 q0)
  refine ⟨m, m0, ?_⟩
  filter_upwards [h, k, le, le'] with p ⟨u, mu, a⟩ ⟨v, mv, b⟩ le le'
  obtain ⟨t, mt, k⟩ := e (R.whole p) (points_mono _ le.1 a) (points_mono _ le.2 b)
  exact ⟨t, by simpa using add (mk_mem_prod mt (sub (mk_mem_prod mu mv))), k.mono (max_le le'.1 ((R.c p).fwd.scale_mul d0 q0 _ ▸ le'.2)) le_rfl⟩

theorem has_zero : R.Has s 0 := fun _ o => ⟨1, one_ne_zero, .of_forall fun _ => ⟨0, mem_of_mem_nhds o, points_of_stab (zero_mem _)⟩⟩

theorem Has.sub (h : R.Has s x) (k : R.Has s y) : R.Has s (x - y) := fun _ => h.keeps k (by simp [Real.pi_pos])

variable (R) in
def ball (s : P → ℝ) : Submodule ℚ (Fin n → 𝔸) where
  carrier := {x | R.Has s x}
  zero_mem' := has_zero
  add_mem' h k := by simpa using Has.sub h (has_zero.sub k)
  smul_mem' q x h := by
    obtain rfl | z := eq_or_ne q 0
    · simpa using has_zero
    intro O o
    obtain ⟨r, z', h⟩ := h _ ((continuous_const_smul q).tendsto x o)
    exact ⟨q * r, mul_ne_zero z z', h.mono fun p ⟨u, m, k⟩ => ⟨_, m, (R.c p).fwd.scale_mul z z' _ ▸ Keeps.smul k z⟩⟩

theorem ball_mono (l : a ≤ᶠ[R.U] b) : R.ball a ≤ R.ball b := fun _ h O o => (h O o).imp fun r h =>
  ⟨h.1, h.2.mp (l.mono fun p l ⟨u, m, k⟩ => ⟨u, m, points_mono _ (((R.c p).fwd.scale r).monotone l) k⟩)⟩

theorem eventually_disjoint (k : IsCompact K) (d : Disjoint (R.ball s : Set _) K) : ∀ᶠ p in R.U, Disjoint (points (R.c p) (s p)) K := by
  refine k.induction_on (p := fun K => ∀ᶠ p in R.U, Disjoint (points (R.c p) (s p)) K) (by simp) (fun _ _ l h => h.mono fun _ => .mono_right l)
    (fun _ _ a b => (a.and b).mono fun _ => disjoint_union_right.2) fun x m => ?_
  by_contra no
  refine d.notMem_of_mem_right m fun O o => ⟨1, one_ne_zero, (Ultrafilter.eventually_not.2 fun h => no ⟨O, nhdsWithin_le_nhds o, h⟩).mono fun p h => ?_⟩
  simpa [and_comm] using not_disjoint_iff.1 h

theorem NegligiblePeriods.eventually_mem (h : R.NegligiblePeriods a) (f : R.Far a b) (m : x ∈ R.ball a) (o : O ∈ 𝓝 x) : ∀ᶠ p in R.U, ∃ u ∈ O, u ∈ points (R.c p) (b p) :=
  have ⟨_, z, k⟩ := m O o
  k.mp ((h.lt f z).mono fun _ l ⟨u, m, k⟩ => ⟨u, m, points_mono _ l.le k⟩)

theorem NegligiblePeriods.meets (h : R.NegligiblePeriods s) (k : IsCompact K) (b : R.Big fun p => ((R.c p).fwd.green (a p) (s p)).real K) : ∃ x ∈ R.ball s, x ∈ K := by
  refine not_disjoint_iff.1 fun d => ?_
  obtain ⟨C, c, l⟩ := exists_le_period k
  exact h 2 two_ne_zero (b.of_le_mul c ((eventually_disjoint k d).mono fun p d => l (R.whole p) d _))

theorem NegligiblePeriods.meets_of_upto {φ : Test (Fin n) ℝ} (h : R.NegligiblePeriods s) (k : IsCompact K) (z : φ 0 = 0) (m : ∀ x ∉ K, φ x ≤ 0)
    (b : R.Big fun p => (R.c p).upto (s p) φ) : ∃ x ∈ R.ball s, x ∈ K := by
  obtain ⟨M, M0, bound⟩ := (k.image φ.continuous).isBounded.exists_pos_norm_le
  have ex (p) (l : 0 < (R.c p).upto (s p) φ) := ((eventually_le_atBot (s p)).and (((R.c p).tendsto_upto_atBot z).eventually (ge_mem_nhds (half_pos l)))).exists
  choose! a le small using ex
  refine h.meets (a := a) k (b.of_le_mul (mul_pos two_pos M0) (b.pos.mono fun p l => ?_))
  have := integral_mono ((R.c p).fwd.integrable φ (a p) (s p)) ((integrableOn_const (C := M) k.measure_ne_top).integrable_indicator k.measurableSet)
    (le_indicator (fun x m => (le_abs_self _).trans (bound _ ⟨x, m, rfl⟩)) m)
  rw [← (R.c p).upto_sub (le p l), integral_indicator_const _ k.measurableSet, smul_eq_mul] at this
  linarith [small p l]

end Run
end FormsAsCovers.Boundary.Bars
