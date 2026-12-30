import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Mean

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {I : Type} {𝒰 : Ultrafilter I} {K V X Z : I → Sys Ω} {κ : I → ℝ} {a d u v γ η ρ : ℝ}

variable (k 𝒰) in
def Expands (X V : I → Sys Ω) (κ : I → ℝ) (ρ : ℝ) : Prop := ∀ K, IsPart k 𝒰 K X → ∀ v, HasFewFunctionsInMean k 𝒰 (K * V) κ v → ∀ u > 0, ρ * hullIn k 𝒰 K κ u ≤ v

theorem rank_mul_sub_le {K X V : Sys Ω} (s : K.IsSub k X) (x : X.Over k ⊤) (v : V.Over k ⊤) (z : 0 ≤ a) (l : a ≤ u) :
    K.rank * ((K * V).hull k u - (K * V).hull k a) ≤ X.rank * ((X * V).hull k u - (X * V).hull k a) := by
  simp only [mul_sub, Sys.rank_mul_hull_mul s.source v, Sys.rank_mul_hull_mul x.source v, z, z.trans l, ← sub_div]
  exact div_le_div_of_nonneg_right ((s.mul_right v.source).unnormalisedHull_sub_le (x.mul v).source z l) v.pos.le

namespace Expands
variable (e : Expands k 𝒰 X V κ ρ) (x : Systems k 𝒰 X) (y : Systems k 𝒰 V) (p : ∀ n, 0 < κ n)
include e x y p

theorem mul_left (r : k.Rich) (z : Systems k 𝒰 Z) : Expands k 𝒰 X (Z * V) κ ρ := fun K s v f =>
  have := s.systems x
  e K s v (f.under ((Under.mul_self r y z).mul_left this) p)

omit [Complete Ω] in
theorem eventually (s : ∀ᶠ n in 𝒰, (K n).IsSub k (X n)) (r0 : 0 < ρ) (u0 : 0 < u) (η0 : 0 < η) : ∀ᶠ L in atTop, ∀ᶠ n in 𝒰,
    ρ * (K n).raw k (u * κ n) ≤ (K n).rank * (K n * V n).hull k (L * κ n) + η * κ n * (X n).rank := by
  by_cases big : ∀ᶠ n in 𝒰, η / (ρ * u) * (X n).rank ≤ (K n).rank
  · have part : IsPart k 𝒰 K X := ⟨_, by positivity, s.and big⟩
    have o := part.systems x
    obtain ⟨L, z, l⟩ : ∃ L ≥ 0, ρ * hullIn k 𝒰 K κ u - η < hullIn k 𝒰 (K * V) κ L := by
      by_contra! h; linarith [e K part _ h u u0]
    filter_upwards [eventually_ge_atTop L] with L' le
    filter_upwards [s, o, (((tendsto_hullIn o p u0.le).const_mul ρ).sub_const η).eventually_lt (tendsto_hullIn (o.mul y) p z) l] with n s o h
    have := p n
    have := o.pos
    rw [lt_div_iff₀ (p n), sub_mul, mul_assoc, div_mul_cancel₀ _ (p n).ne', Pi.mul_apply] at h
    rw [o.raw_eq_rank_mul_hull]
    linear_combination (K n).rank * h.le + η * κ n * s.rank_le +
      (K n).rank * (K n * V n).hull_mono (k := k) (mul_nonneg z (p n).le) (mul_le_mul_of_nonneg_right le (p n).le)
  · filter_upwards [eventually_ge_atTop 0] with L z
    filter_upwards [s, Ultrafilter.eventually_not.2 big] with n s h
    have := p n
    grw [Sys.raw_le_mul_rank s.source (by positivity), ← mul_nonneg (K n).rank_nonneg ((K n * V n).hull_nonneg (k := k) (Λ := L * κ n) (by positivity)), (not_le.1 h).le]
    exact le_of_eq (by field_simp; ring)

theorem excess_le (f : HasFewFunctionsInMean k 𝒰 (X * V) κ v) (r0 : 0 < ρ) (u0 : 0 < u) (a0 : 0 ≤ a) :
    ρ * (hullIn k 𝒰 X κ u - hullIn k 𝒰 X κ a) ≤ v - hullIn k 𝒰 (X * V) κ (ρ * a) := le_of_forall_pos_le_add fun η η0 => by
  obtain ⟨K, m⟩ := Filter.skolem.1 (x.mono fun n x => Sys.exists_minimiser x.source (mul_nonneg a0 (p n).le))
  obtain ⟨L, h, l⟩ := ((e.eventually x y p (m.mono fun _ h => h.1) r0 u0 η0).and (eventually_ge_atTop (ρ * a))).exists
  have z := mul_nonneg r0.le a0
  grw [← f L (z.trans l)]
  refine le_of_tendsto_of_tendsto (((tendsto_hullIn x p u0.le).sub (tendsto_hullIn x p a0)).const_mul ρ)
    (((tendsto_hullIn (x.mul y) p (z.trans l)).sub (tendsto_hullIn (x.mul y) p z)).add_const η) ?_
  filter_upwards [x, y, m, h] with n x y ⟨s, eq, _⟩ h
  have := p n
  have b := rank_mul_sub_le s x y (mul_nonneg z this.le) (mul_le_mul_of_nonneg_right l this.le)
  have c := s.unnormalizedHull_le_add (mul_pos u0 this).le
  rw [x.raw_eq_rank_mul_hull] at c eq
  simp only [Pi.mul_apply, ← sub_div, ← mul_div_assoc]
  rw [div_add' _ _ _ this.ne', div_le_div_iff_of_pos_right this]
  refine le_of_mul_le_mul_left ?_ x.pos
  linear_combination h + b + ρ * c - ρ * eq +
    mul_le_mul_of_nonneg_left (Sys.hull_le (Sys.source_mem_mul s.source y.source) (mul_nonneg z this.le)) (K n).rank_nonneg

end Expands

theorem layer_bounds {N A K K' : Ω.Sub Unit} {V : Sys Ω} {c L : ℝ} (i : IsMinimiser k a N A K) (i' : IsMinimiser k c N A K') (le : K' ≤ K) (x : (sys N A).Over k ⊤)
    (y : V.Over k ⊤) (r0 : 0 < ρ) (u0 : 0 ≤ u) (l : ρ * a ≤ L) (h : ρ * rawHull k u K A ≤ exc K A * (sys K A * V).hull k L + η)
    (h' : ρ * rawHull k u K' A ≤ exc K' A * (sys K' A * V).hull k L + η)
    (e : exc N A * ((sys N A * V).hull k L - (sys N A * V).hull k (ρ * a)) ≤ ρ * (rawHull k u N A - rawHull k a N A) + η) :
    exc K (A ⊔ K') * (ρ * a - (sys K (A ⊔ K') * V).hull k (ρ * a)) ≤ 2 * η ∧ exc K (A ⊔ K') * ((sys K (A ⊔ K') * V).hull k L - ρ * c) ≤ 2 * η := by
  have z := mul_nonneg r0.le i.nonneg
  have b := rank_mul_sub_le (Sys.isSub_sys i.mem i.le A) x y z l
  have top {a K} (i : IsMinimiser k a N A K) : rawHull k u N A - rawHull k a N A + a * exc K A ≤ rawHull k u K A := by
    have := (Sys.isSub_sys i.mem i.le A).unnormalizedHull_le_add u0
    simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.size_sys] at this
    linarith [excess_of_ge₂ i.le ▸ i.eq]
  simp only [Sys.rank_sys] at b
  constructor
  · linear_combination Sys.deficit_mul_quot (A' := A ⊔ K') i.mem y z le_sup_left + b + e + h + ρ * top i
  · linear_combination Sys.hull_mul_add_quot i'.mem i.mem y (z.trans l) le A + b + e + h' + ρ * top i' + ρ * i.tangent i'.nonneg - ρ * c * Hulls.exc_sup_eq_sub_of_le le A +
      mul_le_mul_of_nonneg_left (Sys.hull_le (X := sys K A * V) (Sys.source_mem_mul (by simpa using i.mem) y.source) z) (exc_nonneg K A)

theorem exists_layer (r : k.Rich) (x : Systems k 𝒰 X) (p : ∀ n, 0 < κ n) (a0 : 0 < a) (d0 : 0 < d) (γ0 : 0 < γ)
    (bend : γ * d < 2 * hullIn k 𝒰 X κ (a + d) - hullIn k 𝒰 X κ a - hullIn k 𝒰 X κ (a + 2 * d)) :
    ∃ T, Systems k 𝒰 T ∧ (∀ᶠ n in 𝒰, HasPiece k γ (X n) (T n)) ∧ ∀ {V ρ η u v}, Systems k 𝒰 V → 0 < ρ → 0 < η → 0 < u → Expands k 𝒰 X V κ ρ →
      HasFewFunctionsInMean k 𝒰 (X * V) κ v → v - hullIn k 𝒰 (X * V) κ (ρ * a) < ρ * (hullIn k 𝒰 X κ u - hullIn k 𝒰 X κ a) + γ * η →
        ρ * a - 2 * η ≤ hullIn k 𝒰 (T * V) κ (ρ * a) ∧ HasFewFunctionsInMean k 𝒰 (T * V) κ (ρ * (a + 2 * d) + 2 * η) := by
  obtain ⟨N, A, rfl⟩ : ∃ N A : I → Ω.Sub Unit, X = fun n => sys (N n) (A n) := ⟨_, _, funext fun n => (X n).sys_source.symm⟩
  have mini {a} (z : 0 < a) := Filter.skolem.1 (x.mono fun n x => Exists.intro _ (isMinimiser (Sys.over_sys.1 x).1 (mul_pos z (p n)).le (A n)))
  obtain ⟨K, i⟩ := mini a0
  obtain ⟨K', i'⟩ := mini (a := a + 2 * d) (by positivity)
  have le : ∀ᶠ n in 𝒰, K' n ≤ K n := (i.and i').mono fun n h => h.1.le_of_lt h.2 (by nlinarith [p n]) le_rfl le_rfl
  have share : ∀ᶠ n in 𝒰, γ * exc (N n) (A n) ≤ exc (K n) (A n ⊔ K' n) := by
    filter_upwards [x, i, i', le, ((((tendsto_hullIn x p (by positivity)).const_mul 2).sub (tendsto_hullIn x p a0.le)).sub
      (tendsto_hullIn x p (by positivity))).eventually_const_le bend] with n x i i' le h
    have := p n
    simp only [Sys.hull_sys, ← mul_div_assoc, ← sub_div, le_div_iff₀ this, le_div_iff₀ (Sys.over_sys.1 x).2.2] at h
    rw [Hulls.exc_sup_eq_sub_of_le le]
    refine le_of_mul_le_mul_left ?_ (mul_pos d0 this)
    linear_combination h + i.tangent (Λ' := (a + d) * κ n) (by positivity) +
      i'.tangent (Λ' := (a + d) * κ n) (by positivity)
  have o : Systems k 𝒰 fun n => sys (K n) (A n ⊔ K' n) := by
    filter_upwards [x, i, share] with n x i h using Sys.over_sys.2 ⟨i.mem, trivial, (mul_pos γ0 (Sys.over_sys.1 x).2.2).trans_le h⟩
  refine ⟨_, o, ?_, fun {V ρ η u v} y r0 η0 u0 e f lt => ?_⟩
  · filter_upwards [x, i, i', le, share, o] with n x i i' le h o
    have pos := (Sys.over_sys.1 x).2.2
    have q : 0 < exc (K n) (A n) := by linarith [(Sys.over_sys.1 o).2.2, Hulls.exc_sup_eq_sub_of_le le (A n), exc_nonneg (K' n) (A n)]
    refine ((HasPiece.of_le r x i.mem i.le).1.trans (HasPiece.of_le r (Sys.over_sys.2 ⟨i.mem, trivial, q⟩) i'.mem le).2 (by positivity)).mono r o ?_
    field_simp; linarith
  have z := (mul_pos r0 a0).le
  have key : ∀ᶠ L in atTop, ∀ᶠ n in 𝒰, (ρ * a - 2 * η) * κ n ≤ (sys (K n) (A n ⊔ K' n) * V n).hull k (ρ * a * κ n) ∧
      (sys (K n) (A n ⊔ K' n) * V n).hull k (L * κ n) ≤ (ρ * (a + 2 * d) + 2 * η) * κ n := by
    filter_upwards [e.eventually x y p (i.mono fun n i => Sys.isSub_sys i.mem i.le (A n)) r0 u0 (mul_pos γ0 η0),
      e.eventually x y p (i'.mono fun n i => Sys.isSub_sys i.mem i.le (A n)) r0 u0 (mul_pos γ0 η0), eventually_ge_atTop (ρ * a)] with L h h' l
    filter_upwards [x, y, i, i', le, share, o, h, h', ((tendsto_hullIn (x.mul y) p (z.trans l)).sub (tendsto_hullIn (x.mul y) p z)).eventually_lt
      ((((tendsto_hullIn x p u0.le).sub (tendsto_hullIn x p a0.le)).const_mul ρ).add_const (γ * η)) (by linarith [f L (z.trans l)])] with n x y i i' le share o h h' t
    have := p n
    have pos := (Sys.over_sys.1 x).2.2
    simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys] at h h'
    obtain ⟨lo, hi⟩ := layer_bounds i i' le x y r0 (by positivity) (by rw [← mul_assoc]; gcongr) h h' <| by
      convert mul_le_mul_of_nonneg_left t.le (mul_pos pos this).le using 1 <;> simp only [Pi.mul_apply, Sys.hull_sys, mul_assoc] <;> field_simp
    rw [mul_assoc]
    constructor <;> refine le_of_mul_le_mul_left ?_ (Sys.over_sys.1 o).2.2
    · linear_combination lo + 2 * η * κ n * share
    · linear_combination hi + 2 * η * κ n * share
  refine ⟨key.exists.elim fun _ h => le_hullIn_of_eventually (o.mul y) p z (h.mono fun _ h => h.1), fun Λ l => ?_⟩
  obtain ⟨L, h, big⟩ := (key.and (eventually_ge_atTop Λ)).exists
  exact (hullIn_mono (o.mul y) p l big).trans (hullIn_le_of_eventually (o.mul y) p (le_trans l big) (h.mono fun _ h => h.2))

end FormsAsCovers.Powers
