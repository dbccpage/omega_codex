import Gln.GaussianModel.AllRanks.CountingFunctions.Hull
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Filter Topology MeasureTheory Set Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {X M : Sys Ω} {N A A' : Ω.Sub Unit} {a b c Λ ε : ℝ}

namespace Entropy

def above (k : SubField Ω) (X : Sys Ω) (a : ℝ) : ℝ := (∫ u in Ioi a, X.hull k u / u ^ 2) + log a

omit [Complete Ω] in
theorem intervalIntegrable (p : 0 < a) (l : a ≤ b) : IntervalIntegrable (fun u => X.hull k u / u ^ 2) volume a b := by
  refine AntitoneOn.intervalIntegrable fun u m v _ le => ?_
  rw [uIcc_of_le l] at m
  have q := p.trans_le m.1
  simp only [sq, ← div_div]
  exact div_le_div₀ (div_nonneg (Sys.hull_nonneg q.le) q.le) (hull_div_anti q le) q le

variable (x : X.Over k ⊤)
include x

theorem integrableOn (p : 0 < a) : IntegrableOn (fun u => X.hull k u / u ^ 2) (Ioi a) := by
  have i := (Varieties.Printed.Counting.eq_14_3 x).1
  obtain l | l := le_total a 1
  · rw [← Ioc_union_Ioi_eq_Ioi l]; exact (intervalIntegrable p l).1.union i
  · exact i.mono_set (Ioi_subset_Ioi l)

theorem above_sub (p : 0 < a) (l : a ≤ b) : above k X a = above k X b + (∫ u in a..b, X.hull k u / u ^ 2) - log (b / a) := by
  rw [above, above, ← intervalIntegral.integral_interval_add_Ioi (integrableOn x p) (integrableOn x (p.trans_le l)), log_div (p.trans_le l).ne' p.ne']
  ring

theorem above_eq (p : 0 < a) (l : a ≤ 1) : above k X a = ent k X + 1 := by
  rw [above_sub x p l, (Varieties.Printed.Counting.eq_14_3 x).2, above, intervalIntegral.integral_congr (g := fun u => u⁻¹), integral_inv_of_pos p one_pos]
  · simp
  · intro u m
    rw [uIcc_of_le l] at m
    have := p.trans_le m.1
    simp only [x.hull_of_le_one this.le m.2]; field_simp

theorem above_le (p : 0 < a) (l : a ≤ b) : above k X b ≤ above k X a + (1 - X.hull k b / b) * log (b / a) := by
  have : ∫ u in a..b, X.hull k b / b * u⁻¹ ≤ ∫ u in a..b, X.hull k u / u ^ 2 := by
    refine intervalIntegral.integral_mono_on l (.const_mul ?_ _) (intervalIntegrable p l) fun u m => ?_
    · exact intervalIntegral.intervalIntegrable_inv (fun u m => by rw [uIcc_of_le l] at m; exact (p.trans_le m.1).ne') continuousOn_id
    · have q := p.trans_le m.1
      rw [sq, ← div_div, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (hull_div_anti q m.2) q.le
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos p (p.trans_le l)] at this
  linarith [above_sub x p l]

theorem integral_scaled (p : 0 ≤ c) (l : c ≤ 1) : IntegrableOn (fun u => X.hull k (c * u) / u ^ 2) (Ioi 1) ∧
    ∫ u in Ioi 1, X.hull k (c * u) / u ^ 2 = c * (ent k X + 1) + negMulLog c := by
  obtain rfl | p := p.eq_or_lt
  · simp
  have e (u : ℝ) : X.hull k (c * u) / u ^ 2 = c ^ 2 * (X.hull k (c * u) / (c * u) ^ 2) := by field_simp
  simp only [e]
  refine ⟨((integrableOn_Ioi_comp_mul_left_iff (fun u => X.hull k u / u ^ 2) 1 p).2 (integrableOn x (by positivity))).const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun u => X.hull k u / u ^ 2) 1 p, ← above_eq x p l, above, mul_one, smul_eq_mul, negMulLog]
  generalize (∫ u in Ioi c, X.hull k u / u ^ 2) = y
  field_simp; ring

end Entropy

open Entropy

theorem log_le_ent {ν q : ℝ} (x : X.Over k ⊤) (p : 0 < ν) (q1 : 1 < q) (h : ∀ j : ℕ, 1 - (2 ^ (j + 1))⁻¹ ≤ X.hull k (ν / q ^ j) / (ν / q ^ j))
    (l : 0 < Λ) : log ν + X.hull k Λ / Λ * log (Λ / ν) ≤ ent k X + 1 + log q := by
  have q0 : 0 < q := by linarith
  have lq := log_pos q1
  have a (j : ℕ) : above k X ν ≤ above k X (ν / q ^ j) + (1 - (2 ^ j)⁻¹) * log q := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := above_le x (a := ν / q ^ (j + 1)) (b := ν / q ^ j) (by positivity) (by gcongr; exacts [q1.le, by omega])
      rw [show ν / q ^ j / (ν / q ^ (j + 1)) = q by field_simp; ring] at this
      linear_combination ih + this + log q * h j
  obtain ⟨j, big⟩ := pow_unbounded_of_one_lt ν q1
  have b : above k X ν ≤ ent k X + 1 + log q := by
    have := a j
    rw [above_eq x (a := ν / q ^ j) (by positivity) ((div_le_one (by positivity)).2 big.le)] at this
    linarith [show 0 ≤ ((2 : ℝ) ^ j)⁻¹ * log q by positivity]
  have c {a} (p : 0 < a) : log a ≤ above k X a := le_add_of_nonneg_left <|
    setIntegral_nonneg measurableSet_Ioi fun u m => div_nonneg (Sys.hull_nonneg (p.trans m).le) (sq_nonneg _)
  obtain le | le := le_total ν Λ
  · linarith [above_le x p le, c l, log_div l.ne' p.ne']
  · linarith [c p, mul_nonpos_of_nonneg_of_nonpos (div_nonneg (X.hull_nonneg (k := k) l.le) l.le) (log_nonpos (div_pos l p).le ((div_le_one p).2 le))]

theorem excess_top_eq_one_sub_rk (A : Ω.Sub Unit) : exc ⊤ A = 1 - rk A := by simp [exc]

omit [Complete Ω] in
theorem over_top : (sys ⊤ A).Over k ⊤ ↔ A ≠ ⊤ := by
  simp [show k (⊤ : Ω.Sub Unit) from k.top, (exc_nonneg ⊤ A).lt_iff_ne']

theorem hull_kernel (m : M.Over k ⊤) (le : A ≤ A') (l : 0 ≤ Λ) :
    (1 - rk A) * (sys ⊤ A * M).hull k Λ - (1 - rk A') * (sys ⊤ A' * M).hull k Λ ∈
      Icc (M.hull k Λ - M.hull k ((1 - (rk A' - rk A)) * Λ)) (M.hull k ((rk A' - rk A) * Λ)) := by
  rw [← excess_top_eq_one_sub_rk A, ← excess_top_eq_one_sub_rk A', Sys.excess_mul_hull_mul k.top m l, Sys.excess_mul_hull_mul k.top m l]
  simp only [Sys.hull_eq_div, ← sub_div, mem_Icc, div_le_div_iff_of_pos_right m.pos]
  obtain ⟨P, B, S, a, a', -, -, p, b, rfl⟩ := M.exists_apart₄ A A' A A'
  have kp := (Sys.over_sys.1 m).1
  simp only [sys_mul (On S).top a p b, sys_mul (On S).top a' p b, Sys.raw_sys_eq_unnormalisedHull, top_inf_eq]
  have share {t} (z : 0 ≤ t) : ∃ K, IsMinimiser k t P B K ∧ ∀ A, On S A → exc K (A ⊔ B) = (1 - rk A) * exc K B :=
    ⟨_, isMinimiser kp z B, fun A a => by rw [← excess_top_eq_one_sub_rk, ← excess_inf_sup_of_on_compl₂ (On S).top a (on_minimiser z p b) b, top_inf_eq]⟩
  have le' : A ⊔ B ≤ A' ⊔ B := sup_le_sup_right le B
  constructor
  · obtain ⟨J, j, e⟩ := share (t := (1 - (rk A' - rk A)) * Λ) (mul_nonneg (by linarith [rk_le_one A', rk_nonneg A]) l)
    obtain ⟨K, i⟩ : ∃ K, IsMinimiser k Λ P (A ⊔ B) K := ⟨_, isMinimiser kp l _⟩
    have h₁ := excess_submodular₄ P K P J
    have h₂ := excess_submodular₄ K (A ⊔ B) J (A' ⊔ B)
    have h₃ := excess_submodular₄ (K ⊓ J) (A ⊔ B) J B
    rw [sup_idem, inf_idem] at h₁
    rw [sup_eq_right.2 le', inf_eq_left.2 le', e A' a'] at h₂
    rw [sup_eq_right.2 inf_le_right, inf_eq_left.2 (inf_le_right (a := K)), sup_eq_left.2 (le_sup_right (a := A)), inf_eq_right.2 (le_sup_right (a := A)), e A a] at h₃
    linear_combination rawHull_le (N := P) (A := A' ⊔ B) l (k.sup i.mem j.mem) + rawHull_le (N := P) (A := B) l (k.inf i.mem j.mem) +
      h₁ + Λ * h₂ + Λ * h₃ - i.eq - j.eq
  · obtain ⟨J, j, e⟩ := share (t := (rk A' - rk A) * Λ) (mul_nonneg (sub_nonneg.2 (rk_mono le)) l)
    obtain ⟨K, i⟩ : ∃ K, IsMinimiser k Λ P (A' ⊔ B) K := ⟨_, isMinimiser kp l _⟩
    have h₂ := excess_submodular₄ (K ⊓ J) (A' ⊔ B) J (A ⊔ B)
    rw [sup_eq_right.2 inf_le_right, inf_eq_left.2 (inf_le_right (a := K)), sup_eq_left.2 le', inf_eq_right.2 le', e A a, e A' a'] at h₂
    linear_combination rawHull_le (N := P) (A := A ⊔ B) l (k.inf i.mem j.mem) + excess_inf_le₂ P K J + Λ * h₂ - i.eq - j.eq +
      Λ * excess_mono₃ (inf_le_left (a := K) (b := J)) (le_refl (A' ⊔ B))

def Entropy.added (k : SubField Ω) (M : Sys Ω) (A : Ω.Sub Unit) : ℝ := (1 - rk A) * (ent k (sys ⊤ A * M) - ent k M)

theorem Entropy.added_sub (m : M.Over k ⊤) (le : A ≤ A') (n : A' ≠ ⊤) : |added k M A - added k M A'| ≤ binEntropy (rk A' - rk A) := by
  have c0 : 0 ≤ rk A' - rk A := sub_nonneg.2 (rk_mono le)
  have c1 : rk A' - rk A ≤ 1 := by linarith [rk_le_one A', rk_nonneg A]
  obtain ⟨i, e⟩ := Varieties.Printed.Counting.eq_14_3 ((over_top.2 (ne_top_of_le_ne_top n le)).mul m)
  obtain ⟨i', e'⟩ := Varieties.Printed.Counting.eq_14_3 ((over_top.2 n).mul m)
  obtain ⟨i₀, e₀⟩ := Varieties.Printed.Counting.eq_14_3 m
  obtain ⟨i₁, e₁⟩ := integral_scaled m c0 c1
  obtain ⟨i₂, e₂⟩ := integral_scaled m (sub_nonneg.2 c1) (sub_le_self _ c0)
  have j := (i.const_mul (1 - rk A)).sub (i'.const_mul (1 - rk A'))
  have hi := setIntegral_mono_on j i₁ measurableSet_Ioi fun u (z : 1 < u) => by
    simp only [Pi.sub_apply]; linear_combination (hull_kernel (Λ := u) m le (by linarith)).2 / u ^ 2
  have lo := setIntegral_mono_on (i₀.sub i₂) j measurableSet_Ioi fun u (z : 1 < u) => by
    simp only [Pi.sub_apply]; linear_combination (hull_kernel (Λ := u) m le (by linarith)).1 / u ^ 2
  rw [integral_sub' (i.const_mul _) (i'.const_mul _), integral_const_mul, integral_const_mul] at hi lo
  rw [integral_sub' i₀ i₂, e₂] at lo
  rw [e₁] at hi
  rw [eq_sub_iff_add_eq] at e e' e₀
  rw [← e, ← e'] at hi lo
  rw [← e₀] at lo
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, abs_le, added, added]
  constructor <;> linarith [negMulLog_nonneg c0 c1, negMulLog_nonneg (sub_nonneg.2 c1) (sub_le_self _ c0)]

theorem ent_near_top (n : A ≠ ⊤) (e : 0 < ε) :
    ∀ᶠ A' in 𝓝 A, A' ≠ ⊤ ∧ ∀ M : Sys Ω, M.Over k ⊤ → |ent k (sys ⊤ A' * M) - ent k (sys ⊤ A * M)| ≤ ε := by
  have pos {A : Ω.Sub Unit} (n : A ≠ ⊤) : 0 < 1 - rk A := by simpa [excess_top_eq_one_sub_rk] using ((over_top (k := k)).2 n).pos
  have p := pos n
  have : ∀ᶠ A' in 𝓝 A, binEntropy (rk A - rk (A ⊓ A')) + binEntropy (rk A' - rk (A ⊓ A')) + |rk A' - rk A| * (binEntropy (rk A) / (1 - rk A)) <
      ε * (1 - rk A') := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using mul_pos e p)
  filter_upwards [this, eventually_ne_nhds n] with A' lt n'
  refine ⟨n', fun M m => le_of_mul_le_mul_right (le_trans ?_ lt.le) (pos n')⟩
  have h : |ent k (sys ⊤ A * M) - ent k M| ≤ binEntropy (rk A) / (1 - rk A) := by
    rw [le_div_iff₀' p]; simpa [added, ← Sys.one_def, rk_bot, abs_of_pos p] using added_sub m bot_le n
  grw [← h, ← added_sub m inf_le_left n, ← added_sub m inf_le_right n', ← abs_of_pos (pos n'), ← abs_mul, ← abs_mul, ← abs_sub, ← abs_add_le]
  exact le_of_eq (by congr 1; simp only [added]; ring)

theorem exists_source_top (r : k.Rich) (n : k N) : ∃ f : Ω.Sub Unit → Ω.Sub Unit, Continuous f ∧ (∀ A, N ⊓ f A = N ⊓ A) ∧ ∀ A, exc ⊤ (f A) = exc N A ∧
    ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ ≥ 0, (sys ⊤ (f A) * M).hull k Λ = (sys N A * M).hull k Λ := by
  obtain ⟨C, c, i⟩ := r.exists_isCompl (le_baseConstants_of_swaps r.swaps n)
  have e (A) : N ⊓ (N ⊓ A ⊔ C) = N ⊓ A := by rw [inf_comm, sup_inf_assoc_of_le _ inf_le_left, i.symm.inf_eq_bot, sup_bot_eq]
  refine ⟨fun A => N ⊓ A ⊔ C, by fun_prop, e, fun A => ?_⟩
  specialize e A
  have e' : exc ⊤ (N ⊓ A ⊔ C) = exc N A := by
    rw [← excess_self_inf₃ N A]; conv_rhs => rw [← e, excess_self_inf₃]
    rw [exc, exc, sup_left_comm N, i.sup_eq_top]; simp
  refine ⟨e', fun M m Λ l => ?_⟩
  simp only [Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, e', ← Sys.unnormalizedHull_mul_congr n m.source l e]
  obtain ⟨P, B, S, a, on, oc, -, p, b, rfl⟩ := M.exists_apart₄ (N ⊓ A ⊔ C) N C C
  have f : N ⊓ P ⊔ C ⊓ P = P := eq_of_le_of_rk_le (by simp) <| by
    have h₁ := excess_inf_eq_mul_rk₂ on (On S).bot p
    have h₂ := excess_inf_eq_mul_rk₂ oc (On S).bot p
    have h₃ := rk_sup_add_inf N C
    simp only [excess_bot₂, i.sup_eq_top, i.inf_eq_bot, rk_top, Nat.card_unique, Nat.cast_one, rk_bot] at h₁ h₂ h₃
    have h₄ := rk_sup_add_inf (N ⊓ P) (C ⊓ P)
    rw [(i.disjoint.mono inf_le_left inf_le_left).eq_bot, rk_bot] at h₄
    exact le_of_eq (by linear_combination rk P * h₃ - h₁ - h₂ - h₄)
  rw [sys_mul (On S).top a p b, sys_mul on a p b, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, top_inf_eq,
    ← unnormalisedHull_sup_of_le (N := N ⊓ P) (k.inf c (Sys.over_sys.1 m).1) l (inf_le_left.trans (le_sup_right.trans le_sup_left)), f]

theorem ent_near (r : k.Rich) (x : (sys N A).Over k ⊤) (e : 0 < ε) :
    ∀ᶠ A' in 𝓝 A, (sys N A').Over k ⊤ ∧ ∀ M : Sys Ω, M.Over k ⊤ → |ent k (M * sys N A') - ent k (M * sys N A)| ≤ ε := by
  have n := (Sys.over_sys.1 x).1
  obtain ⟨f, c, -, h⟩ := exists_source_top r n
  have o {A} : (sys ⊤ (f A)).Over k ⊤ ↔ (sys N A).Over k ⊤ := by simp [n, (h A).1, show k (⊤ : Ω.Sub Unit) from k.top]
  have q {A} {M : Sys Ω} (x : (sys N A).Over k ⊤) (m : M.Over k ⊤) : ent k (M * sys N A) = ent k (sys ⊤ (f A) * M) := by
    rw [mul_comm M]; exact (ent_congr ((o.2 x).mul m) (x.mul m) ((h A).2 M m)).symm
  filter_upwards [(c.tendsto A).eventually (ent_near_top (k := k) (over_top.1 (o.2 x)) e)] with A' ⟨n', le⟩
  have x' := o.1 (over_top.2 n')
  exact ⟨x', fun M m => by rw [q x m, q x' m]; exact le M m⟩

theorem exists_ent_near {p : Sys Ω → Prop} (r : k.Rich) (d : ∀ A : Ω.Sub Unit, A ≠ ⊤ → ∃ᶠ A' in 𝓝 A, p (sys ⊤ A')) (x : X.Over k ⊤) (e : 0 < ε) :
    ∃ Y, p Y ∧ Y.Over k ⊤ ∧ ∀ M : Sys Ω, M.Over k ⊤ → |ent k (M * Y) - ent k (M * X)| ≤ ε := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨f, -, -, h⟩ := exists_source_top r (Sys.over_sys.1 x).1
  have o : (sys ⊤ (f A)).Over k ⊤ := Sys.over_sys.2 ⟨k.top, trivial, (h A).1 ▸ (Sys.over_sys.1 x).2.2⟩
  obtain ⟨A', t, o', le⟩ := ((d _ (over_top.1 o)).and_eventually (ent_near r o e)).exists
  refine ⟨_, t, o', fun M m => ?_⟩
  rw [mul_comm M (sys N A), ← ent_congr (o.mul m) (x.mul m) ((h A).2 M m), mul_comm _ M]; exact le M m

end Grand.Count
