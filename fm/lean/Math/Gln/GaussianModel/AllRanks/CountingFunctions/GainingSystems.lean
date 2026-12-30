import Gln.GaussianModel.AllRanks.CountingFunctions.Entropy
import Gln.GaussianModel.AllRanks.CountingFunctions.Ruzsa
import Gln.GaussianModel.AllRanks.CountingFunctions.Sizes

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Real

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {H H' : Sizes k} {X Y V M O : Sys Ω} {d C C' : ℕ} {s t t' κ Λ Λ' L T σ : ℝ}

theorem share_mul_hull_le (s : Y.IsSub k X) (x : X.Over k ⊤) (e : σ * X.rank ≤ Y.rank) (m : M.Over k ⊤) (l : 0 ≤ Λ) :
    σ * (Y * M).hull k Λ ≤ (X * M).hull k Λ := by
  have a := (s.mul_right m.source).raw_le_raw l
  rw [← Sys.rank_mul_hull (s.mul_right m.source).source l, (x.mul m).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_mul] at a
  have := m.pos
  have := (Y * M).hull_nonneg (k := k) l
  exact le_of_mul_le_mul_left (by linear_combination a + M.rank * (Y * M).hull k Λ * e) (mul_pos x.pos m.pos)

namespace Sizes

structure Layers (H : Sizes k) (O : Sys Ω) (s : ℝ) where
  ι : Type
  E : (ι → ℝ) → ℝ
  P : ι → Sys Ω
  (p z : ι → ℝ)
  mono {f g : ι → ℝ} : (∀ i, f i ≤ g i) → E f ≤ E g
  const (c : ℝ) : E (fun _ => c) = c
  add (f g : ι → ℝ) : E (fun i => f i + g i) = E f + E g
  mul (c : ℝ) (f : ι → ℝ) : E (fun i => c * f i) = c * E f
  exists_le (f : ι → ℝ) : ∃ i, f i ≤ E f
  pos (i) : 0 < p i
  full (i) : p i ≤ (P i).hull k (p i)
  size (i) : H.Size (P i) (z i)
  mean_size : E z ≤ s
  ent_le : ent k O - 1 ≤ E fun i => log (p i)
  mean_ent {M : Sys Ω} : M.Over k ⊤ → E (fun i => ent k (P i * M)) ≤ ent k (O * M)
  mean_hull {M : Sys Ω} {Λ : ℝ} : M.Over k ⊤ → 0 ≤ Λ → E (fun i => (P i * M).hull k Λ) ≤ (O * M).hull k Λ

variable [Complete Ω]

open Varieties.Printed.Counting in
theorem Size.layers (x : H.Size O s) : Nonempty (H.Layers O s) := by
  have o := x.over
  have r := o.pos
  obtain ⟨m, P, p, c, a, -, e⟩ := exists_fine_layers o one_pos
  let A := (range m).filter fun i => 0 < (P i).rank
  have lt (i : A) : i.1 < m := mem_range.1 (mem_filter.1 i.2).1
  have w (i : A) : 0 < (P i).rank := (mem_filter.1 i.2).2
  have ov (i : A) : (P i).Over k ⊤ := c.over o le_top (w i)
  let E (f : A → ℝ) := (∑ i : A, (P i).rank * f i) / O.rank
  have sum (f : ℕ → ℝ) : E (fun i => f i) = (∑ i ∈ range m, (P i).rank * f i) / O.rank := by
    simp only [E]; rw [sum_coe_sort A fun i => (P i).rank * f i, sum_filter_of_ne fun i _ n => (P i).rank_nonneg.lt_of_ne' (left_ne_zero_of_mul n)]
  have const (y : ℝ) : E (fun _ => y) = y := by rw [sum fun _ => y, ← sum_mul, c.sum_rank, mul_div_cancel_left₀ _ r.ne']
  have tl (T : ℕ) : E (fun i => H.tilt (P i) T) ≤ s :=
    ((sum fun i => H.tilt (P i) T).trans_le ((div_le_iff₀' r).2 (H.sum_tilt c o T.cast_nonneg))).trans (x.le T.cast_nonneg)
  have bdd (i : A) : BddAbove (Set.range fun T : ℕ => H.tilt (P i) T) := ⟨s * O.rank / (P i).rank, Set.forall_mem_range.2 fun T =>
    (le_div_iff₀' (w i)).2 <| (single_le_sum (f := fun i : A => (P i).rank * H.tilt (P i) T)
      (fun i _ => mul_nonneg (w i).le (H.tilt_nonneg _ T.cast_nonneg)) (mem_univ i)).trans ((div_le_iff₀ r).1 (tl T))⟩
  refine ⟨⟨A, E, (P ·), (p ·), fun i => ⨆ T : ℕ, H.tilt (P i) T, fun h => ?_, const, fun f g => ?_, fun y f => ?_, fun f => ?_, fun i => (a i (lt i)).1,
    fun i => ?_, fun i => ⟨ov i, fun {T} l => ?_⟩, ?_, ?_, fun {M} v => ?_, fun {M Λ} v l => ?_⟩⟩
  · exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w i).le) r.le
  · simp only [E, mul_add, sum_add_distrib, add_div]
  · simp only [E, mul_left_comm _ y, ← mul_sum, mul_div_assoc]
  · have ne : (univ : Finset A).Nonempty := nonempty_iff_ne_empty.2 fun h => by simpa only [E, h, sum_empty, zero_div, zero_ne_one] using const 1
    obtain ⟨i, -, h⟩ := exists_le_of_sum_le ne ((div_le_div_iff_of_pos_right r).1 (const (E f)).ge)
    exact ⟨i, le_of_mul_le_mul_left h (w i)⟩
  · exact (le_div_iff₀ (w i)).2 ((above_iff (c.source i) (a i (lt i)).1.le).1 (a i (lt i)).2)
  · exact (H.tilt_mono _ l (Nat.le_ceil T)).trans (le_ciSup (bdd i) _)
  · exact le_of_tendsto' ((tendsto_finsetSum _ fun i _ => (tendsto_atTop_ciSup
      (fun a b l => H.tilt_mono _ a.cast_nonneg (Nat.cast_le.2 l)) (bdd i)).const_mul _).div_const _) tl
  · rwa [sum fun i => log (p i), le_div_iff₀' r]
  · rw [sum fun i => ent k (P i * M), div_le_iff₀' r]; exact lemma_14_3_pieces c v gain_log
  · rw [sum fun i => (P i * M).hull k Λ, div_le_iff₀' r]
    simp only [Sys.rank_mul_hull_mul (c.source _) v l, Sys.rank_mul_hull_mul o.source v l, ← sum_div]
    exact div_le_div_of_nonneg_right (c.sum_raw_mul_le M l) v.pos.le

namespace Gains

omit [Complete Ω] in
theorem mono (g : H.Gains d C V t) (s : H ⊆ H') (l : C ≤ C') : H'.Gains d C' V t := ⟨g.over, g.pos, fun {X _ K _} x p f K2 T0 le =>
  g.le x p f K2 T0 <| le_trans (by have := H.tilt_nonneg X T0.le; gcongr; exacts [by linarith, tilt_subset s X T0.le]) le⟩

theorem mul_right (g : H.Gains d C V t) (r : k.Rich) (m : M.Over k ⊤) : H.Gains d C (V * M) t := ⟨g.over.mul m, g.pos, fun x p f K2 T0 le => by
  have := g.pos
  rw [← mul_assoc _ V]; exact (g.le x p f K2 T0 le).trans (Sys.hull_le_mul r (x.mul g.over).source m (by positivity))⟩

omit [Complete Ω] in
theorem anti (g : H.Gains d C V t) (q : 0 < t') (l : t' ≤ t) : H.Gains d C V t' := ⟨g.over, q, fun x p f K2 T0 le => by
  have := g.pos
  exact (le_div_iff₀ (by positivity)).1 (((le_div_iff₀ (by positivity)).2 (g.le x p f K2 T0 le)).trans (hull_div_anti (by positivity) (by gcongr)))⟩

theorem of_lt (r : k.Rich) (v : V.Over k ⊤) (q : 0 < t) (h : d ≠ 0 → ∀ (X : Sys Ω) Λ K T, X.Over k ⊤ → 0 < Λ → Λ ≤ X.hull k Λ → 2 ≤ K → 0 < T → T < t →
    K ^ C * (1 + H.tilt X T) ≤ T → 1 - K⁻¹ ≤ (X * V).hull k (Λ * (t / T) ^ d) / (Λ * (t / T) ^ d)) : H.Gains d C V t := by
  refine ⟨v, q, fun {X Λ K T} x p f K2 T0 le => ?_⟩
  have z : 0 < Λ * (t / T) ^ d := by positivity
  by_cases c : (t / T) ^ d ≤ 1
  · exact (mul_le_of_le_one_left z.le (sub_le_self _ (by positivity))).trans
      ((le_hull_of_le f z (mul_le_of_le_one_right p.le c)).trans (Sys.hull_le_mul r x.source v z.le))
  · exact (le_div_iff₀ z).1 (h (by rintro rfl; simp at c) X Λ K T x p f K2 T0
      (not_le.1 fun l => c (pow_le_one₀ (by positivity) ((div_le_one T0).2 l))) le)

theorem linear (g : H.Gains d C V t) (x : X.Over k ⊤) (p : 0 < Λ) (T0 : 0 < T) (l : 0 < Λ') :
    X.hull k Λ' / Λ' ≤ Λ * T ^ d / Λ' + 2 * ((X * V).hull k (Λ * t ^ d) / (Λ * t ^ d)) + 2 ^ C * (1 + H.tilt X T) / T := by
  have := g.pos
  have z : 0 < Λ * t ^ d := by positivity
  have z' : 0 < Λ * T ^ d := by positivity
  obtain ⟨Y, σ, y, ⟨σ0, σ1⟩, e, -, f, tan⟩ := exists_minimiser x z'.le
  have a : X.hull k Λ' / Λ' ≤ Λ * T ^ d / Λ' + σ := by
    rw [div_add' _ _ _ l.ne']; gcongr ?_ / _; linear_combination tan Λ' l.le + x.hull_le z'.le + Λ * T ^ d * σ0
  have b : 0 ≤ (X * V).hull k (Λ * t ^ d) / (Λ * t ^ d) := div_nonneg (Sys.hull_nonneg z.le) z.le
  have c : 0 ≤ 2 ^ C * (1 + H.tilt X T) / T := by have := H.tilt_nonneg X T0.le; positivity
  obtain rfl | σ0 := σ0.eq_or_lt
  · linarith
  obtain le | le := le_total (2 ^ C * (1 + H.tilt Y T)) T
  · have h := g.le (f σ0).1 z' (f σ0).2 le_rfl T0 le
    rw [show Λ * T ^ d * (t / T) ^ d = Λ * t ^ d by rw [div_pow]; field_simp] at h
    have : σ / 2 ≤ (X * V).hull k (Λ * t ^ d) / (Λ * t ^ d) := by
      rw [le_div_iff₀ z]; linear_combination σ * h + share_mul_hull_le y x e.ge g.over z.le
    linarith
  · have : σ ≤ 2 ^ C * (1 + H.tilt X T) / T := by
      rw [le_div_iff₀ T0]; linear_combination σ * le + 2 ^ C * σ1 + 2 ^ C * H.tilt_of_share y x e.ge T0.le
    linarith

theorem log_le (g : H.Gains d C V t) (r : k.Rich) (x : H.Size X s) (p : 0 < κ) (full : κ ≤ X.hull k κ) (l : 0 < L) :
    log κ + d * log t + log L * ((X * V).hull k (L * κ * t ^ d) / (L * κ * t ^ d)) ≤ ent k (X * V) + d * log (1 + s) + (2 * C * d + 2) := by
  have := g.pos
  have := x.nonneg
  have z : 0 < L * κ * t ^ d := by positivity
  have a := log_le_ent (ν := κ * (t / (2 ^ C * (1 + s))) ^ d) (q := 2 ^ (C * d + 1)) (x.over.mul g.over) (by positivity)
    (one_lt_pow₀ one_lt_two (by simp)) (fun j => by
      have h := g.le (K := 2 ^ (j + 1)) (T := (2 ^ (j + 1)) ^ C * (1 + s)) x.over p full (le_self_pow₀ one_le_two (by simp)) (by positivity)
        (by gcongr; exact x.le (by positivity))
      refine ((le_div_iff₀ (by positivity)).2 h).trans (hull_div_anti (by positivity) ?_)
      calc _ ≤ κ * (t / (2 ^ C * (1 + s))) ^ d / (2 ^ (C * d)) ^ j := by gcongr <;> simp
        _ = _ := by simp only [div_pow, mul_pow]; field_simp; ring) z
  rw [log_div z.ne' (by positivity)] at a
  simp (disch := positivity) only [log_mul, log_div, log_pow] at a
  have b : 0 ≤ (X * V).hull k (L * κ * t ^ d) / (L * κ * t ^ d) * (d * (C * log 2 + log (1 + s))) := by
    have := (X * V).hull_nonneg (k := k) z.le
    have : 0 ≤ log (1 + s) := log_nonneg (by linarith)
    positivity
  push_cast at a
  linear_combination a + b + (2 * C * d + 1 : ℝ) * log_le_sub_one_of_pos two_pos

theorem ent_le (d C : ℕ) : ∃ C' : ℝ, ∀ (H : Sizes k) V t X s, k.Rich → H.Gains d C V t → 1 ≤ s → H.Size X s →
    ent k X + d * Real.log (t / s) ≤ ent k (X * V) + C' := by
  refine ⟨d + (2 * C * d + 3), fun H V t X s r g s1 x => ?_⟩
  obtain ⟨L⟩ := x.layers
  have s0 : 0 < s := by linarith
  have a (i) : log (L.p i) ≤ ent k (L.P i * V) + d / s * L.z i + (2 * C * d + 2 - d * log (t / s)) := by
    have := (L.size i).nonneg
    have h := g.log_le r (L.size i) (L.pos i) (L.full i) one_pos
    have b := log_le_sub_one_of_pos (x := (1 + L.z i) / s) (by positivity)
    rw [log_div (by positivity) s0.ne'] at b
    rw [log_one] at h
    rw [log_div g.pos.ne' s0.ne']
    linear_combination h + (d : ℝ) * b + (d : ℝ) * inv_le_one_of_one_le₀ s1
  have b := L.mono a
  rw [L.add, L.add, L.const, L.mul] at b
  have c : d / s * L.E L.z ≤ d := by grw [L.mean_size, div_mul_cancel₀ _ s0.ne']
  linarith [L.ent_le, L.mean_ent g.over]

theorem mul (a b C : ℕ) : ∃ C' : ℕ, ∀ (H H₁ H₂ : Sizes k) V V' t, k.Rich → H₁ ⊆ H → H₂ ⊆ H → H₁.Gains a C V t → H₂.Gains b C V' t →
    H₂.tilt V t ≤ C → H.Gains (a + b) C' (V * V') t := by
  refine ⟨6 * C + 2, fun H H₁ H₂ V V' t r s₁ s₂ g g' small => .of_lt r (g.over.mul g'.over) g.pos fun _ X Λ K T x p f K2 T0 lt le => ?_⟩
  have := g.pos
  have := H.tilt_nonneg X T0.le
  have K1 : 1 ≤ K := by linarith
  have o := x.mul g.over
  have z : 0 < Λ * (t / T) ^ a := by positivity
  have half : 2 * (K ^ 2)⁻¹ ≤ K⁻¹ := by field_simp; exact K2
  have inv : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ K1
  obtain ⟨Y, y, e, oy, fy⟩ : ∃ Y : Sys Ω, Y.IsSub k (X * V) ∧ (1 - (K ^ 2)⁻¹) * (X * V).rank ≤ Y.rank ∧ Y.Over k ⊤ ∧
      Λ * (t / T) ^ a ≤ Y.hull k (Λ * (t / T) ^ a) := by
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨_, .refl o.source, mul_le_of_le_one_left o.pos.le (sub_le_self _ (by positivity)), o,
        by simpa using f.trans (Sys.hull_le_mul r x.source g.over p.le)⟩
    have h := g.le (K := K ^ 3) (T := T / 2) x p f (K2.trans (le_self_pow₀ K1 (by simp))) (by positivity) <| by
      rw [le_div_iff₀ two_pos]; refine le_trans ?_ le
      calc _ ≤ (K ^ 3) ^ C * (1 + H.tilt X T) * K := by gcongr; exact (tilt_subset s₁ X (by positivity)).trans (H.tilt_mono X (by positivity) (by linarith))
        _ = K ^ (3 * C + 1) * (1 + H.tilt X T) := by ring
        _ ≤ _ := by gcongr K ^ ?_ * _; omega
    replace h := ((le_div_iff₀ (by positivity)).2 h).trans <| hull_div_anti (Λ := 2 * (Λ * (t / T) ^ a)) (by positivity) <|
      (mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two a0) z.le).trans_eq (by simp only [div_pow]; field_simp)
    rw [le_div_iff₀ (by positivity)] at h
    obtain ⟨Y, σ, y, -, e, -, fy, tan⟩ := exists_minimiser o z.le
    have : 1 - 2 * (K ^ 3)⁻¹ ≤ σ := le_of_mul_le_mul_right (by linear_combination h + tan (2 * (Λ * (t / T) ^ a)) (by positivity) + o.hull_le z.le) z
    have : 2 * (K ^ 3)⁻¹ ≤ (K ^ 2)⁻¹ := by field_simp; exact K2
    exact ⟨Y, y, e ▸ mul_le_mul_of_nonneg_right (by linarith) o.pos.le, fy (by linarith)⟩
  have ty : H₂.tilt Y T ≤ 2 * H.tilt X T + 4 * C := by
    nlinarith [H₂.tilt_of_share y o e T0.le, H₂.tilt_nonneg Y T0.le, H₂.tilt_mul_le_two x g.over T0.le, tilt_subset s₂ X T0.le, H₂.tilt_mono V T0.le lt.le]
  have h := g'.le (K := K ^ 2) oy z fy (K2.trans (le_self_pow₀ K1 (by simp))) T0 <| by
    have big : ((4 * C + 2 : ℕ) : ℝ) ≤ K ^ (4 * C + 2) := le_trans (mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two K2 _)
    calc _ ≤ (K ^ 2) ^ C * ((4 * C + 2 : ℕ) * (1 + H.tilt X T)) := by gcongr _ * ?_; push_cast; nlinarith [C.cast_nonneg (α := ℝ)]
      _ ≤ (K ^ 2) ^ C * (K ^ (4 * C + 2) * (1 + H.tilt X T)) := by gcongr
      _ ≤ T := by linear_combination le
  have z' : 0 < Λ * (t / T) ^ (a + b) := by positivity
  have q : 0 ≤ 1 - (K ^ 2)⁻¹ := by linarith
  rw [mul_assoc Λ, ← pow_add] at h
  rw [le_div_iff₀ z', ← mul_assoc X]
  linear_combination share_mul_hull_le y o e g'.over z'.le + (1 - (K ^ 2)⁻¹) * h + Λ * (t / T) ^ (a + b) * (half + sq_nonneg (K ^ 2)⁻¹)

end Gains
end Sizes

theorem IsMeter.gains [Complete Ω] (d C : ℕ) : ∃ C' : ℕ, ∀ (H : Sizes k) m V t, k.Rich → IsMeter k m →
    (∀ X T Λ, X.Over k ⊤ → 1 ≤ T → 0 < Λ → m X Λ ≤ C * (T ^ d + (1 + H.tilt X T) / T * Λ)) → V.Over k ⊤ → 0 < t →
    (∀ K : ℝ, 2 ≤ K → K ^ C ≤ t → (1 - K⁻¹) * (t / K ^ C) ^ d ≤ m V ((t / K ^ C) ^ d)) → H.Gains d C' V t := by
  refine ⟨4 * C + 6, fun H m V t r i up v t0 lo => .of_lt r v t0 fun d0 X Λ K T x p f K2 T0 lt le => ?_⟩
  have τ := H.tilt_nonneg X T0.le
  have K1 : 1 ≤ K := by linarith
  obtain ⟨G, eG⟩ : ∃ G, G = K ^ C * K ^ 3 := ⟨_, rfl⟩
  have G1 : 1 ≤ G := by rw [eG]; bound
  obtain ⟨U, eU⟩ : ∃ U, T = (K ^ 2) ^ C * G * U := ⟨T / ((K ^ 2) ^ C * G), by field_simp⟩
  have big : G * (1 + H.tilt X T) ≤ U := le_of_mul_le_mul_left (a := (K ^ 2) ^ C * G) (by rw [← eU, eG]; linear_combination le) (by positivity)
  have U1 : 1 ≤ U := by nlinarith
  have UT : U ≤ T := eU ▸ le_mul_of_one_le_left (by linarith) (by bound)
  have a := i.ruzsa (Λ := Λ * (t / T) ^ d) (t := (G * U) ^ d / Λ) x v p (by positivity) (by positivity)
  rw [div_mul_cancel₀ _ p.ne', ← mul_assoc, div_mul_cancel₀ _ p.ne', ← mul_pow, show G * U * (t / T) = t / (K ^ 2) ^ C by rw [eU]; field_simp] at a
  have b := (le_div_iff₀ (by positivity)).2 <| lo (K ^ 2) (K2.trans (le_self_pow₀ K1 (by simp))) <|
    le_trans (by rw [eU, mul_assoc]; exact le_mul_of_one_le_right (by positivity) (by bound)) lt.le
  have c : m X ((G * U) ^ d) / (G * U) ^ d ≤ 2 * C / G := by
    have h₁ : U ^ d ≤ (G * U) ^ d / G := by rw [le_div_iff₀' (by positivity), mul_pow]; gcongr; exact le_self_pow₀ G1 d0
    have h₂ : (1 + H.tilt X U) / U ≤ 1 / G := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linear_combination big + G * H.tilt_mono X (by positivity) UT
    rw [div_le_iff₀ (by positivity)]
    linear_combination up X U ((G * U) ^ d) x U1 (by positivity) + (C : ℝ) * h₁ + C * (G * U) ^ d * h₂
  have e : 2 * C / G ≤ (K ^ 2)⁻¹ := by
    have : (C : ℝ) ≤ K ^ C := le_trans (mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two K2 _)
    rw [eG]; field_simp; rw [mul_comm]; gcongr
  have half : 2 * (K ^ 2)⁻¹ ≤ K⁻¹ := by field_simp; exact K2
  linarith [(one_le_div p).2 f]

end Grand.Count
