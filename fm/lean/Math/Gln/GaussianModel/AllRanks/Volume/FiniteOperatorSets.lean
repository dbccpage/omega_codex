import Gln.GaussianModel.AllRanks.Volume.StableHulls
import Gln.GaussianModel.AllRanks.CountingFunctions.Statement
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.MatrixSpan
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.ActionComparison
import Gln.GaussianModel.Foundations.Laurent.Limits.Descent

noncomputable section

namespace Grand.Volume

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Variety MulOpposite
open QuaternionForms
open Submodule (span subset_span)
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

class Exact (k : SubField Ω) : Prop where
  packings : k.HasPackings
  exchanges : Exchanges k .univ

variable (k : SubField Ω) [Exact k]

theorem Exact.hasProducts {F : SubField Ω} (l : k ≤ F) : HasProducts F :=
  hasProducts_iff.2 ⟨Exact.packings.mono l, Exact.exchanges.mono l (Set.subset_univ _)⟩

include k in
theorem Exact.products : Products Ω := ⟨Exact.hasProducts k le_top⟩

instance instProductsLin_gaussianModel : Products k.lin := (Exact.hasProducts k le_rfl).lin

theorem Exact.rich : k.Rich := (Exact.hasProducts k le_rfl).rich

variable [Products Ω]

instance consts : Consts (Op k.lin) (Op Ω) := ⟨.ofFEmb k.incl⟩

instance : Serves (Op k.lin) (Op Ω) := ⟨(OpHom.sameConstants_ofFEmb (σ := k.incl)).2 (by simpa using Exact.exchanges)⟩

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

theorem const_iff {x : Op Ω} : k x.graph ↔ ∃ a, ι a = x := .trans (by simp) (range_graph_iff k.incl)

theorem const_range (a : K) : k (ι a).range := Class.map _ ((const_iff k).2 ⟨a, rfl⟩)

theorem exists_range {N : Ω.Sub Unit} (h : k N) : ∃ a, (ι a).range = N := by
  obtain ⟨e, m, -, r⟩ := (Exact.hasProducts k le_rfl).exists_proj h
  obtain ⟨a, rfl⟩ := (const_iff k).1 m
  exact ⟨a, r⟩

def Realises (X : Sys Ω) (z : Op Ω) : Prop := ∃ x c, X = sys (ι c).range (Op.ker x) ∧ z.ker = (x * ι c).ker

def Rep (X : Sys Ω) (S : Finset (Op Ω)) : Prop := ∃ z p, p ≠ 0 ∧ Realises k X z ∧ Sep S {ι p} ∧ sp K {z} = sp K (S * {ι p})

section

variable {x y z : Op Ω}

theorem exists_of_ker (h : x.ker ≤ y.ker) : ∃ a, a * x = y := by
  obtain ⟨w, e⟩ := OpField.regular x
  refine ⟨y * w, Op.ext fun v => ?_⟩
  simpa [sub_eq_zero] using @h (fun _ => w (x v) - v) (by simpa [sub_eq_zero] using congrArg (· v) e)

theorem ker_le_mul (x y : Op Ω) : y.ker ≤ (x * y).ker := fun _ => by simp +contextual

theorem exc_range_ker_eq_norm_mul (x y : Op Ω) : exc y.range x.ker = ‖x * y‖ := by
  obtain ⟨f, e⟩ : ∃ f : Ω.Map Unit Unit, f.graph = x.graph := ⟨_, Lin.Map.graph_ofGraph _ Op.graph_fst Op.graph_inr⟩
  have h v w : f v = w ↔ x (v ()) = w () := by rw [← Lin.Map.rel_graph, e, Op.rel_graph]
  rw [show x.ker = f.ker by ext; simp [h], ← f.rk_image, ← Op.rk_range]
  congr 1; ext; simp [h, exists_unit_fun]

theorem indep_of_apart (h : x ⫫ y) : Indep x.range y.range ∧ Indep x.ker y.ker :=
  have ⟨S, a, b⟩ := Op.apart_iff.1 h
  ⟨⟨S, Class.map _ a, Class.map _ b⟩, S, Class.comap _ a, Class.comap _ b⟩

theorem ker_mul (h : x ⫫ y) : (x * y).ker = x.ker ⊔ y.ker :=
  (eq_of_le_of_rk_le (sup_le (h.commute ▸ ker_le_mul y x) (ker_le_mul x y)) (by simp [(indep_of_apart h).2.rk_sup, h.rank_mul])).symm

theorem range_mul (h : x ⫫ y) : (x * y).range = x.range ⊓ y.range :=
  eq_of_le_of_rk_le (le_inf Op.range_mul_le (h.commute ▸ Op.range_mul_le)) (by simp [(indep_of_apart h).1.rk_inf, h.rank_mul])

theorem exists_ker (A : Ω.Sub Unit) : ∃ x : Op Ω, x.ker = A := have ⟨_, c⟩ := exists_isCompl A; (Op.exists_proj c.symm).imp fun _ h => h.2.2

end

variable {X Y : Sys Ω} {S T : Finset (Op Ω)} {x z w : Op Ω} {Λ : ℝ}

theorem mem_finsetSpan_singleton : x ∈ sp K {z} ↔ ∃ a, z * ι a = x := by simp [sp, Submodule.mem_span_singleton]

theorem tail_single (p : 0 < Λ) (x : Op Ω) (c : K) : tail K Λ {x * ι c} = rawHull k Λ (ι c).range x.ker / Λ := by
  refine le_antisymm ((le_div_iff₀ p).2 (le_rawHull fun C m => ?_)) (le_tail p fun y => le_of_forall_pos_le_add fun ε e => ?_)
  · obtain ⟨e, rfl⟩ := exists_range k m
    obtain ⟨w, r⟩ := OpField.regular e
    obtain ⟨a, i, n⟩ := exists_exact ((1 - e * w) * c) 1
    have z : (ι (1 - e * w)).ker = (ι e).range := by
      ext v; replace r := congrArg ι r
      simp [sub_eq_zero, Op.ext_iff] at r ⊢; grind
    have l : (ι c * ι a).range ≤ (ι e).range := by
      rw [← map_mul, show c * a = e * (w * (c * a)) by simpa [sub_mul, sub_eq_zero, mul_assoc] using ((i a).1 dvd_rfl).2, map_mul]; exact Op.range_mul_le
    have b : corank K {x * ι c} (ideal K (x * ι c * ι a)) ≤ 1 - ‖a‖ :=
      ENNReal.toReal_le_of_le_ofReal (by simp [Laurent.rank_le_one]) (by simpa [sp] using Bezout.Rk_span_le (a := a) (x := x * ι c) (Y := ideal K (x * ι c * ι a)) (by simp))
    nth_grw 2 [← l]
    grw [tail_le p _ (x * ι c * ι a), b, ← z, exc_range_ker_eq_norm_mul, exc_range_ker_eq_norm_mul, ← map_mul, (ι).rank_map, add_mul, div_mul_cancel₀ _ p.ne', mul_assoc x]
    rw [norm_one, mul_one] at n; linarith
  · obtain ⟨a, l, m⟩ := Variety.exists_of_Rk_lt («K» := K) (x := x * ι c) (Y := ideal K y) (r := corank K {x * ι c} (ideal K y) + Λ * ε)
      (by rw [← Finset.coe_singleton, ENNReal.lt_ofReal_iff_toReal_lt Rk_finsetSpan_ne_top]; exact lt_add_of_pos_right _ (mul_pos p e))
    obtain ⟨v, m⟩ := m
    have s := norm_add_le (ι c * ι (1 - a)) (ι c * ι a)
    grw [rank_mul_le_right _ (ι a), ← mul_add, ← map_add, sub_add_cancel, map_one, mul_one, (ι).rank_map a] at s
    grw [rawHull_le p.le (const_range k (c * (1 - a))), map_mul, excess_of_ge₂ Op.range_mul_le, exc_range_ker_eq_norm_mul, Op.rk_range, Op.rk_range,
      show x * (ι c * ι (1 - a)) = y * v by simpa [mul_sub, mul_assoc] using m, rank_mul_le_left y, s, l]
    exact le_of_eq (by field_simp; ring)

variable {k}

namespace Realises

theorem copy (h : Realises k X z) (g : 𝔖) : Realises k X (g • z) := by
  obtain ⟨x, c, rfl, e⟩ := h
  exact ⟨g • x, g • c, by simp, by rw [map_smul, ← smul_mul', Op.ker_smul, Op.ker_smul, e]⟩

theorem mul (h : Realises k X z) (j : Realises k Y w) (a : z ⫫ w) : Realises k (X * Y) (z * w) := by
  have move {X z} (h : Realises k X z) {U} (a : Sep {z} U) : ∃ x c, X = sys (ι c).range (Op.ker x) ∧ z.ker = (x * ι c).ker ∧ Sep {x, ι c} U := by
    obtain ⟨x, c, rfl, e⟩ := h
    obtain ⟨g, f, s⟩ := a.exists_copy {x, ι c}
    exact ⟨g • x, g • c, by simp, by rw [map_smul, ← smul_mul', Op.ker_smul, ← e, ← Op.ker_smul, f z (by simp)], by simpa [Finset.smul_finset_insert] using s⟩
  obtain ⟨x, c, rfl, e, s⟩ := move h (U := {w}) (by simpa [Sep])
  obtain ⟨y, d, rfl, f, t⟩ := move j s.symm
  simp only [Sep, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at t
  obtain ⟨⟨yx, yc⟩, dx, dc⟩ := t
  obtain ⟨S, u, v⟩ : (x, ι c) ⫫ (y, ι d) := by simp only [prod_apart, apart_prod]; and_intros <;> apart_close
  simp only [lies_prod, Op.lies_iff] at u v
  refine ⟨x * y, c * d, ?_, ?_⟩
  · rw [map_mul, range_mul dc.symm, ker_mul yx.symm]; exact sys_mul (Class.map _ u.2) (Class.comap _ u.1) (Class.map _ v.2) (Class.comap _ v.1)
  · rw [ker_mul a, e, f, ← ker_mul (((yx.mul dx).symm.mul (yc.mul dc).symm)), map_mul, yc.commute.mul_mul_mul_comm]

theorem rank (h : Realises k X z) : X.rank = ‖z‖ := by
  obtain ⟨x, c, rfl, e⟩ := h
  simpa [exc_range_ker_eq_norm_mul] using congrArg rk e.symm

theorem source (h : Realises k X z) : k X.source := by obtain ⟨x, c, rfl, -⟩ := h; simpa using const_range k c

theorem tail (h : Realises k X z) (p : 0 < Λ) : tail K Λ {z} = X.rank * (X.hull k Λ / Λ) := by
  rw [← mul_div_assoc, Sys.rank_mul_hull h.source p.le]
  obtain ⟨x, c, rfl, e⟩ := h
  have l {x y : Op Ω} (h : x.ker ≤ y.ker) : Volume.tail K Λ {y} ≤ Volume.tail K Λ {x} := by
    obtain ⟨a, rfl⟩ := exists_of_ker h; simpa using tail_smul_le («K» := K) (Λ := Λ) a {x}
  rw [Sys.raw_sys_eq_unnormalisedHull, ← tail_single k p, (l e.le).antisymm (l e.ge)]

end Realises

variable (k) in
theorem realises_ker (z : Op Ω) : Realises k (sys ⊤ z.ker) z := ⟨z, 1, by simp⟩

theorem tail_one_eq (m : z ∈ sp K S) (d : ∀ s ∈ S, z ∣ s) : tail K 1 S = ‖z‖ := (tail_le_norm d).antisymm <| by
  grw [← tail_mono (S := {z}) (finsetSpan_le.2 (by simpa using m)), ← mul_one z, ← map_one ι, tail_single k one_pos, unnormalisedHull_of_le_one (const_range k 1) zero_le_one le_rfl,
    exc_range_ker_eq_norm_mul]
  simp

theorem tail_one (m : 1 ∈ S) : tail K 1 S = 1 := (tail_one_eq (subset_span m) (by simp)).trans norm_one

theorem tail_mul_const (p : 0 < Λ) {e : K} (h : Sep S {ι e}) : tail K Λ (S * {ι e}) = ‖e‖ * tail K Λ S := by
  rw [h.commute, Finset.singleton_mul]; exact (tail_const_le p h).antisymm (by simpa using le_tail_smul («K» := K) p h.symm)

theorem hull_smul_congr (h : sp K S = sp K T) (g : 𝔖) : sp K (g • S) = sp K (g • T) := (hull_smul_mono_perm h.le g).antisymm (hull_smul_mono_perm h.ge g)

theorem hull_mul_congr_of_sep {U} (h : sp K S = sp K T) (a : Sep S U) (b : Sep T U) : sp K (S * U) = sp K (T * U) := (hull_mul_le_of_sep h.le a b).antisymm (hull_mul_le_of_sep h.ge b a)

namespace Rep

theorem moved (h : Rep k X S) : ∃ (z : Op Ω) (p : K), ∀ g : 𝔖, g • p ≠ 0 ∧ Realises k X (g • z) ∧ Sep (g • S) {ι (g • p)} ∧ sp K {g • z} = sp K (g • S * {ι (g • p)}) :=
  have ⟨z, p, n, r, a, e⟩ := h
  ⟨z, p, fun g => ⟨(smul_ne_zero_iff_ne g).2 n, r.copy g, by simpa using a.copy g, by simpa only [copy_mul, Finset.smul_finset_singleton, map_smul] using hull_smul_congr e g⟩⟩

theorem copy (h : Rep k X S) (g : 𝔖) : Rep k X (g • S) := have ⟨_, _, h⟩ := h.moved; ⟨_, _, h g⟩

theorem fresh (h : Rep k X S) (T) : ∃ z p, (p ≠ 0 ∧ Realises k X z ∧ Sep S {ι p} ∧ sp K {z} = sp K (S * {ι p})) ∧ Sep T {ι p} := by
  obtain ⟨z, p, h⟩ := h.moved
  obtain ⟨g, f, a⟩ := (show Sep S {ι p} by simpa using (h 1).2.2.1).exists_copy T
  exact ⟨_, _, inv_smul_eq_iff.2 (copy_eq f).symm ▸ h g⁻¹, by simpa using a.copy g⁻¹⟩

theorem congr (h : Rep k X S) (e : sp K S = sp K T) : Rep k X T :=
  have ⟨z, p, ⟨n, r, a, s⟩, b⟩ := h.fresh T
  ⟨z, p, n, r, b, s.trans (hull_mul_congr_of_sep e a b)⟩

theorem unit_mul (h : Rep k X S) (u : IsUnit x) : Rep k X (x • S) := by
  obtain ⟨z, p, ⟨n, ⟨y, c, e, ker⟩, a, s⟩, b⟩ := h.fresh {x}
  exact ⟨x * z, p, n, ⟨y, c, e, ker ▸ (eq_of_le_of_rk_le (ker_le_mul ..) (by simp [rank_unit_mul u])).symm⟩, Finset.singleton_mul x (s := S) ▸ b.mul a,
    by rw [smul_mul_assoc, finsetSpan_smul, ← s, ← finsetSpan_smul]; simp⟩

theorem one : Rep k 1 1 := ⟨1, 1, one_ne_zero, ⟨1, 1, by simp [Sys.one_def, Op.ker_eq_bot.2 (fun _ _ h => h : Function.Injective (1 : Op Ω))]⟩, by simp [Sep], by simp⟩

theorem mul (h : Rep k X S) (j : Rep k Y T) (a : Sep S T) : Rep k (X * Y) (S * T) := by
  have move {X S U} (h : Rep k X S) (a : Sep S U) : ∃ z p, (p ≠ 0 ∧ Realises k X z ∧ Sep S {ι p} ∧ sp K {z} = sp K (S * {ι p})) ∧ Sep ({z} ∪ {ι p}) U := by
    obtain ⟨z, p, h⟩ := h.moved
    obtain ⟨g, f, a⟩ := a.exists_copy {z, ι p}
    exact ⟨_, _, copy_eq f ▸ h g, by simpa [Finset.smul_finset_insert] using a⟩
  obtain ⟨z, p, ⟨n, r, b, e⟩, s⟩ := move h a
  obtain ⟨w, q, ⟨m, u, c, f⟩, t⟩ := move j (sep_union.2 ⟨s, a⟩).symm
  simp only [sep_union] at s t
  simp only [sep_union'] at t
  obtain ⟨⟨⟨wz, wp⟩, wS⟩, ⟨-, qp⟩, qS⟩ := t
  have pq : ι p ⫫ ι q := qp.symm _ (by simp) _ (by simp)
  refine ⟨z * w, p * q, fun z => by simpa [← map_mul, z, n, m] using pq.rank_mul, r.mul u (wz.symm _ (by simp) _ (by simp)), ?_⟩
  rw [map_mul, ← Finset.singleton_mul_singleton, ← Finset.singleton_mul_singleton]
  have v := (wS.symm.mul wp.symm)
  have y := (a.mul s.2).symm.mul (qS.symm.mul qp.symm).symm
  exact ⟨((b.mul s.2.symm).symm.mul (qS.symm.mul c).symm).symm,
    by rw [hull_mul_congr_of_sep e wz.symm v, v.commute, hull_mul_congr_of_sep f v.symm y, y.commute, s.2.commute.mul_mul_mul_comm]⟩

theorem rank (h : Rep k X S) : ∃ r > 0, X.rank = r * tail K 1 S ∧ ∀ Λ > 0, tail K Λ S = tail K 1 S * (X.hull k Λ / Λ) := by
  obtain ⟨z, p, n, r, a, e⟩ := h
  have t {Λ} (l : 0 < Λ) : tail K Λ {z} = ‖p‖ * tail K Λ S := ((tail_mono e.le).antisymm (tail_mono e.ge)).trans (tail_mul_const l a)
  have s : X.rank = ‖p‖ * tail K 1 S := by rw [← t one_pos, tail_one_eq (z := z) (subset_span (by simp)) (by simp), r.rank]
  exact ⟨_, norm_pos_iff.2 n, s, fun Λ l => mul_left_cancel₀ (norm_ne_zero_iff.2 n) (by rw [← t l, r.tail l, s, mul_assoc])⟩

theorem tail_eq (h : Rep k X S) (p : 0 < Λ) : tail K Λ S = tail K 1 S * (X.hull k Λ / Λ) := have ⟨_, _, _, h⟩ := h.rank; h Λ p

theorem «over» (h : Rep k X S) (m : x ∈ S) (n : x ≠ 0 := by exact one_ne_zero) : X.Over k ⊤ := by
  obtain ⟨r, p, e, -⟩ := h.rank
  obtain ⟨_, _, -, z, -⟩ := h
  refine ⟨z.source, trivial, e ▸ mul_pos p ?_⟩
  grw [← tail_mono (finsetSpan_mono (Finset.singleton_subset_iff.2 m)), tail_one_eq (z := x) (subset_span (by simp)) (by simp)]; simpa

end Rep

theorem exists_rep_of_rank (o : X.Over k ⊤) {m : ℕ} (r : X.rank = (m : ℝ)⁻¹) : ∃ S, Rep k X S ∧ 1 ∈ S := by
  have : NeZero m := ⟨fun e => o.pos.ne' (by simp [r, e])⟩
  obtain ⟨E, mul, sum, rank⟩ := exists_matrix_units K (Fin m)
  obtain ⟨z, γ, real, fix, id⟩ : ∃ z γ, Realises k X z ∧ ι (E 0 0) * z = z ∧ z * ι γ = ι (E 0 0) := by
    obtain ⟨c, n⟩ := exists_range k o.source
    obtain ⟨x, a⟩ := exists_ker X.kernel
    have e : X = sys (ι c).range x.ker := by simp [n, a]
    rw [e, Sys.rank_sys, exc_range_ker_eq_norm_mul] at r
    obtain ⟨γ, l⟩ := exists_rank_mul_const («K» := K) (x * ι c) (ι (E 0 0))
    obtain ⟨w, u⟩ := exists_cancel (l.trans (by simp [r, rank]))
    have id : ι (E 0 0) * w * (x * ι c) * ι (γ * E 0 0) = ι (E 0 0) := by simp only [mul_assoc, map_mul] at u ⊢; rw [u, ← map_mul, mul]; simp
    refine ⟨_, _, ⟨x, c, e, (eq_of_le_of_rk_le (ker_le_mul ..) ?_).symm⟩, by simp [← mul_assoc, ← map_mul, mul], id⟩
    grw [Op.rk_ker, Op.rk_ker, r, ← rank_mul_le_left _ (ι (γ * E 0 0)), id]; simp [rank]
  let s (i : Fin m) := ι (E i 0) * z
  have mem i : s i ∈ sp K (.image s .univ) := subset_span (by simp)
  refine ⟨insert 1 (.image s .univ), .congr (S := .image s .univ) ?_ ?_, by simp⟩
  · obtain ⟨g, a⟩ := exists_apart_copy E (z, E)
    have c i j : ι (g • E i j) ⫫ z := (ι).apart (((apart_prod.1 a).1.apply i).apply j)
    have d i j a' b : ι (g • E i j) ⫫ ι (E a' b) := (ι).apart ((ι).apart (((((apart_prod.1 a).2.apply i).apply j).symm.apply a').apply b)).symm
    have b i j l : s l ⫫ ι (g • E i j) := (d ..).symm.mul (c ..).symm
    have mul' i j l n : ι (g • E i j) * ι (g • E l n) = if j = l then ι (g • E i n) else 0 := by rw [← map_mul, ← smul_mul', mul]; split_ifs <;> simp
    refine ⟨∑ i, s i * ι (g • E 0 i), g • E 0 0, norm_ne_zero_iff.1 (by simp [rank, NeZero.ne]), ?_, by simpa [Sep, -map_smul] using b 0 0, le_antisymm ?_ ?_⟩
    · refine real.imp fun _ => .imp fun _ => .imp_right (Eq.trans (le_antisymm ?_ ?_))
      · convert ker_le_mul (∑ j, ι (g • E j 0) * ι (E 0 j)) _
        have t i j : ι (E 0 j) * s i = if j = i then z else 0 := by rw [← mul_assoc, ← map_mul, mul]; split_ifs <;> simp [fix]
        simp only [Finset.sum_mul_sum, mul_assoc, ← mul_assoc (ι (E 0 _)), t, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          (c ..).commute.left_comm, mul', ← Finset.mul_sum, ← map_sum, ← Finset.smul_sum, sum]
        simp
      · simpa only [Finset.sum_mul, mul_assoc, (b ..).commute.eq] using ker_le_mul (∑ i, ι (g • E 0 i) * ι (E i 0)) z
    · refine finsetSpan_le.2 fun _ e => Finset.mem_singleton.1 e ▸ sum_mem fun i m => ?_
      convert Submodule.smul_mem _ (op (g • E 0 i)) (subset_span (Finset.mul_mem_mul (Finset.mem_image_of_mem s m) (Finset.mem_singleton_self _))) using 1
      simp [mul_assoc, mul', -map_smul]
    · exact finsetSpan_le.2 (Finset.forall_mem_image₂.2 (Finset.forall_mem_image.2 fun i _ _ e => (mem_finsetSpan_singleton k).2
        ⟨g • E i 0, by simp [Finset.sum_mul, mul_assoc, mul', -map_smul, Finset.mem_singleton.1 e]⟩))
  · rw [sp, sp, Finset.coe_insert, Submodule.span_insert_eq_span]
    rw [← map_one ι, ← sum, map_sum]
    refine sum_mem fun i _ => ?_
    convert Submodule.smul_mem _ (op (γ * E 0 i)) (mem i)
    rw [smul_eq, unop_op, map_mul, mul_assoc, ← mul_assoc z, id]; simp [← map_mul, mul]

theorem exists_rep (o : X.Over k ⊤) : ∃ Q S, Sys.Over Q k k ∧ Rep k (X * Q) S ∧ 1 ∈ S := by
  obtain ⟨m, l⟩ := exists_nat_one_div_lt o.pos
  have p : 0 < 1 / (m + 1) / X.rank := div_pos (by positivity) o.pos
  obtain ⟨e, -, r⟩ := exists_idempotent K p.le ((div_le_one o.pos).2 l.le)
  have q : (sys (ι e).range ⊥).Over k k := Sys.over_sys.2 ⟨const_range k e, k.bot, by simpa [r] using p⟩
  exact ⟨_, (exists_rep_of_rank (o.mul q.top) (m := m + 1) (by simp [r, mul_div_cancel₀, o.pos.ne'])).imp fun _ h => ⟨q, h⟩⟩

end Grand.Volume
