import Gln.GaussianModel.AllRanks.Growth.Entropy
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.SubmodularExcess
import Gln.GaussianModel.AllRanks.CountingFunctions.Ruzsa
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture

noncomputable section
namespace FormsAsCovers.Powers.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Finset
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k : SubField Ω} {E X Y V : Sys Ω} {n a c Λ : ℝ}

theorem hull_le_sub (x : X.Over k ⊤) (s : Y.IsSub k X) (l : 0 ≤ Λ) : X.rank * X.hull k Λ ≤ X.size - Y.size + Λ * Y.rank := by
  rw [← x.raw_eq_rank_mul_hull]
  obtain ⟨C, N, A, c, le, rfl, rfl⟩ := s
  rw [Sys.raw_sys_eq_unnormalisedHull]; simpa [exc, le] using rawHull_le (N := N) (A := A) l c

theorem exists_sub (x : X.Over k ⊤) (l : 0 ≤ Λ) (h : X.rank * X.hull k Λ < c) : ∃ Y : Sys Ω, Y.IsSub k X ∧ X.size - Y.size + Λ * Y.rank < c := by
  contrapose! h
  rw [← x.raw_eq_rank_mul_hull]
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  rw [Sys.raw_sys_eq_unnormalisedHull]
  exact le_unnormalisedHull_of_le (Sys.over_sys.1 x).1 l fun C c le => by simpa [exc, le] using h _ (Sys.isSub_sys c le A)

theorem hull_map_le {k' : SubField Ω'} (σ : SitedFieldEmbedding Ω Ω') (c : ∀ C : Ω.Sub Unit, k C → k' (σ C)) (X : Sys Ω) (l : 0 ≤ Λ) :
    (sysMap σ X).hull k' Λ ≤ X.hull k Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  rw [sysMap_sys, Sys.hull_sys, Sys.hull_sys, Emb.excess_hom_eq]
  exact div_le_div_of_nonneg_right (le_rawHull fun C m => by simpa using rawHull_le (N := σ N) (A := σ A) l (c C m)) (by simp)

structure IsCell (k : SubField Ω) (E : Sys Ω) (n : ℝ) : Prop where
  «over» : E.Over k ⊤
  size : E.size = n * E.rank
  fair {X : Sys Ω} : X.IsSub k E → X.size ≤ n * X.rank

theorem isCell_top {K : Ω.Sub Unit} (e : n * (1 - rk K) = 1) (h : ∀ N, k N → rk N ≤ n * exc N K) : IsCell k (sys ⊤ K) n := by
  refine ⟨Sys.over_sys.2 ⟨k.top, trivial, ?_⟩, by simp [Lower.excess_top_eq_card_sub_rk, e], ?_⟩
  · simpa [Lower.excess_top_eq_card_sub_rk] using (sub_nonneg.2 (rk_le_one K)).lt_of_ne' (right_ne_zero_of_mul_eq_one e)
  rintro _ ⟨C, N, A, c, -, rfl, e⟩
  obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 e
  simpa using h _ (k.perm_mem g c)

theorem exc_le_mul_of_conjugates_inf_bot {n : ℕ} {K B N : Ω.Sub Unit} (σ : ℕ → SitedFieldEmbedding Ω Ω) (i : Indep K B) (b : ∀ j, σ j B = B) (c : ∀ j, σ j N = N)
    (bot : (range n).inf (σ · K) = ⊥) : exc N B ≤ n * exc N (K ⊔ B) := by
  obtain ⟨S, o, o'⟩ := i
  suffices On S ((range n).inf (σ · K)) ∧ exc N ((range n).inf (σ · K) ⊔ B) ≤ n * exc N (K ⊔ B) by simpa [bot] using this.2
  clear bot
  induction n with
  | zero => simp [exc]
  | succ n ih =>
    have e : exc N (σ n K ⊔ B) = exc N (K ⊔ B) := by rw [← (σ n).excess_hom_eq N (K ⊔ B), Hom.map_sup, b, c]
    replace o := (σ n).on o
    rw [range_add_one, inf_insert]
    generalize (range n).inf (σ · K) = P, σ n K = Q at *
    have r {X : Ω.Sub Unit} (x : On S X) := Indep.rk_sup ⟨S, x, o'⟩
    have : Q ⊓ P ⊔ B = (Q ⊔ B) ⊓ (P ⊔ B) := eq_of_le_of_rk_le (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) (by
      have := rk_sup_add_inf (Q ⊔ B) (P ⊔ B)
      rw [← sup_sup_distrib_right, r o, r ih.1, r (Class.sup _ o ih.1)] at this
      rw [r (Class.inf _ o ih.1)]; linear_combination this - (1 - rk B) * rk_sup_add_inf Q P)
    refine ⟨Class.inf _ o ih.1, ?_⟩
    have l := excess_inf_inf N N (Q ⊔ B) (P ⊔ B)
    rw [inf_idem] at l
    rw [this]; push_cast; linarith [ih.2]

namespace IsCell
variable (h : IsCell k E n)
include h

theorem one_le : 1 ≤ n := le_of_mul_le_mul_right (by linarith [h.size, E.rank_le_size]) h.over.pos
theorem pos : 0 < n := one_pos.trans_le h.one_le

theorem hull (l : n ≤ Λ) : E.hull k Λ = n := by
  refine le_antisymm ((Sys.hull_le_size (h.pos.le.trans l)).trans (by rw [h.size, mul_div_cancel_right₀ _ h.over.pos.ne']))
    (le_trans (not_lt.1 fun x => ?_) (Sys.hull_mono h.pos.le l))
  obtain ⟨Y, s, lt⟩ := exists_sub h.over h.pos.le (mul_lt_mul_of_pos_left x h.over.pos)
  linarith [h.fair s, h.size]

variable [Complete Ω] (r : k.Rich)
include r

theorem hull_pow_le (v : V.Over k ⊤) (few : (E * V).hull k (2 * n) < n * (1 + a)) {m : ℕ} (m0 : 0 < m) (l : 0 ≤ Λ) :
    (V ^ m).hull k Λ ≤ 3 * n + 4 * a * m ^ 2 * Λ := by
  have n0 := h.pos
  have o := h.over.mul v
  have E0 := h.over.pos
  have V0 := v.pos
  have m1 : (1 : ℝ) ≤ m := mod_cast m0
  obtain big | small := le_total 1 (2 * a * m)
  · have : 1 ≤ 4 * a * m ^ 2 := by nlinarith
    nlinarith [(v.pow m).hull_le l]
  obtain ⟨K, sub, lt⟩ := exists_sub o (by positivity) (mul_lt_mul_of_pos_left few o.pos)
  have share : K.rank ≤ a * (E.rank * V.rank) := by
    have low := hull_le_sub o sub n0.le
    have := mul_le_mul_of_nonneg_left ((h.hull le_rfl).ge.trans (mul_comm V E ▸ hull_le_mul_left r h.over v n0.le)) o.pos.le
    rw [← Sys.rank_mul]; exact le_of_mul_le_mul_left (by linarith) n0
  have a0 : 0 ≤ a := nonneg_of_mul_nonneg_left (K.rank_nonneg.trans share) (by positivity)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 + (m : ℝ)⁻¹ := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  obtain ⟨X, _, s, -, tame, -, le⟩ := Petridis.exists_tame r h.over v sub (V.rank * τ) (V.rank * τ)
  have large : E.rank ≤ 4 * m * X.rank := by
    rw [sub_self, zero_mul, add_zero] at le
    rw [Sys.rank_mul] at lt
    have : τ * (E.rank - X.rank) ≤ E.rank * (1 + a) := le_of_mul_le_mul_left (by
      grw [h.fair s, h.size] at le; linarith [mul_nonneg n0.le K.rank_nonneg]) (mul_pos V0 n0)
    rw [hτ] at this; field_simp at this; nlinarith [X.rank_nonneg]
  have X0 : 0 < X.rank := pos_of_mul_pos_right (E0.trans_le large) (by positivity)
  have x : X.Over k ⊤ := by obtain ⟨C, _, A, c, -, rfl, -⟩ := s; exact Sys.over_sys.2 ⟨c, trivial, by simpa using X0⟩
  have key (j : ℕ) : ∀ Λ ≥ 0, (X * V ^ j).hull k Λ ≤ τ ^ j * n + 4 * a * m * j * Λ := by
    induction j with
    | zero => exact fun Λ l => by simpa using (Sys.hull_le_size l).trans ((div_le_iff₀ X0).2 (h.fair s))
    | succ j ih =>
      refine fun Λ l => le_of_forall_gt_imp_ge_of_dense fun b lt => ?_
      have y := x.mul (v.pow j)
      have R0 := y.pos
      obtain ⟨Λ, rfl⟩ : ∃ Λ', Λ = τ * Λ' := ⟨Λ / τ, by field_simp⟩
      have l' := nonneg_of_mul_nonneg_right l τ0
      obtain ⟨b, rfl⟩ : ∃ b', b = τ * (b' + 4 * a * m * Λ) := ⟨b / τ - 4 * a * m * Λ, by field_simp; ring⟩
      obtain ⟨Y, s, less⟩ := exists_sub y l' (mul_lt_mul_of_pos_left (b := _) (c := b)
        ((ih Λ l').trans_lt (lt_of_mul_lt_mul_left (by push_cast [pow_succ] at lt; linarith) τ0.le)) R0)
      have t := tame _ Y (v.pow j) s _ l
      have c : k (Y * V).source := by
        obtain ⟨N, A, N', A', S, -, n, a, n', a', e, rfl⟩ := Sys.exists_pair Y V
        obtain ⟨C, _, _, c, -, rfl, -⟩ := s
        obtain ⟨g, rfl, -⟩ := sys_eq_iff.1 e.symm
        obtain ⟨u, eq, -⟩ := Sys.exists_perm (perm g C ⊓ N') (A ⊔ A')
        rw [← e, sys_mul n a n' a', eq]; exact k.perm_mem u (k.inf (k.perm_mem g c) (Sys.over_sys.1 v).1)
      have u := mul_le_mul_of_nonneg_left (Sys.hull_le c l) (Y * V).rank_nonneg
      have w : τ * Λ * (K.rank * (V ^ j).rank) ≤ τ * Λ * (a * (4 * m * X.rank * V.rank) * (V ^ j).rank) := by
        have := (v.pow j).pos; grw [share, large]
      rw [pow_succ, ← mul_assoc]
      refine le_of_mul_le_mul_left ?_ (y.mul v).pos
      replace less := mul_lt_mul_of_pos_left less (mul_pos V0 τ0)
      simp only [Sys.rank_mul] at t u less ⊢; linarith
  have three : τ ^ m ≤ 3 := hτ ▸ (Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le)
  grw [hull_le_mul_left r (v.pow m) x l, key m Λ l, three]; linarith

theorem hull_prod_le {α : Type} [Fintype α] [Nonempty α] {V : α → Sys Ω} (v : ∀ i, (V i).Over k ⊤) (few : ∀ i, (V i * E).hull k (2 * n) < n * (1 + a))
    (l : 0 ≤ Λ) : (∏ i, V i).hull k Λ ≤ 6 * n + 32 * a * Fintype.card α ^ 4 * Λ := by
  classical
  have n0 := h.pos
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Fintype.card α := ⟨_, rfl⟩
  have q1 : 1 ≤ q := hq ▸ mod_cast Fintype.card_pos
  obtain ⟨W, mix⟩ := Sys.exists_isMix (p := fun _ => q⁻¹) r.packings (fun i => (v i).pos) (fun _ => by positivity) (by simp [hq])
  have w := mix.over le_top v
  have less : (E * W).hull k (2 * n) < n * (1 + a) := by
    rw [mul_comm, mix.hull_mul r v h.over (by positivity)]
    exact (sum_lt_sum_of_nonempty univ_nonempty fun i _ => mul_lt_mul_of_pos_left (few i) (by positivity)).trans_eq (by simp [hq])
  have H0 : 0 ≤ (∏ i, V i).hull k Λ := Sys.hull_nonneg l
  have key (m : ℕ) : ∀ s : Finset α, (1 - #s * (q / (q + m))) * (∏ i, V i).hull k Λ ≤ (W ^ m * ∏ i ∈ sᶜ, V i).hull k Λ := by
    induction m with
    | zero =>
      intro s
      obtain rfl | ne := s.eq_empty_or_nonempty
      · simp
      exact (mul_nonpos_of_nonpos_of_nonneg (by simpa [hq]) H0).trans (Sys.hull_nonneg l)
    | succ m ih =>
      intro s
      have o := (w.pow m).mul (.prod (s := sᶜ) fun i _ => v i)
      have one (i) : (1 - (#s - if i ∈ s then 1 else 0) * (q / (q + m))) * (∏ i, V i).hull k Λ ≤ (V i * (W ^ m * ∏ i ∈ sᶜ, V i)).hull k Λ := by
        split_ifs with mem
        · simpa only [cast_card_erase_of_mem mem, compl_erase, prod_insert (notMem_compl.2 mem), mul_left_comm (V i)] using ih (s.erase i)
        · rw [sub_zero]; exact (ih s).trans (hull_le_mul_left r o (v i) l)
      rw [pow_succ', mul_assoc, mix.hull_mul r v o l, ← mul_sum]
      grw [← one]
      rw [← sum_mul, ← mul_assoc]
      gcongr ?_ * _
      simp only [sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, ← hq, sum_ite_mem, univ_inter, Nat.cast_succ]
      field_simp; nlinarith [(#s).cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have half : q * (q / (q + 2 * q ^ 2)) ≤ 1 / 2 := by field_simp; linarith
  have low := key (2 * Fintype.card α ^ 2) univ
  have up := h.hull_pow_le r w less (m := 2 * Fintype.card α ^ 2) (by positivity) l
  simp only [compl_univ, prod_empty, mul_one, card_univ] at low
  push_cast [← hq] at low up ⊢
  nlinarith

end IsCell
end FormsAsCovers.Powers.Cover
