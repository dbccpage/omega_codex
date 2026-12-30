import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ConeSlicing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Finset FormsAsCovers.Language Transport Transport.Frame Robustness.Ranks
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Language.Thick (coh)

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Ring R] [BigLength R] {A : Rich 𝔸} {Z M N : GrMod 𝒜 (Spaces R)} {X : 𝔸.Mod R} {a b g h : G} {x θ : ℝ} {s : B}

theorem len_near (u : M ⟶ N) (a) : |len (M.obj a) - len (N.obj a)| ≤ isoError (u.app a) := by
  rw [isoError_eq, abs_le]; constructor <;> linarith [rank_le_src (u.app a), rank_le_tgt (u.app a)]

def miss (M : GrMod 𝒜 (Spaces R)) (a b : G) (s : B) : ℝ := len (M.obj b) - rank (M.act a b s)

theorem miss_near (u : M ⟶ N) (a b s) : |miss M a b s - miss N a b s| ≤ isoError (u.app a) + isoError (u.app b) := by
  have p := rank_frobenius (u.app a) (𝟙 _) (N.act a b s); have q := rank_frobenius (M.act a b s) (𝟙 _) (u.app b); have l := rank_comp_le_left (M.act a b s) (u.app b)
  simp only [Category.comp_id, Category.id_comp, rank_id, u.comm] at p q l
  simp only [miss, isoError_eq, abs_le]
  constructor <;> linarith [rank_le_src (u.app a), rank_le_tgt (u.app a), rank_le_src (u.app b), rank_le_tgt (u.app b), rank_comp_le_right (u.app a) (N.act a b s)]

theorem lossAt_le_irreg : lossAt a b s X ≤ isoError ((coh 0 X).act a b s) + (irreg X a + irreg X b) :=
  hasSum_le (fun j => by
    obtain rfl | n := eq_or_ne j 0
    · simp
    simp only [n, ↓reduceIte, isoError_eq]; linarith [rank_nonneg ((coh j X).act a b s)]) (hasSum_lossAt ..) ((hasSum_ite_eq 0 _).add ((hasSum_irreg ..).add (hasSum_irreg ..)))

theorem loss_le_miss (am : IsAmple A h) (m : θ ∈ Set.Icc 0 1) (d : Dom A (θ • h) g)
    (l : ∀ n ≤ r, miss (coh 0 X) (n • h + a) (n • h + g + a) s + (irreg X (n • h + a) + irreg X (n • h + g + a)) ≤ x) :
    loss h g s ((tw 𝔸 R a).obj X) ≤ (r + 1) * (2 * x + cost r r * Frame.slope r * (θ * size h ((tw 𝔸 R a).obj X))) := by
  rw [loss_eq_sum]
  refine (sum_le_card_nsmul _ _ _ fun n k => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, Nat.cast_succ])
  rw [mem_range_succ_iff] at k
  have e := abs_tw_le am (ζ := fun X : 𝔸.Mod R => X.obj.chi (n • h)) (Axes.chi_additive 𝔸 R _) (cost_twist_constant_pos r r).le (fun X => (abs_chi_le_row ..).trans
    (row_le am.nef ((Dom.of_abs (x := n) am.nef (by simpa)).congr rfl) X)) m.1 m.2 d ((tw 𝔸 R a).obj X)
  simp only [chi_shift] at e; unfold miss at l
  grw [lossAt_tw, lossAt_le_irreg, isoError_eq]
  linarith [l n k, (abs_le.1 e).1, (abs_le.1 (abs_chi_le X (n • h + a))).1, (abs_le.1 (abs_chi_le X (n • h + g + a))).2]

theorem size_le_len (l : ∀ n ≤ r, len ((coh 0 X).obj (n • h + a)) + irreg X (n • h + a) ≤ x) : size h ((tw 𝔸 R a).obj X) ≤ (r + 1) * x := by
  rw [size_eq_sum]
  exact (sum_le_card_nsmul _ _ x fun n k => by simpa [irreg, Tests.Mods.row_tw] using l n (mem_range_succ_iff.1 k)).trans_eq (by simp)

theorem le_twist {μ : 𝔸.Mod R → ℝ} {K : ℝ} (m : IsSize μ) (nef : h ∈ A.nef) (d : Dom A (K • h) a) : total μ h X ≤ cost r K * total μ h ((tw 𝔸 R a).obj X) :=
  ((m.total h).iso (Shear.twAdd (add_neg_cancel a) X ≪≫ Shear.twZero rfl X)).ge.trans (m.total_tw nef d.neg _)

theorem size_le_rows {K : ℝ} (nef : h ∈ A.nef) (d : Dom A (K • h) a) (l : ∀ n ≤ r, len ((coh 0 X).obj (n • h + a)) + irreg X (n • h + a) ≤ x) :
    size h X ≤ cost r K * (r + 1) * x := by
  have := cost_twist_constant_pos r K
  grw [mul_assoc, ← size_le_len l, size_eq]; exact le_twist (isSize_row 0) nef d

irreducible_def nearRegularLossBoundCost (r : ℕ) (K : ℝ) : ℝ := cost r K * (r + 1) * (2 + cost r r * Frame.slope r * cost r K)

theorem nearRegularLossBoundCost_pos (r K) : 0 < nearRegularLossBoundCost r K := by have := cost_twist_constant_pos r K; have := cost_twist_constant_pos r r; have := slope_pos r; rw [nearRegularLossBoundCost_def]; positivity

theorem loss_le_rows {K : ℝ} (am : IsAmple A h) (m : θ ∈ Set.Icc 0 1) (d : Dom A (θ • h) g) (e : Dom A (K • h) a)
    (l : ∀ n ≤ r, miss (coh 0 X) (n • h + a) (n • h + g + a) s + (irreg X (n • h + a) + irreg X (n • h + g + a)) ≤ x) (p : 0 ≤ x := by positivity) :
    loss h g s X ≤ nearRegularLossBoundCost r K * (x + θ * size h X) := by
  have := cost_twist_constant_pos r K; have := cost_twist_constant_pos r r; have := slope_pos r; have := m.1; have := size_nonneg h X
  grw [loss_eq, le_twist (isSize_lossAt ..) am.nef e, ← loss_eq, loss_le_miss am m d l, size_tw am.nef e, nearRegularLossBoundCost_def, ← sub_nonneg]
  ring_nf; positivity

theorem exists_middle (r : ℕ) [NeZero r] : ∃ p : ℕ, ∀ q : ℕ, ∃ N : ℕ, ∃ C ≥ 1, ∀ (i : Frame.Case r) {h c η} {X : i.𝔸.Mod i.c.R}, IsAmple i.A h →
    (∀ n ∈ Icc 1 N, irreg X (n • h) ≤ η) → c - p • h ∈ i.A.nef → q • h - c ∈ i.A.nef → irreg X c ≤ C * η := by
  obtain ⟨p, -, C, C1, first⟩ := exists_range r 1
  refine ⟨p, fun q => ?_⟩
  obtain ⟨N, _, D, D1, second⟩ := exists_range r (q + 1)
  have := cost_twist_constant_pos r q
  refine ⟨p + N, cost r q * (C * C + D * D) + 1, le_add_of_nonneg_left (by positivity), fun i h c η X am reg a b => ?_⟩
  obtain ⟨⟨σ, s⟩, τ, t⟩ := And.intro (first i am) (second i am)
  have d : Dom i.A ((q : ℝ) • h) c := (Dom.of_nef (by simpa using add_mem a (nsmul_mem am.nef p)) b).congr (by module) rfl
  have le {J n} (z : 0 ∉ J) (m : n ∈ Icc 1 (p + N)) : side J X (n • h) ≤ η := (hasSum_le (fun j => by
    by_cases k : j ∈ J; exacts [by simp [k, ne_of_mem_of_not_mem k z], by simp only [Set.indicator_of_notMem k]; exact ite_nonneg le_rfl (len_nonneg _)]) (hasSum_side ..) (hasSum_irreg ..)).trans (reg n m)
  have sum : irreg X c = side (.Ioi 0) X c + side (.Iio 0) X c := (hasSum_irreg ..).unique <| ((hasSum_side ..).add (hasSum_side ..)).congr_fun fun j => by
    simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio]; split_ifs <;> first | omega | simp
  grw [sum, side_ext (σ.isExt (1 / 10) X) (.Ioi 0), side_ext (τ.isExt (-(1 / 10)) X) (.Iio 0), side_eq_zero (J := .Ioi 0) fun j => s.no_pos (σ.below_lo ..).mono a,
    side_eq_zero (J := .Iio 0) (t.clean (τ.above_hi (-(1 / 10)) X).mono (by convert add_mem b am.nef using 1; module)), side_le_row, side_le_row, row_le am.nef d, row_le am.nef d,
    s.le_mass (σ.hi _ X), t.le_mass, s.hi_le fun n m => le (by simp) (by grind), t.lo_le fun n m => le (by simp) (by grind)]
  linarith [(irreg_nonneg ..).trans (reg 1 (by grind))]

theorem exists_back (r n : ℕ) : ∃ C ≥ 0, ∀ {G : Type} [AddCommGroup G] {h c : G} {f : G → ℝ} {x}, op h ((.X - .C 1) ^ (r + 1)) f = 0 →
    (∀ j ≤ r, |f (c + (j + n) • h)| ≤ x) → |f c| ≤ C * x := by
  obtain ⟨u, deg, a, e⟩ := exists_quot r (p := .X ^ n) (by simp) 1
  refine ⟨∑ j ∈ range (r + 1), |u.coeff j|, by positivity, fun {G} _ h c f x z l => ?_⟩
  have k : op h (u * .X ^ n - 1) f = 0 := by rw [e, mul_comm, map_mul]; exact (congrArg (op h a) z).trans (map_zero _)
  rw [u.as_sum_range' _ deg, sum_mul, map_sub, map_sum] at k
  replace k : ∑ j ∈ range (r + 1), u.coeff j * f (c + (j + n) • h) = f c := by simpa [sub_eq_zero, op_monomial] using congrFun k c
  grw [← k, abs_sum_le_sum_abs, sum_mul]
  exact sum_le_sum fun j m => by grw [abs_mul, l j (mem_range_succ_iff.1 m)]

end FormsAsCovers.Summit.Far.Tame
