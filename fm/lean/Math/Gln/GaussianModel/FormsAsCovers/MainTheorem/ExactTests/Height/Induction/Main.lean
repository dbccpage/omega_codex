import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Induction.CoordinateRestriction

noncomputable section
namespace FormsAsCovers.Summit.Height
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors)
variable {P I : Type} [Divisors P] {k j : ℕ} {S : Scope P I} {c K : ℝ} {G y : P → ℝ} {g : P → Matrix (Fin k) (Fin k) ℂ} {Θ : Tests.Poly P}
  {F : Flags c S.z S.W {q | 0 < G q} g Θ} {N : Fin k → Fin k → I → P → ℂ}

namespace Step
open Filter Finset Scope
open Real (exp exp_pos)
variable {s : Finset (Fin k)} {n : Fin k} {e : ℝ} {D : ℕ → P → ℝ} (h : F.Frozen N y) (d : G ∈ (whole P).Div) (on : ∀ n q, 0 < S.Δ n q → S.z q < G q)

theorem dominant {a b q} (x : a ∈ s) (y : b ∈ s) (ne : a ≠ b) (p : 0 < G q) : F.x s q - F.x (s.erase a) q ≤ S.z q ∨ F.x s q - F.x (s.erase b) q ≤ S.z q := by
  have na : (s.erase a).Nonempty := ⟨b, mem_erase.2 ⟨ne.symm, y⟩⟩; have nb : (s.erase b).Nonempty := ⟨a, mem_erase.2 ⟨ne, x⟩⟩
  obtain z | z := (z_nonneg (S := S) q).eq_or_lt'
  · obtain ⟨j, m, e⟩ := exists_mem_eq_sup' ⟨a, x⟩ fun j => F.x {j} q
    rw [z, sub_nonpos, sub_nonpos, F.x_max p z ⟨a, x⟩, e, F.x_max p z na, F.x_max p z nb]
    exact (ne.ne_or_ne j).imp (fun o => le_sup' (fun j => F.x {j} q) (mem_erase.2 ⟨o.symm, m⟩)) fun o => le_sup' (fun j => F.x {j} q) (mem_erase.2 ⟨o.symm, m⟩)
  by_contra! big
  have two {t} (ne : Finset.Nonempty t) (lt : S.z q < F.x s q - F.x t q) : 2 * ∑ j ∈ t, ‖F.α q j‖ ^ 2 < ∑ j ∈ s, ‖F.α q j‖ ^ 2 := by
    rw [← sqLen_part, ← sqLen_part, ← lt_div_iff₀ (part_pos ne fun j => ((F.ne p z).2 j).1), ← exp_plane p z ⟨a, x⟩ ne]
    exact (Real.add_one_le_exp _).trans_lt' (by linarith [(one_lt_div z).2 lt])
  linarith [two na big.1, two nb big.2, add_sum_erase s (‖F.α q ·‖ ^ 2) x, single_le_sum (f := (‖F.α q ·‖ ^ 2)) (by simp) (mem_erase.2 ⟨ne, x⟩)]

include h on

theorem exists_log (ne : s.Nonempty) : ∃ f ∈ S.coords, S.HasLog f ∧ S.co f = ∑ j ∈ s, S.co (N j j) := by
  have div : s.sup' ne F.X ∈ (whole P).Div := sup'_induction ne F.X (fun _ a _ b => Tests.Space.sup_div a b) fun j _ => F.div_X j
  refine HasNearValues.log (φ := fun _ q => ∑ j ∈ s, share F j q) (by simpa using HasNearValues.sum (s := s) (is_share h)) (clampToLevel_mem (moderate_const (sub_mem div h.div))).2.2.1 (#s * 4) ?_
  filter_upwards [rough h on, beyond (8 * S.l ·)] with ⟨i, q⟩ near far z
  obtain ⟨a, ma, top⟩ := exists_mem_eq_sup' ne (F.X · q)
  have tail := Real.exp_le_exp.2 (show -(S.W q / S.z q) / 2 ≤ -4 * S.l i by linarith [(lt_div_iff₀ z).2 far])
  have less j := And.intro (share_mem F j q).1 (mul_le_of_le_one_left (share_mem F j q).1 (show exp (-S.l i) ≤ 1 by simp))
  rw [per_clampToLevel z, per, Pi.sub_apply, Finset.sup'_apply, top, min_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h.le a q)) z.le), abs_of_nonneg (sum_nonneg fun j _ => (less j).1), Real.exp_monotone.map_max]
  refine ⟨(sum_le_card_nsmul _ _ _ fun j m => ?_).trans_eq ((nsmul_eq_mul ..).trans (mul_assoc ..).symm), ?_⟩
  · have := Real.exp_le_exp.2 (div_le_div_of_nonneg_right (sub_le_sub_right ((le_sup' (F.X · q) m).trans_eq top) (y q)) z.le)
    linarith [abs_le.1 (near j z), less j, le_max_left (exp ((F.X a q - y q) / S.z q)) (exp (-4 * S.l i)), le_max_right (exp ((F.X a q - y q) / S.z q)) (exp (-4 * S.l i))]
  have := single_le_sum (fun j _ => (less j).1) ma; have := Real.exp_le_exp.2 (show -4 * S.l i ≤ (-S.l i : ℝ) by linarith [(S.l i).cast_nonneg (α := ℝ)])
  apply max_le <;> linarith [abs_le.1 (near a z), less a, exp_pos (-S.l i)]

include d

set_option maxHeartbeats 400000 in
theorem Close.step (grows : S.Δ ∈ growing P) (pos : 0 ≤ S.Δ) (w : Close F y (insert n s) e D) (ne : s.Nonempty) (off : n ∉ s)
    (fair : ∀ᶠ x in S.filter, 2 * (F.x (insert n s) x.2 - F.x s x.2) ≤ e * (S.l x.1 * S.z x.2 + D (S.l x.1) x.2))
    (side : (∀ l p, 0 < S.Δ l p → F.η p - F.X n p < S.W p) ∨ ∀ l p, 0 < S.Δ l p → S.W p - (F.η p - F.X n p) < e * D l p)
    (ih : ∀ E ∈ growing P, 0 ≤ E → E ≤ S.Δ → Close (S := S.restrict E) F y s (e / 8) E → ∀ j, #s ≤ j + 1 → total (S := S.restrict E) F N y s j = 0) (le : #s ≤ j + 1) :
    total F N y (insert n s) (j + 1) = 0 := by
  obtain ⟨⟨η, shows, small⟩, shell, -, trace⟩ := And.intro h.shows (w.ring h on (insert_nonempty ..))
  have eq : S.cl η = S.cl fun _ => y := sub_eq_zero.1 ((map_sub ..).symm.trans (cl_small (sub_mem shows.2 (moderate_const h.div)) small))
  have sp := split on ne subset_rfl off (eq ▸ holo d on shows ·) trace shell (exists_log h on ne)
  have mix (N : Matrix _ _ S.C) : mixed S.greens.a ((rows F s).submatrix Subtype.val Subtype.val) ((N.submatrix (last s n) (last s n)).submatrix some some) = _ :=
    mixed_rows (F := F) on ne subset_rfl (sum_coe_sort _) N
  rw [total, ← mixed_rows on (insert_nonempty ..) subset_rfl (sum_last off)]
  obtain flat | far := side
  · have mB : (fun _ => F.X n - y) ∈ growing P := moderate_const (sub_mem (F.div_X n) h.div)
    refine (sp.near mB (fun _ => sub_nonpos.2 (h.le n)) (w.bound h on ne off fair) ((is_share h n).near (tiny_of_exp one_pos 2 0 ?_))
      (.imp (fun _ => .imp_right <| .imp_left (·.trans <| (sum_rows on ne subset_rfl (fun x a b => x * S.co (N b a)) (by simp)).symm.trans (by simp only [← sum_coe_sort s]; rfl)))
        ((is_defect h on ne).near (tiny_of_exp (div_pos w.pos four_pos) 5 0 (by simpa [-Complex.ofReal_exp, ← Complex.ofReal_sub, per] using w.shell h on ne off fair))))
      (by rw [← map_add]; simpa [Pi.add_def] using cl_flat (S := S) (Z := {q ∈ {q | 0 < G q} | F.η q - F.X n q < S.W q}) (F.div_X n) (fun l p k => ⟨(z_nonneg _).trans_lt (on l p k), flat l p k⟩) (F.flat_X n).1 (F.flat_X n).2)
      (by simpa using le) ?_).trans (projective d on ne off _ le)
    · filter_upwards [rough h on, beyond (2 * S.l ·)] with ⟨i, q⟩ near far z
      have := (near n z).trans (add_le_add (mul_le_of_le_one_right (by positivity) (share_mem F n q).2) (Real.exp_le_exp.2 (show _ ≤ (-S.l i : ℝ) by linarith [(lt_div_iff₀ z).2 far])))
      simp [-Complex.ofReal_exp, ← Complex.ofReal_sub, per, abs_sub_comm (share ..)]; linarith [exp_pos (-S.l i)]
    rw [mix]
    exact (total_res h _).trans (ih _ (growing_inf grows (growing_sup (sub_mem (level_mem _) (add_mem mB sp.top_mem)) (zero_mem _))) (le_inf pos le_sup_right) inf_le_left
      (w.next h on ne off fair inf_le_left (.of_forall fun x p => (mul_le_of_le_one_left p.le w.one).trans (min_le_right ..))) j le)
  have next : Close F y s (e / 8) S.Δ := w.next h on ne off fair le_rfl <| by
    filter_upwards [w.band, fair, close h on, edge on, beyond (16 * S.l ·)] with ⟨i, q⟩ band fair near p big pos
    have top : F.x {n} q ≤ F.x (insert n s) q := (z_nonneg (S := S) q).eq_or_lt'.elim (fun z => plane_insert (F := F) p z ne ▸ le_max_left ..) fun z => by
      rw [F.x_eq p z (singleton_nonempty n), F.x_eq p z (insert_nonempty ..)]; gcongr
      exacts [part_pos (singleton_nonempty n) fun j => ((F.ne p z).2 j).1, by simp [sqLen_part, off]; positivity]
    have pl := mul_nonneg (S.l i).cast_nonneg (z_nonneg (S := S) q); have less := mul_le_mul_of_nonneg_left (w.le (S.l i) q) w.pos.le; have := mul_pos w.pos pos
    have : Step.top S (F.x {n} - F.x s) (S.l i) q ≤ S.W q / 8 := max_le (by dsimp [level] at fair ⊢; linarith [mul_le_of_le_one_left pl w.one]) (by dsimp; linarith)
    exact le_max_of_le_left (by dsimp [level]; linarith [far _ _ pos, neg_abs_le (y q - F.η q), near.1])
  obtain ⟨shell, last, -⟩ := next.ring h on ne
  exact sp.far (moderate_const h.div) rfl (last n off) (.trans (by simp only [← sum_coe_sort s]; rfl) ((sum_rows on ne subset_rfl (fun x a b => x * S.co (N b a)) (by simp)).trans shell))
    (by simpa using le) fun i big => by rw [mix]; exact ih _ grows pos le_rfl next i (by omega)

theorem vanish (s : Finset (Fin k)) (ne : s.Nonempty) : ∀ E ∈ growing P, 0 ≤ E → E ≤ S.Δ → Close (S := S.restrict E) F y s e E → ∀ j, #s ≤ j + 1 → total (S := S.restrict E) F N y s j = 0 := by
  induction s using strongInduction generalizing e with | H s ih =>
  intro E grows pos le w j rank
  have on' {D} (le : D ≤ S.Δ) n q (p : 0 < D n q) := on n q (p.trans_le (le n q))
  obtain ⟨n, rfl⟩ | two := ne.exists_eq_singleton_or_nontrivial
  · exact eq_zero_of_bot (w.single (frozen_res h le) (on' le)) _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < j by have := one_lt_card_iff_nontrivial.2 two; omega)
  obtain ⟨a, ma, b, mb, apart⟩ := id two
  have pe := w.pos
  refine cut (S := S.restrict E) grows pos (sub_mem (add_mem (level_mem (S := S) 1) grows) (moderate_const (Submodule.smul_mem _ (2 / e) (sub_mem (F.div_x s) (F.div_x (s.erase a))))))
    fun E₁ grows pos le₁ side => (total_res (frozen_res h le) le₁).trans ?_
  obtain ⟨n, mem, fair⟩ : ∃ n ∈ s, ∀ᶠ x in (S.restrict E₁).filter, 2 * (F.x s x.2 - F.x (s.erase n) x.2) ≤ e * (S.l x.1 * S.z x.2 + E (S.l x.1) x.2) := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, level, one_mul, sub_pos, sub_lt_comm (c := E _ _), add_sub_cancel_right, div_mul_eq_mul_div, div_lt_iff₀' pe, lt_div_iff₀' pe] at side
    refine side.elim (fun k => ⟨a, ma, inside.mono fun x p => (k _ _ p).le⟩) fun k => ⟨b, mb, ?_⟩
    filter_upwards [inside, edge (S := S.restrict E₁) (on' (le₁.trans le)), late (2 / e)] with x pos p big
    replace big := mul_le_mul_of_nonneg_right ((div_le_iff₀ pe).1 big) (z_nonneg (S := S) x.2)
    obtain one | one := dominant (F := F) ma mb apart p <;> linarith [k _ _ pos, mul_pos pe (pos.trans_le (le₁ _ _))]
  refine cut (S := S.restrict E₁) grows pos (moderate_const (Submodule.smul_mem _ e⁻¹ (sub_mem (neg_mem_iff.1 (Tests.Space.mem_div (Y := whole P) S.concave)) (sub_mem F.div_η (F.div_X n)))))
    fun E₂ grows pos le₂ side => (total_res (frozen_res h (le₁.trans le)) le₂).trans ?_
  have all := le₂.trans (le₁.trans le)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.2 pe), sub_pos, inv_mul_lt_iff₀ pe] at side
  have := @Close.step _ _ _ _ j (S.restrict E₂) _ _ _ _ _ F N (s.erase n) n e E (frozen_res h all) d (on' all) grows pos
  rw [insert_erase mem] at this
  exact this (w.res (le₂.trans le₁)) two.erase_nonempty (notMem_erase _ _) (filter_res le₂ fair) (side.imp_right fun k l p q => (k l p q).trans_le (mul_le_mul_of_nonneg_left (le₁ l p) pe.le))
    (fun E g p le => ih _ (erase_ssubset mem) two.erase_nonempty E g p (le.trans all)) (by rw [card_erase_of_mem mem]; omega)

end Step

open Step in
theorem Flags.Frozen.chern_eq_zero (h : F.Frozen N y) (two : 2 ≤ k) (d : G ∈ (whole P).Div) (grows : S.Δ ∈ growing P) (pos : 0 ≤ S.Δ) (one : 1 ≤ K)
    (on : ∀ n q, 0 < S.Δ n q → S.z q < G q ∧ S.Δ n q ≤ K * S.W q) (le : k ≤ j + 1) :
    PowerSeries.coeff j (chern (S.greens.a 1) (S.cl fun _ => F.x .univ) (S.cl fun _ => y)
      (mixed S.greens.a (.of fun a b => S.co fun _ => F.A .univ a b) (.of fun a b => S.co (N a b)))) = 0 := by
  have pK := one_pos.trans_le one; have inner n q p := (on n q p).1
  have band : ∀ᶠ x in S.filter, 0 < (8 * K)⁻¹ * S.Δ (S.l x.1) x.2 ∧ 8 * ((8 * K)⁻¹ * S.Δ (S.l x.1) x.2) ≤ S.W x.2 :=
    inside.mono fun x p => ⟨by positivity, by grw [(on _ _ p).2]; exact le_of_eq (by field_simp)⟩
  refine vanish (e := (8 * K)⁻¹) h d inner .univ ⟨⟨1, two⟩, by simp⟩ S.Δ grows pos le_rfl ⟨by positivity, inv_le_one_of_one_le₀ (by linarith), le_rfl, band.mono fun _ => And.right, ?_, ?_⟩ j (by simpa)
  · filter_upwards [band, Step.edge inner, beyond (2 * (8 * K)⁻¹ * S.l ·),
      deep (S := S) (q := fun _ q => 0 < G q → 0 < S.z q → defect F .univ q ≤ Real.exp (-(S.W q / S.z q))) fun _ => F.edge.mono fun _ k q _ d p z => by
        rw [defect, part_univ]; exact div_le_of_le_mul₀ (mul_nonneg zero_le_sqLen zero_le_sqLen) (Real.exp_nonneg _) (k q p z d)] with x band p big le z
    refine ⟨(le p z).trans (Real.exp_le_exp.2 (neg_le_neg ((le_div_iff₀ z).2 ?_))), by simp⟩
    rw [mul_assoc, add_mul, per, div_mul_cancel₀ _ z.ne']; dsimp only; linarith
  filter_upwards [band, Step.edge inner, Step.close h inner] with x band p near z
  exact ⟨by simp, fun j _ lt => by simpa using F.twice p z j (by linarith [near.2 z])⟩

end FormsAsCovers.Summit.Height
