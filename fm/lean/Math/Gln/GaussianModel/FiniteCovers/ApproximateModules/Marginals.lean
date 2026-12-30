import Gln.GaussianModel.FiniteCovers.ApproximateModules.MarginalPieces
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.ConditionalStates

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory GaussianFoundations.Flag Equiv Filter Finset

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y ν m : GaussianFoundations.Flag α} {η : ℝ} {N : ℕ}

theorem riemann_pair (hy : IsWeight y) (hν : IsWeight ν) (e0 : 0 < η) (n : ℕ) : η * ∑ k ∈ range n, y.meanOn (ν ((k + 1) * η)) ≤ pair y ν :=
  have mono := meanOn_mono (hy.eq_top le_rfl)
  (riemann (integrates_pair y ν) (mono.comp_antitone ν.antitone) (fun _ => by simpa using mono bot_le) (fun s l => by simp [hν.eq_top l]) e0 n).1

theorem pair_times_le [CompleteSpace α] (hy : Pos y) (hν : IsWeight ν) (hm : IsWeight m) (e0 : 0 < η) (bot : ν (N * η) = ⊥) : pair y (times ν m) ≤
    ∑ x ∈ range N, (N - x + 1) * η * pair (y.map (induce (ν ((N - x) * η)) (ν ((N - (x + 1 : ℕ)) * η)))) (m.map (induce _ _)) := by
  have mono : Monotone fun x : ℕ => ν ((N - x) * η) := fun _ _ _ => by beta_reduce; gcongr
  refine ((grades_chain mono (n := N) (by simpa) (hν.eq_top (by simp))).pair_le _ _).trans (sum_le_sum fun x mx => ?_)
  have p : (0 : ℝ) < N - x := by simpa using mx
  have w : 0 < (N - x + 1) * η := by positivity
  rw [one_mul, ← pair_smul_right _ _ w.le]
  refine (hy.map _).pair_mono (Flag.le_def.2 fun s => ?_)
  rw [Flag.smul_apply _ w, Flag.map_apply, Flag.map_apply, Between.le_def, induce_val (mono x.le_succ), induce_val (mono x.le_succ)]
  rcases le_or_gt s 0 with l | l
  · exact on_mono (le_top.trans (hm.eq_top (div_nonpos_of_nonpos_of_nonneg l w.le)).ge)
  have := RankLattice.isModular (α := α)
  refine (on_mono (times_le_sup hν hm (mul_pos p e0).le (div_pos l w).le (by field_simp; linarith))).trans ?_
  rw [on, sup_inf_assoc_of_le _ (mono x.le_succ), on]; simp

theorem sum_le_pair (hy : IsWeight y) (hν : IsWeight ν) (e0 : 0 < η) (bot : ν (N * η) = ⊥) :
    ∑ x ∈ range N, (N - x + 1) * η * (y.meanOn (ν ((N - (x + 1 : ℕ)) * η)) - y.meanOn (ν ((N - x) * η))) ≤ pair y ν + 2 * η * y.mean := by
  have k (f : ℕ → ℝ) (n : ℕ) : ∑ x ∈ range n, (N - x + 1) * η * (f (x + 1) - f x) = η * (∑ x ∈ range n, f x + (N - n + 2) * f n - (N + 2) * f 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; push_cast; ring
  grw [k fun x => y.meanOn (ν ((N - x) * η)), ← riemann_pair hy hν e0 N, ← sum_range_reflect, sum_congr rfl fun x m => by
    rw [show (N - (N - 1 - x : ℕ) : ℝ) = x + 1 by rw [sub_eq_iff_eq_add]; norm_cast; grind]]
  simp [bot, hν.eq_top le_rfl]; linarith
end

variable {K F : Lin} [Tensor K] [Tensor F] [Complete K] [Complete F] {j : SitedFieldEmbedding K F} {P : Spins} {m z : RankOneConstantFlag F} {σ : RankOneConstantFlag K} {ε a b c t t' γ : ℝ}
  {l d k : ℕ} {A A' : Finset ℕ}

omit [Complete K] in
theorem Hidden.copy (h : Hidden j ε m) (g : Perm Site) : Hidden j ε (img (perm g) m) := fun S Y ν T s c om oν ⟨A, fin⟩ sc thin => by
  obtain ⟨S, rfl⟩ : ∃ U, g '' U = S := ⟨_, g.image_preimage S⟩
  obtain ⟨Y, rfl⟩ : ∃ Z, perm g Z = Y := ⟨_, perm_perm_inv g Y⟩
  have e := Map.isEmb_ofEmb (ι := Unit) (perm g⁻¹ : Emb F F)
  have := h S Y (img (perm g⁻¹) ν) T s (Set.countable_of_injective_of_countable_image g.injective.injOn c) (by simpa [← g.image_compl] using om)
    (fun t => on_image_perm.1 (by simpa using oν t : On (g '' S) _)) ⟨A, fin.map _⟩ (sc.map _)
    fun X o => by simpa [← Hom.map_inf] using thin _ (On.image o g)
  rw [← e.meanOn, e.map_add, ← e.mean]
  simpa [show (img (perm g) m).map (.ofEmb (perm g⁻¹)) = m by ext1; simp] using this

variable (j P l σ) in
def paired (z : RankOneConstantFlag F) (k : ℕ) : ℝ := pair (img j.toEmb (marginal P l σ (range k))) z

section
variable (h : P.Exchangeable a b l σ)
include h

omit [Complete F] in
theorem pair_move (le : #A ≤ l) (π : Perm ℕ) (z) :
    pair (img j.toEmb (marginal P l σ (A.image π))) (img (perm (P.move π)) z) = pair (img j.toEmb (marginal P l σ A)) z := by
  rw [marginal_image h le, ← (Map.isEmb_ofEmb (perm (P.move π))).pair _ z]; congr 1; ext1; simp

omit [Complete F] in
theorem pair_eq_paired (o : ∀ s, On (P.sites (.Iio d)) (z s)) (sub : range d ⊆ A) (le : #A ≤ l) :
    pair (img j.toEmb (marginal P l σ A)) z = paired j P σ l z #A := by
  induction e : #(A \ range #A) using Nat.strong_induction_on generalizing A with | _ n ih
  by_cases s : A ⊆ range #A
  · rw [paired, ← eq_of_subset_of_card_le s (by simp)]
  obtain ⟨x, mx, nx⟩ := not_subset.1 s
  obtain ⟨y, my, ny⟩ := not_subset.1 fun k : range #A ⊆ A => s (eq_of_subset_of_card_le k (by simp)).ge
  have c := card_image_of_injective A (swap x y).injective
  have dA := card_le_card sub
  have fix (n) (l : n < d) : swap x y n = n := by grind
  rw [← pair_move h le (swap x y), show img (perm (P.move (swap x y))) z = z by ext1; exact P.on_fixed (o _) fix, ← c]
  refine ih _ (e ▸ (card_le_card fun z m => ?_).trans_lt (card_erase_lt_of_mem (mem_sdiff.2 ⟨mx, nx⟩)))
    (fun n m => mem_image.2 ⟨n, sub m, fix n (mem_range.1 m)⟩) (c ▸ le) rfl
  rw [c, Finset.mem_sdiff, mem_image] at m
  obtain ⟨⟨z, m, rfl⟩, n⟩ := m
  have ne : z ≠ x := by rintro rfl; exact n (by rwa [swap_apply_left])
  rw [swap_apply_of_ne_of_ne ne (ne_of_mem_of_not_mem m ny)] at n ⊢
  exact mem_erase.2 ⟨ne, mem_sdiff.2 ⟨m, n⟩⟩

theorem paired_anti (o : ∀ s, On (P.sites (.Iio d)) (z s)) {n} (dk : d ≤ k) (kn : k ≤ n) (le : n ≤ l) : paired j P σ l z n ≤ paired j P σ l z k := by
  induction n, kn using Nat.le_induction with
  | base => rfl
  | succ n kn ih =>
    obtain ⟨_, _, _, s⟩ := pos_marginal h (A := insert n (range n)) (by simpa)
    refine le_trans ?_ (ih (by omega))
    rw [paired, paired, ← shadow_marginal h (A := range n) (v := n) (by simpa) (by simp), ← shadow_img s, range_add_one]
    exact (isShadow_shadow (s.map _) _).pair_le fun s => P.on_mono (o s)

theorem increment_mem (a0 : 0 < a) (ab : a ≤ b) (lt : k < l) : H P l σ (k + 1) - H P l σ k ∈ Set.Icc (-Real.log (b / a)) 0 := by
  have lt' : #(range k) < l := by simpa
  have p := pos_marginal h lt'.le; have q := pos_marginal h (A := insert k (range k)) (by simpa)
  have c := cross_marginal h lt' notMem_range_self
  have r : 0 < b / a := div_pos (a0.trans_le ab) a0
  have g := (p.gibbs q).1
  have x := cross_mono q (q.smul (inv_pos.2 r)) p
    ((DeFinettiTheory.smul_le_iff (inv_pos.2 r)).2 (by rw [inv_inv]; exact (marginal_between h a0 ab lt' notMem_range_self).2.1))
  have y := q.cross_add_le (pos_const (inv_pos.2 r)) (marginal P l σ (insert k (range k)))
  rw [times_const q.isWeight (inv_pos.2 r), cross_const, DeFinettiTheory.cross_self, Real.log_inv] at y
  rw [(isState_marginal h (A := insert k (range k)) (by simpa)).mean] at g y; rw [(isState_marginal h lt'.le).mean] at g
  simp only [H, card_range, range_add_one] at *; constructor <;> linarith
end

variable (h : Hidden j ε m) (cl : Closed K) (o : ∀ s, On (P.sites {0}) (m s)) (bd : m.LawSupportedIn (.Icc (-t) t')) (a0 : 0 < a) (ab : a ≤ b) (lt : b / a * ε < c)
include h o bd a0 ab lt

omit [Complete K] o in
theorem Hidden.pos : 0 < t + c := by
  have k (Y) := h ∅ Y 0 0 1 (by simp) (by simp) (fun s => by rw [Flag.zero_apply]; split <;> in_class)
    ⟨{0}, by simpa using lawSupportedIn_comp (0 : RankOneConstantFlag F) (.const 0) (measurableSet_singleton 0) (by simp)⟩ (lawSupportedIn_Icc_iff.2 (by simp +contextual [Flag.zero_apply, not_le_of_gt]))
    fun X _ => le_add_of_nonneg_of_le (mul_nonneg (rk_nonneg _) (rk_nonneg _)) (rk_le_one _)
  have x := k ⊥; have y := k ⊤; have z := bd.mean_mem.1
  simp at x y z; nlinarith [(one_le_div a0).2 ab]

include cl
theorem Hidden.mean_piece (g0 : 0 < γ) : ∃ n > 0, ∀ {l σ k X' X}, P.Exchangeable a b l σ → d + k + n + 2 ≤ l → On (P.sites (.Iio d)) X' →
    On (P.sites (.Iio d)) X → X' ≤ X → ∑ i ∈ range n, (pair ((img j.toEmb (marginal P l σ (insert d (range d ∪ Ico (d + 2) (d + 2 + (k + i)))))).map (induce X' X))
      ((img (P.copy d) (m.shift t)).map (induce X' X)) - (t + c) * (paired j P σ l (ind X) (d + (k + i)) - paired j P σ l (ind X') (d + (k + i)))) ≤ n * γ := by
  have b0 := a0.trans_le ab; have tc := h.pos bd a0 ab lt
  obtain ⟨η, e0, small⟩ := exists_between (sub_pos.2 lt)
  obtain ⟨p, big⟩ := exists_nat_gt ((t' + t) / η)
  obtain ⟨u, U, un, -, cU, dU, ou⟩ := cl.rich.packings.exists_isUniform (P.countable_sites .univ)
  have sub (A) : P.sites A ⊆ P.sites .univ := P.sites_mono (Set.subset_univ A)
  have om (s) : On (P.sites {d}) (img (P.copy d) m s) := P.on_copy (o s) d
  have bl := (h.copy (P.move (swap 0 d))).isBlindHiddenFromClosedField_shift cl ((P.countable_sites {d}).union cU) (fun s => On.inl (om s)) (t := t)
    (by simp [(lawSupportedIn_Icc_iff.1 bd).1]) e0 p.succ_pos
  obtain ⟨g', dg⟩ := Site.exists_disjoint cU ((P.countable_sites .univ).union cU)
  obtain ⟨g, e, e'⟩ := Site.exists_glue₂ (P.countable_sites .univ) cU (P.move (swap d (d + 1))) g' dU (by simpa using dg.mono_left Set.subset_union_left)
  have eq : b / a * ((c - η) * a / b / η) + (t / η + 1) = (t + c) / η := by field_simp; ring
  obtain ⟨C, key⟩ := bl.condition (R := P.sites {d, d + 1}ᶜ) (g := g) (B := b / a) (c := (c - η) * a / b / η) (fun k => by simpa using om _) un ou
    (by gcongr; rw [lt_sub_comm] at small; field_simp at small ⊢; linarith) ((one_le_div a0).2 ab) (by rw [eq]; positivity) (div_pos (half_pos g0) e0) (by simp)
    (.union_right (P.disjoint_sites (by simp)) (dU.mono_left (sub _))) (dU.mono_left (sub _))
    (fun s m => (e s (sub _ m)).trans (P.move_fix (by grind) s m)) (by
      rw [Set.image_union, Set.image_congr e', Set.image_congr fun s m => e s (sub {d} m), P.image_move]
      exact .union_right (.union_left (P.disjoint_sites (by simp)) (dU.mono_left (sub _)).symm) (dg.mono_left (Set.union_subset_union_left _ (sub _))))
  obtain ⟨n, large⟩ := exists_nat_gt (2 * (|η * C| * (1 + 1 + Real.log (b / a)) + η * (p + 1) * 1) / (γ / 2))
  refine ⟨n + 1, n.succ_pos, fun {l σ k X' X} ex le x' x sub' => ?_⟩
  let Φ (i) := η * C * (paired j P σ l (ind X') (d + (k + i)) + paired j P σ l (ind X) (d + (k + i)) + (H P l σ (d + (k + i) + 1) - H P l σ (d + (k + i)))) +
    η * (p + 1) * paired j P σ l (ind X') (d + (k + i))
  have mem {i} (li : i ≤ n + 1) : |Φ i| ≤ |η * C| * (1 + 1 + Real.log (b / a)) + η * (p + 1) * 1 := by
    have s := isState_marginal ex (A := range (d + (k + i))) (by rw [card_range]; omega)
    have q (X) : paired j P σ l (ind X) (d + (k + i)) ∈ Set.Icc 0 1 := by
      have := meanOn_mono ((IsWeight.map s.bounded (.ofEmb j.toEmb)).eq_top le_rfl)
      exact ⟨by simpa [paired] using this (bot_le (a := X)), by simpa [paired, (Map.isEmb_ofEmb j.toEmb).mean, s.mean] using this (le_top (a := X))⟩
    have r := increment_mem ex a0 ab (k := d + (k + i)) (by omega)
    simp only [Φ]
    grw [abs_add_le, abs_mul (η * C), abs_add_three, abs_of_nonneg (q X).1, abs_of_nonneg (q X').1, abs_of_nonpos r.2, ← r.1, neg_neg,
      abs_of_nonneg (mul_nonneg (by positivity) (q X').1), (q X).2, (q X').2]
  refine (sum_le_sum (g := fun i => γ / 2 + (Φ i - Φ (i + 1))) fun i mi => ?_).trans ?_
  swap
  · rw [sum_add_distrib, sum_range_sub', sum_const, card_range, nsmul_eq_mul]
    push_cast; linarith [(abs_le.1 (mem (Nat.zero_le _))).2, (abs_le.1 (mem le_rfl)).1, (div_le_iff₀ (half_pos g0)).1 large.le]
  rw [mem_range] at mi
  set A := range d ∪ Ico (d + 2) (d + 2 + (k + i))
  have cA : #A = d + (k + i) := by rw [card_union_of_disjoint (by rw [disjoint_left]; grind)]; simp
  have n0 : d ∉ A := by grind
  have n1 : d + 1 ∉ A := by grind
  have n2 : d + 1 ∉ insert d A := by grind
  have c1 := card_insert_of_notMem n0; have c1' := card_insert_of_notMem n1; have c2 := card_insert_of_notMem n2
  have l1 : #(insert d A) < l := by omega
  have s1 := isState_marginal ex l1.le; have p1 := pos_marginal ex l1.le
  have oi {X : F.Sub Unit} (x : On (P.sites (.Iio d)) X) (s) : On (P.sites (.Iio d)) (ind X s) := by rw [ind_apply]; split_ifs <;> in_class
  have a {X} (x) := pair_eq_paired (j := j) (A := A) ex (@oi X x) subset_union_left (by omega)
  have b {X} (x) := pair_eq_paired (j := j) ex (@oi X x) (subset_union_left.trans (subset_insert d A)) l1.le
  simp only [pair_ind] at a b
  have K := key (σ := marginal P l σ A) (w := marginal P l σ (insert (d + 1) (insert d A))) (X' := X') (X := X) p1 (pos_marginal ex (by omega)) s1.mean
    (isState_marginal ex (by omega)).mean (fun s => P.sites_union _ _ ▸ P.on_mono (s1.on s) (by clear * - n1; grind))
    (by obtain ⟨_, _, _, s⟩ := p1
        rw [← shadow_marginal ex (by omega) n0]; refine shadow_congr s s1.on ?_
        simp only [← P.sites_inter]; congr 1; clear * - n0 n1; grind)
    (marginal_between ex a0 ab (by omega) n0).2.1
    (fun s => by
      simpa using pair_marginal_le ex (B := {d + 1, d}) (A := A) (by simp only [insert_union, singleton_union]; omega) (z := ind (marginal P l σ A s))
        fun _ => by rw [ind_apply]; split_ifs; exacts [Class.top _, P.on_compl ((isState_marginal ex (by omega)).on s) (by clear * - n0 n1; grind), Class.bot _])
    (P.on_mono x' (by clear * -; grind)) (P.on_mono x (by clear * -; grind)) sub'
  have mv : img (perm g) (marginal P l σ (insert d A)) = marginal P l σ (insert (d + 1) A) := by
    rw [show insert (d + 1) A = (insert d A).image (swap d (d + 1)) by
      rw [image_insert, swap_apply_left, image_congr (g := id) (by clear * - n0 n1; intro x; grind), image_id], marginal_image ex l1.le]
    ext1 s; exact On.congr (s1.on s) fun s m => e s (sub _ m)
  rw [mv, entropy_marginal ex (by omega), entropy_marginal ex (by omega), cross_marginal ex l1 n2, insert_comm (d + 1),
    cross_marginal ex (by omega) (by simpa), insert_comm d, eq] at K
  simp only [a x, a x', b x, b x', c2, c1, c1', cA] at K
  have mono := meanOn_mono ((p1.map (.ofEmb j.toEmb)).isWeight.eq_top le_rfl)
  have sc := lawSupportedIn_Icc_iff.1 bd
  have R := (riemann (integrates_induce sub' (img j.toEmb (marginal P l σ (insert d A))) (img (P.copy d) (m.shift t)))
    (fun _ _ l => sub_le_sub_right (mono (on_mono (Flag.antitone _ l))) _) (fun _ => sub_nonneg.2 (mono (on_mem sub' _).1))
    (fun s l => by simp [on, top_unique (sc.1.ge.trans (m.antitone (show s - t ≤ -t by linarith))), sub']) e0 (p + 1)).2 fun s l => by
      rw [div_lt_iff₀ e0] at big; simp [on, sc.2 (s - t) (by push_cast at l; linarith)]
  have mod (Z) : on X' X Z = (Z ⊔ X') ⊓ X := by rw [on, sup_comm _ X', sup_comm _ X', sup_inf_assoc_of_le _ sub']
  have cancel := mul_div_cancel₀ (t + c) e0.ne'; have cancel' := mul_div_cancel₀ (γ / 2) e0.ne'
  simp only [sum_range, mod, sum_sub_distrib, sum_const, card_univ, card_range, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, shift_apply, Flag.map_apply,
    b x', c1, cA] at K R
  simp only [Φ]; rw [show d + (k + (i + 1)) = d + (k + i) + 1 from rfl]
  linear_combination R + η * K + cancel' + (paired j P σ l (ind X) (d + (k + i)) - paired j P σ l (ind X') (d + (k + i))) * cancel

theorem Hidden.paired_le (d) (g0 : 0 < γ) : ∃ k, ∀ {l σ}, P.Exchangeable a b l σ → d + k ≤ l →
    paired j P σ l (P.statePower (m.shift t) d) (d + k) ≤ (t + c) ^ d + γ := by
  have tc := h.pos bd a0 ab lt
  have wm : IsWeight (m.shift t) := ⟨t' + t, bd.comp _ measurableSet_Icc fun x m => by constructor <;> linarith [m.1, m.2]⟩
  have op := P.on_statePower wm fun s => by simpa using o _
  have one {l σ k} (ex : P.Exchangeable a b l σ) (le : k ≤ l) : (img j.toEmb (marginal P l σ (range k))).mean = 1 := by
    rw [(Map.isEmb_ofEmb j.toEmb).mean, (isState_marginal ex (by simpa)).mean]
  induction d generalizing γ with
  | zero => exact ⟨0, fun ex le => by rw [paired, P.statePower_zero, pair_const_right, one ex le]; linarith⟩
  | succ d ih =>
    obtain ⟨η, e0, small⟩ := exists_pos_mul_lt (half_pos g0) (3 * (t + c))
    obtain ⟨k, ih⟩ := ih e0
    have wν := P.isWeight_statePower wm d
    obtain ⟨N, bot⟩ : ∃ N : ℕ, P.statePower (m.shift t) d (N * η) = ⊥ :=
      let ⟨r, s⟩ := wν; (exists_nat_gt (r / η)).imp fun N l => (lawSupportedIn_Icc_iff.1 s).2 _ ((div_lt_iff₀ e0).1 l)
    obtain ⟨δ, d0, small'⟩ := exists_pos_mul_lt (half_pos g0) (∑ x ∈ range N, (N - x + 1) * η)
    obtain ⟨n, n0, key⟩ := h.mean_piece cl o bd a0 ab lt (d := d) d0
    refine ⟨k + n + 1, fun {l σ} ex le => ?_⟩
    have S := sum_le_sum fun (x : ℕ) (mx : x ∈ range N) => mul_le_mul_of_nonneg_left (a := (N - x + 1) * η)
      (key (k := k) ex (by omega) (op d ((N - x) * η)) (op d ((N - (x + 1 : ℕ)) * η)) (by gcongr; omega))
      (mul_nonneg (by linarith [(Nat.cast_lt (α := ℝ)).2 (mem_range.1 mx)]) e0.le)
    rw [← sum_mul, mul_left_comm] at S; simp only [mul_sum] at S
    rw [sum_comm, ← nsmul_eq_mul n, ← card_range n, ← sum_const, card_range] at S
    obtain ⟨i, mi, S⟩ := exists_le_of_sum_le (nonempty_range_iff.2 n0.ne') S
    rw [mem_range] at mi
    have cA : #(insert d (range d ∪ Ico (d + 2) (d + 2 + (k + i)))) = d + (k + i) + 1 := by
      rw [card_insert_of_notMem (by simp), card_union_of_disjoint (by rw [disjoint_left]; clear * -; grind)]; simp
    have x := pair_times_le ((pos_marginal ex (cA.trans_le (by omega))).map (.ofEmb j.toEmb)) wν (wm.map (.ofEmb (P.copy d))) e0 bot
    have y := sum_le_pair ((pos_marginal ex (A := range (d + (k + i))) (by rw [card_range]; omega)).map (.ofEmb j.toEmb)).isWeight wν e0 bot
    rw [← P.statePower_succ, pair_eq_paired ex (op (d + 1)) (by clear * -; grind) (by omega), cA] at x
    rw [one ex (by omega), ← paired] at y
    have u := paired_anti (j := j) ex (op (d + 1)) (k := d + (k + i) + 1) (by omega) (by omega) le
    have v := (paired_anti (j := j) ex (op d) (n := d + (k + i)) (by omega) (by omega) (by omega)).trans (ih ex (by omega))
    simp only [mul_sub (_ * η) _ (_ * _), mul_left_comm _ (t + c), sum_sub_distrib, ← mul_sum, paired, pair_ind] at S
    linear_combination u + x + S + (t + c) * y + (t + c) * v + small.le + small'.le

end FiniteCoverTheory.ApproximateModules
