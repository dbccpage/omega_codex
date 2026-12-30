import Gln.GaussianModel.Cohomology.Formula.Slices.Maximisers
import Gln.GaussianModel.Cohomology.Formula.Transfer

noncomputable section
namespace GaussianCohomology.Formula.Slices
open GaussianFoundations GaussianFoundations.Laurent Filter Finset Function
open RamanujanBound (IsHard)
variable {R N J ι : Type} [OpField R] [Ring N] {ρ : R →+* N} {A C U V : Submodule N N} {Λ : Set N} {F : Set Site} {ε c : ℝ}

structure IsReps (F : Set Site) (S : ι → Set Site) (z : ι → J → R) (x y : ι → R) : Prop where
  countable : F.Countable
  subset (i) : S i ⊆ F
  rep (i) : IsRep (S i) (z i) (x i) (y i)
  disjoint : Pairwise fun i j => Disjoint (S i) (S j)

variable {S : ι → Set Site} {z : ι → J → R} {x y : ι → R}

namespace IsReps
variable (h : IsReps F S z x y)
include h

theorem enlarge {F'} (l : F ⊆ F') (c : F'.Countable) : IsReps F' S z x y := ⟨c, fun i => (h.subset i).trans l, h.rep, h.disjoint⟩
theorem lies [Finite ι] [Finite J] : Lies F (uncurry z) := lies_pi.2 fun a => ((h.rep a.1).lies_arrows.apply a.2).mono (h.subset _)

theorem isHom {i f} (k : IsHom (S i) (z i) f) : IsHom F (uncurry z) f := ⟨k.lies.mono (h.subset i), fun ⟨j, a⟩ => by
  rcases eq_or_ne j i with rfl | n
  exacts [k.commute a, (((h.rep j).lies_arrows.apply a).apart k.lies (h.disjoint n)).commute]⟩

theorem joint [Finite ι] [Finite J] (i) : IsRep F (uncurry z) (x i) (y i) :=
  have a := h.isHom (h.rep i).isHom_x; have b := h.isHom (h.rep i).isHom_y
  ⟨h.countable, lies_prod.2 ⟨h.lies, lies_prod.2 ⟨a.lies, b.lies⟩⟩, (h.rep i).idem_x, (h.rep i).idem_y, a.commute, b.commute⟩

theorem words_le {Λ' : Set N} (i) (l : Λ ⊆ Λ') (m : ∀ a, Lies F a → Lies (S i)ᶜ a → ρ a ∈ Λ') : words (ρ ∘ uncurry z) Λ ≤ words (ρ ∘ z i) Λ' :=
  Formula.words_le (fun ⟨j, a⟩ => by
    rcases eq_or_ne j i with rfl | n
    exacts [arrow_mem_words (ρ ∘ z j) _ a, mem_words (m _ (((h.rep j).lies_arrows.apply a).mono (h.subset j))
      (((h.rep j).lies_arrows.apply a).mono (h.disjoint n).subset_compl_right))]) fun _ m => mem_words (l m)

theorem le_allWords (o : Λ ⊆ off ρ F) (i) : words (ρ ∘ uncurry z) Λ ≤ allWords ρ (S i) (z i) := h.words_le i (o.trans (off_anti (h.subset i))) fun _ _ => act_mem_off

theorem le_ratWords (i) : ratWords F (uncurry z) ≤ ratWords (S i) (z i) :=
  h.words_le (ρ := .id R) i (fun _ m => Lies.mono m (Set.compl_subset_compl.2 (h.subset i))) fun _ _ => id

end IsReps

variable [Norm N] [Neumann N] [IsHard (lin R)] [Finite J] [Fintype ι] [DecidableEq ι] {t : ι → ℝ}

def mixed (x y : ι → R) (t : ι → ℝ) (i j : ι) (r : R → ℝ) : ℝ :=
  (1 - t j) * ((1 - t i) * r (x j * x i) - t i * r (x j * y i)) - t j * ((1 - t i) * r (y j * x i) - t i * r (y j * y i))

theorem mixed_eq (i j) : mixed x y t i j (fun f => exc (img A (ρ f)) C) =
    (1 - t j) * theta (ρ (x i)) (ρ (y i)) (t i) (img A (ρ (x j))) C - t j * theta (ρ (x i)) (ρ (y i)) (t i) (img A (ρ (y j))) C := by simp [mixed, theta]

theorem bogomolov (h : IsReps F S z x y) (co : Coeffs ρ F Λ) (d : IsFormula (words (ρ ∘ uncurry z) Λ) U V) (t0 : ∀ i, 0 ≤ t i) (t1 : ∀ i, t i ≤ 1)
    (b : ∀ W, Definable (words (ρ ∘ uncurry z) Λ) W → V ≤ W → ∑ j, theta (ρ (x j)) (ρ (y j)) (t j) U W ≤ c) {l : ℕ} (pos : 0 < l) (i) :
    Bounded (allWords ρ (S i) (z i)) (ρ (x i)) (ρ (y i)) (t i) (l * (2 * c - ∑ j, theta (ρ (x j)) (ρ (y j)) (t j) U V -
      ∑ j ∈ univ.erase i, mixed x y t i j fun f => exc (img U (ρ f)) V) + Fintype.card ι / l * exc U V) U V := fun X dX lo => le_of_forall_pos_le_add fun ε p => by
  have l1 : (1 : ℝ) ≤ l := mod_cast pos
  have rep := h.rep i
  have le := h.le_allWords co.off i
  have s := summands (ρ := ρ) rep le_rfl
  let K : ℝ := (2 * (l * l) + 1) * (l * l)
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (Fintype.card ι * K)
  let Λ' : Set N := words (ρ ∘ uncurry z) Λ ∩ off ρ (S i)
  have eq : words (ρ ∘ z i) Λ' = words (ρ ∘ uncurry z) Λ := le_antisymm (words_le (fun a => arrow_mem_words (ρ ∘ uncurry z) _ (i, a)) Set.inter_subset_left) <|
    words_le (fun ⟨j, a⟩ => by
      rcases eq_or_ne j i with rfl | n
      exacts [arrow_mem_words (ρ ∘ z j) _ a, mem_words ⟨arrow_mem_words _ _ _, act_mem_off (((h.rep j).lies_arrows.apply a).mono (h.disjoint n).subset_compl_right)⟩])
      fun _ m => mem_words ⟨mem_words m, off_anti (h.subset i) (co.off m)⟩
  have ex (u : ℝ) : ∃ W, Definable (words (ρ ∘ uncurry z) Λ) W ∧ Maximises (allWords ρ (S i) (z i)) (ρ (x i)) (ρ (y i)) (t i) u δ U V W := by
    let ν (W : {W // Definable (words (ρ ∘ uncurry z) Λ) W ∧ V ≤ W}) := theta (ρ (x i)) (ρ (y i)) (t i) U W - u * exc U W
    have : Nonempty {W // Definable (words (ρ ∘ uncurry z) Λ) W ∧ V ≤ W} := ⟨V, d.bot, le_rfl⟩
    have bdd : BddAbove (.range ν) := ⟨1 + |u|, Set.forall_mem_range.2 fun W => by
      simp only [ν]; nlinarith [(abs_le.1 (s.abs_le (d.top.mono le) (t0 i) (t1 i) W)).2, relDim_le_one U W, relDim_nonneg₃ U W, neg_abs_le u, abs_nonneg u]⟩
    obtain ⟨W, n⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ W, ν W) δ0)
    refine ⟨W, W.2.1, W.2.1.mono le, W.2.2, fun Y dY lo => le_trans ?_ (sub_le_iff_le_add.1 n.le)⟩
    simpa [theta] using ((isWeight_theta rep (t i)).sub (.single u (homRing _ _).one_mem (by simp))).scale (ρ := ρ) (Λ := Λ') (D := ∅) (c := ⨆ W, ν W) (U := U) (V := V)
      rep.countable rep.lies_arrows (fun Y a b => le_of_eq_of_le (by simp [ν, theta]) (le_ciSup bdd ⟨Y, eq ▸ a, b⟩))
      ⟨by simp [Λ'], let ⟨T, cT, m⟩ := co.fresh; ⟨_, cT.union rep.countable, fun a o => ⟨mem_words (m a (o.mono (by simp))), act_mem_off (o.mono (by simp))⟩⟩⟩
      (eq ▸ d) (by simp) (by simp) (lying R _).one_mem (.id N) dY (by simpa)
  choose W dW max using fun k : ℕ => ex (k / ↑(l * l) - 1)
  have row {j e} (n : j ≠ i) (k : IsHom (S j) (z j) e) (idem : e * e = e) :=
    have keep {Y} := (h.isHom k).keeps (U := Y) co.off
    sum_maximisers s ((d.top.mono le).img (mem_words (act_mem_off (k.lies.mono (h.disjoint n).subset_compl_right)))) (d.bot.mono le) (t0 i) (t1 i) (mul_pos pos pos)
      fun a => (max a).row (e := ρ e) (mem_words (act_mem_off (k.lies.mono (h.disjoint n).subset_compl_right))) (by rw [← map_mul, idem])
        ((k.lies.apart rep.isHom_x.lies (h.disjoint n)).commute.map ρ) ((k.lies.apart rep.isHom_y.lies (h.disjoint n)).commute.map ρ) (keep d.top) (keep d.bot) (keep (dW a))
  let g (j) := ∑ k ∈ range (2 * (l * l)), theta (ρ (x j)) (ρ (y j)) (t j) U (W k) - l * l * theta (ρ (x j)) (ρ (y j)) (t j) U V + (exc U V + K * δ)
  have others (j) (m : j ∈ univ.erase i) : l * l * mixed x y t i j (fun f => exc (img U (ρ f)) V) ≤ g j := by
    have a := mul_le_mul_of_nonneg_left (abs_le.1 (row (ne_of_mem_erase m) (h.rep j).isHom_x (h.rep j).idem_x)).1 (sub_nonneg.2 (t1 j))
    have b := mul_le_mul_of_nonneg_left (abs_le.1 (row (ne_of_mem_erase m) (h.rep j).isHom_y (h.rep j).idem_y)).2 (t0 j)
    have k {e} (k : IsHom (S j) (z j) e) := relDim_mono (mem_keeping.1 ((h.isHom k).keeps co.off d.top)) (le_refl V)
    push_cast at a b
    simp only [mixed_eq, g, K, theta.eq_1 (ρ (x j)), sum_sub_distrib, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (k (h.rep j).isHom_x) (sub_nonneg.2 (t1 j)), mul_le_mul_of_nonneg_left (k (h.rep j).isHom_y) (t0 j)]
  have own : l * theta (ρ (x i)) (ρ (y i)) (t i) U X ≤ g i := by
    have : l * l * 2 * δ ≤ K * δ := by simp only [K]; rw [mul_comm _ 2]; gcongr; nlinarith
    simp only [g]; linarith [le_sum_maximisers s (d.top.mono le) (d.bot.mono le) pos max dX lo]
  have total := (add_le_add own (sum_le_sum others)).trans_eq (add_sum_erase _ g (mem_univ i))
  have top := sum_le_sum (s := range (2 * (l * l))) fun k _ => b _ (dW k) (max k).le
  rw [sum_comm] at top
  simp only [g, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, card_univ, nsmul_eq_mul] at total top
  push_cast at top
  field_simp; nlinarith

variable [Saturated R] {G θ : (R → ℝ) → ℝ}

theorem transfer_weight {z : J → R} (cF : F.Countable) (lies : Lies F z) (hG : IsGain F z False G) (hθ : IsWeight F z θ)
    (rat : ∀ F' ⊇ F, F'.Countable → ∀ U V, IsFormula (ratWords F' z) U V → ∀ c, (∀ W, Definable (ratWords F' z) W → V ≤ W → θ (fun f => exc (img U f) W) ≤ c) →
      G (fun f => exc (img U f) V) ≤ c) (a : Definable (allWords ρ F z) A) (d : Definable (allWords ρ F z) C)
    (b : ∀ W, Definable (allWords ρ F z) W → C ≤ W → θ (fun f => exc (img A (ρ f)) W) ≤ c) : G (fun f => exc (img A (ρ f)) C) ≤ c := by
  obtain ⟨T, cT, a, d⟩ := Site.exists_large ((a.exists_sites le_rfl).and (d.exists_sites le_rfl))
  replace cT : (T \ F).Countable := cT.mono Set.sdiff_subset
  obtain ⟨M, pos, ⟨S₁, l₁, c₁, d₁, x, f, hx, hf, i, -, e⟩, S₂, -, c₂, d₂, x', y', hx', hy', i', j', e'⟩ := ((eventually_gt_atTop 0).and
    ((hG.exists_gain cF lies cT Set.disjoint_sdiff_right).and (hθ.exists_gain cF lies cT Set.disjoint_sdiff_right))).exists
  have u : S₁ ⊆ S₁ ∪ S₂ := Set.subset_union_left
  have v : S₂ ⊆ S₁ ∪ S₂ := Set.subset_union_right
  have le : words (ρ ∘ z) (off ρ F ∩ FormsAsCovers.Hall.wild ρ (T \ F)) ≤ allWords ρ (S₁ ∪ S₂) z := words_mono fun _ m => wild_le_off cT (d₁.union_left d₂) m.2
  replace a := a.mono le; replace d := d.mono le; replace hx := hx.enlarge u; replace hf := hf.enlarge u; replace hx' := hx'.enlarge v; replace hy' := hy'.enlarge v
  have o := (coeffs_lying (R := R) (c₁.union c₂)).off
  have form : IsFormula (allWords ρ (S₁ ∪ S₂) z) (A ⊔ C) C := ⟨a.sup d, d, le_sup_right⟩
  have := (transfer (c₁.union c₂) (lies.mono (l₁.trans u)) hx hf hx' hy' i i' (j' trivial) (fun U V h => ?_)
    ⟨le_rfl, _, c₁.union c₂, fun _ => act_mem_off⟩ _ _ form).trans (form.plus_le (c := c / M) fun W w lo _ => ?_)
  · rw [gain, rank_sup (hx.keeps le_rfl d) le_rfl, rank_sup (hf.keeps le_rfl d) le_rfl] at this
    exact (e _ ((isRanks a d).anti u)).trans_le ((le_div_iff₀' pos).1 this)
  · have r {W} (w : Definable (ratWords (S₁ ∪ S₂) z) W) := isRanks (ρ := .id R) (z := z) (h.top.mono (words_mono o)) (w.mono (words_mono o))
    refine le_of_mul_le_mul_left ((e _ ((r h.bot).anti u)).ge.trans (rat _ (l₁.trans u) (c₁.union c₂) U V h _ fun W w lo => ?_)) pos
    refine (e' _ ((r w).anti v)).trans_le (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_plus bddAbove_gain (h.top.inf w) (le_inf h.le lo) inf_le_left)) pos.le)
    have k {f} (k : IsHom (S₁ ∪ S₂) z f) : exc (img U f) (U ⊓ W) = exc (img U f) W := by
      replace k : img U f ≤ U := mem_keeping.1 (k.keeps o h.top)
      rw [relDim_inf, relDim_of_le k, inf_eq_left.2 k, zero_add]
    rw [gain, k hx', k hy']; rfl
  rw [gain, rank_sup (hx'.keeps le_rfl d) lo, rank_sup (hy'.keeps le_rfl d) lo]
  exact (le_div_iff₀' pos).2 ((e' _ ((isRanks a w).anti v)).ge.trans (b W (w.mono (words_mono (off_anti (l₁.trans u)))) lo))

variable (F S z x y) in
structure IsTame (lo hi δ : ℝ) (U V : Submodule R R) : Prop extends IsFormula (ratWords F (uncurry z)) U V where
  nonneg : 0 ≤ δ
  between (i) : Between (ratWords (S i) (z i)) (x i) (y i) lo hi δ U V

theorem exists_thin_bound (h : IsReps F S z x y) (hG : IsGain F (uncurry z) False G) {lo hi : ℝ} (lo0 : 0 ≤ lo) (hi1 : hi ≤ 1)
    (rat : ∀ δ U V, IsTame F S z x y lo hi δ U V → G (fun f => exc (img U f) V) ≤ δ) (pos : 0 < ε) :
    ∃ K ≥ 0, ∀ (t : ι → ℝ) (τ A C), (∀ i, t i ∈ Set.Icc lo hi) → 0 ≤ τ → Definable (allWords ρ F (uncurry z)) A → Definable (allWords ρ F (uncurry z)) C →
      (∀ i, Between (allWords ρ (S i) (z i)) (ρ (x i)) (ρ (y i)) (t i) (t i) τ A C) → G (fun f => exc (img A (ρ f)) C) ≤ ε * exc A C + K * τ := by
  obtain ⟨n, card⟩ : ∃ n : ℕ, Fintype.card ι = n := ⟨_, rfl⟩
  obtain ⟨l, l0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * n * n : ℝ)).eventually_le_const pos)).exists
  let k : ℝ := 4 * n * l + 1
  have k0 : 0 < k := by positivity
  refine ⟨k * n + (2 * n * l + 1) * n + 2 * l * (n * n), by positivity, fun t τ A C mem τ0 a c thin => ?_⟩
  have t0 (i) := lo0.trans (mem i).1
  have t1 (i) := (mem i).2.trans hi1
  have hθ := IsGain.sum (s := univ) fun i _ => isWeight_theta (h.joint i) (t i)
  have hμ : IsWeight F (uncurry z) fun r => ∑ i, ∑ j ∈ univ.erase i, mixed x y t i j r := .sum fun i _ => .sum fun j m => by
    have w {e f} (a : IsHom (S j) (z j) e) (p : e * e = e) (b : IsHom (S i) (z i) f) (q : f * f = f) : IsWeight F (uncurry z) fun r => r (e * f) :=
      .dim ((homRing ..).mul_mem (h.isHom a) (h.isHom b)) (IsIdempotentElem.mul_of_commute (a.lies.apart b.lies (h.disjoint (ne_of_mem_erase m))).commute p q)
    have row {e} (a p) : IsWeight F (uncurry z) fun r => (1 - t i) * r (e * x i) - t i * r (e * y i) :=
      .sub (.mul (w a p (h.rep i).isHom_x (h.rep i).idem_x) _) (.mul (w a p (h.rep i).isHom_y (h.rep i).idem_y) _)
    exact .sub (.mul (row (h.rep j).isHom_x (h.rep j).idem_x) _) (.mul (row (h.rep j).isHom_y (h.rep j).idem_y) _)
  have le := h.le_allWords (ρ := ρ) le_rfl
  have := transfer_weight (c := k * (n * τ)) h.countable h.lies (((hG.sub (.single ε (homRing _ _).one_mem (by simp))).add (hθ.mul (2 * n * l + 1))).add (hμ.mul (2 * l)))
    (hθ.mul k) (fun F' sub c' U V d c b => ?_) a c fun W w lo =>
      mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => (thin i).2 W (w.mono (le i)) lo).trans (by simp [card])) k0.le
  · have p : -(n * τ) ≤ ∑ i, theta (ρ (x i)) (ρ (y i)) (t i) A C := le_trans (by simp [card]) (sum_le_sum fun i _ => (thin i).1 A (a.mono (le i)) le_rfl)
    have q (i j) (m : j ∈ univ.erase i) : -τ ≤ mixed x y t i j fun f => exc (img A (ρ f)) C := by
      have d := h.disjoint (ne_of_mem_erase m)
      have o := (h.rep j).isHom_y.lies
      have u := (thin i).1 _ ((a.mono (le i)).img (mem_words (act_mem_off ((h.rep j).isHom_x.lies.mono d.subset_compl_right))))
        (mem_keeping.1 ((h.joint j).isHom_x.keeps le_rfl a))
      have v := (thin i).2.img (mem_words (act_mem_off (o.mono d.subset_compl_right))) ((o.apart (h.rep i).isHom_x.lies d).commute.map ρ)
        ((o.apart (h.rep i).isHom_y.lies d).commute.map ρ) ((h.joint j).isHom_y.keeps le_rfl c) C (c.mono (le i)) le_rfl
      rw [mixed_eq]; nlinarith [t0 j, t1 j]
    replace q : -(n * (n * τ)) ≤ _ := le_trans (by simp [card]) (sum_le_sum (s := univ) fun i _ =>
      (sum_le_sum_of_subset_of_nonpos (subset_univ _) fun _ _ _ => neg_nonpos.2 τ0).trans (sum_le_sum (q i)))
    replace p := mul_le_mul_of_nonneg_left p (by positivity : (0 : ℝ) ≤ 2 * n * l + 1)
    replace q := mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ 2 * l)
    simp only [map_one, img_one, theta] at this p; linarith
  have c0 : 0 ≤ c / k := div_nonneg (by simpa [relDim_of_le] using b ⊤ .top le_top) k0.le
  have bog := bogomolov (ρ := .id R) (h.enlarge sub c') (coeffs_lying c') d t0 t1 (fun W w lo => (le_div_iff₀' k0).2 (b W w lo)) l0
  simp only [RingHom.id_apply, card] at bog
  let e (i) := l * (2 * (c / k) - ∑ j, theta (x j) (y j) (t j) U V - ∑ j ∈ univ.erase i, mixed x y t i j fun f => exc (img U f) V) + n / l * exc U V
  replace bog (i) : Bounded (ratWords (S i) (z i)) (x i) (y i) (t i) (e i) U V := fun W w => bog i W (w.mono (words_mono (coeffs_lying (h.rep i).countable).off))
  have f (i) := d.mono ((h.enlarge sub c').le_ratWords i)
  have p (i) : 0 ≤ e i := by simpa [theta, relDim_of_le] using bog i ⊤ .top le_top
  have q (i) := bog i V (f i).bot le_rfl
  have r (i) (_ : i ∈ univ) : 0 ≤ 2 * e i - theta (x i) (y i) (t i) U V := by linarith [p i, q i]
  have := rat _ U V ⟨d.mono (words_mono fun _ m => Lies.mono m (Set.compl_subset_compl.2 sub)), sum_nonneg r, fun i => by
    have s := single_le_sum r (mem_univ i)
    refine ⟨fun W w m => le_trans ?_ (theta_anti (mem i).1), fun W w m => (theta_anti (mem i).2).trans (by linarith [bog i W w m, q i])⟩
    exact ((summands (ρ := .id R) (h.rep i) (coeffs_lying (h.rep i).countable).off).subBounded_iff (f i).top (f i).bot).2
      (fun W w m => (bog i W w m).trans (by simp only [RingHom.id_apply]; linarith [p i])) W w m⟩
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, card, nsmul_eq_mul, theta, img_one] at this ⊢
  have ck : (4 * n * l + 1) * (c / k) = c := mul_div_cancel₀ _ k0.ne'
  linear_combination this + mul_le_mul_of_nonneg_right small (relDim_nonneg₃ U V) + ck + c0

end GaussianCohomology.Formula.Slices
