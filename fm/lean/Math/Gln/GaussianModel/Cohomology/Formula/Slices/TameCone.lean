import Gln.GaussianModel.Cohomology.Formula.Slices.Bogomolov
import Gln.GaussianModel.Cohomology.Formula.Minimax

namespace GaussianCohomology.Formula.Slices
open GaussianFoundations GaussianFoundations.Laurent Filter Finset Function
open RamanujanBound (IsHard)
variable {R J ι κ : Type} [OpField R] [IsHard (lin R)] [Finite J] {F : Set Site} {S : ι → Set Site} {z : ι → J → R} {x y : ι → R} {lo hi δ δ' s ε : ℝ}
  {U V U' V' : Submodule R R}

theorem IsTame.exists_mean (h : IsReps F S z x y) (a : IsTame F S z x y lo hi δ U V) (b : IsTame F S z x y lo hi δ' U' V') (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∃ A C, IsTame F S z x y lo hi (s * δ + (1 - s) * δ') A C ∧ ∀ f, Lies F f → exc (img A f) C = s * exc (img U f) V + (1 - s) * exc (img U' f) V' := by
  have o := (coeffs_lying (R := R) h.countable).off
  obtain ⟨T, cT, ⟨u, v⟩, u', v'⟩ := Site.exists_large (((a.top.exists_sites o).and (a.bot.exists_sites o)).and ((b.top.exists_sites o).and (b.bot.exists_sites o)))
  replace cT : (T \ F).Countable := cT.mono Set.sdiff_subset
  obtain ⟨e, D, idem, rfl, cD, d, l⟩ := exists_idem_off R (h.countable.union cT) s0 s1
  rw [Set.disjoint_union_left] at d
  have mem {f} (o : Lies F f) : f ∈ off (.id R) D := act_mem_off (ρ := .id R) (o.mono d.1.subset_compl_right)
  have out : words (uncurry z) (lying R Fᶜ ∩ FormsAsCovers.Hall.wild (.id R) (T \ F)) ≤ off (.id R) D :=
    words_le (fun a => mem (((h.rep a.1).lies_arrows.apply a.2).mono (h.subset _))) fun _ m => wild_le_off cT d.2.symm m.2
  have ranks (f) (o : Lies F f) : exc (img (mean e U U') f) (mean e V V') = ‖e‖ * exc (img U f) V + (1 - ‖e‖) * exc (img U' f) V' := by
    rw [mean, img_sup, ← img_comm (o.apart l d.1).commute, ← img_comm (o.apart (lies_one_sub l) d.1).commute]
    exact relDim_mean (ρ := .id R) ((u.mono out).img (mem o)) ((u'.mono out).img (mem o)) (v.mono out) (v'.mono out) l idem
  have me {e} (l : Lies D e) : e ∈ ratWords F (uncurry z) := mem_words (l.mono d.1.subset_compl_left)
  have form : IsFormula (ratWords F (uncurry z)) (mean e U U') (mean e V V') := ⟨(a.top.img (me l)).sup (b.top.img (me (lies_one_sub l))),
    (a.bot.img (me l)).sup (b.bot.img (me (lies_one_sub l))), sup_le_sup (img_mono a.le) (img_mono b.le)⟩
  refine ⟨_, _, ⟨form, add_nonneg (mul_nonneg s0 a.nonneg) (mul_nonneg (sub_nonneg.2 s1) b.nonneg), fun i => ?_⟩, ranks⟩
  have rep := h.rep i
  have le := h.le_ratWords i
  have sums : Summands (ratWords (S i) (z i)) (x i) (y i) := summands (ρ := .id R) rep (coeffs_lying rep.countable).off
  let Λ : Set R := lying R (S i)ᶜ ∩ off (.id R) (S i ∪ D)
  have co : Coeffs (.id R) (S i ∪ D) Λ := ⟨Set.inter_subset_right, _, rep.countable.union cD, fun _ o => ⟨o.mono (by simp), act_mem_off (ρ := .id R) o⟩⟩
  have sub : words (uncurry z) (lying R Fᶜ ∩ FormsAsCovers.Hall.wild (.id R) (T \ F)) ≤ words (z i) Λ := h.words_le (ρ := .id R) i
    (fun _ m => ⟨Lies.mono m.1 (Set.compl_subset_compl.2 (h.subset i)), wild_le_off cT ((Set.disjoint_sdiff_right.mono_left (h.subset i)).union_left d.2.symm) m.2⟩)
    fun _ p q => ⟨q, act_mem_off (Set.compl_union .. ▸ q.inter (p.mono d.1.subset_compl_right))⟩
  have scale {U V t c e W} (k : Bounded (ratWords (S i) (z i)) (x i) (y i) t c U V) (f) (l : Lies D e) (w : Definable (ratWords (S i) (z i)) W) :
      img V e ≤ W → theta (x i) (y i) t (img U e) W ≤ ‖e‖ * c :=
    Bounded.scale (ρ := .id R) (Λ := Λ) rep (fun W w => k W (w.mono (words_mono Set.inter_subset_left))) co f cD (d.1.mono_left (h.subset i)) l W
      (w.mono (words_mono (coeffs_lying rep.countable).off))
  have key {t c c'} (k : Bounded (ratWords (S i) (z i)) (x i) (y i) t c U V) (k' : Bounded (ratWords (S i) (z i)) (x i) (y i) t c' U' V') :
      Bounded (ratWords (S i) (z i)) (x i) (y i) t (‖e‖ * c + (1 - ‖e‖) * c') (mean e U U') (mean e V V') := fun W w m => by
    have p := (b.top.img (me (lies_one_sub l))).mono le
    rw [mean, sums.sup p w, ← rank_one_sub idem]
    exact add_le_add (scale k ⟨u.mono sub, v.mono sub, a.le⟩ l (p.sup w) (le_sup_of_le_right (le_sup_left.trans m)))
      (scale k' ⟨u'.mono sub, v'.mono sub, b.le⟩ (lies_one_sub l) w (le_sup_right.trans m))
  have iff {U V c} (f : IsFormula (ratWords F (uncurry z)) U V) := sums.subBounded_iff (t := lo) (c := c) (f.top.mono le) (f.bot.mono le)
  refine ⟨(iff form).2 ?_, key (a.between i).2 (b.between i).2⟩
  convert key ((iff a.1).1 (a.between i).1) ((iff b.1).1 (b.between i).1) using 1
  simp only [theta, ranks _ (h.isHom rep.isHom_x).lies, ranks _ (h.isHom rep.isHom_y).lies]; ring

theorem exists_tame [Finite κ] (h : IsReps F S z x y) {w : R → ℝ}
    (dual : ∀ G, IsGain F (uncurry z) False G → (∀ δ U V, IsTame F S z x y lo hi δ U V → G (fun f => exc (img U f) V) ≤ δ) → G w ≤ 0)
    (a : κ → ℝ) (f : κ → R) (hom : ∀ k, IsHom F (uncurry z) (f k)) (idem : ∀ k, a k < 0 → f k * f k = f k) (pos : 0 < ε) :
    ∃ r > 0, ∃ δ U V, IsTame F S z x y lo hi δ U V ∧ r * δ < ε ∧ ∀ k, a k * (r * exc (img U (f k)) V - w (f k)) < ε := by
  have := Fintype.ofFinite κ
  by_contra! n
  have zero : IsTame F S z x y lo hi 0 ⊥ ⊥ := ⟨⟨.bot, .bot, le_rfl⟩, le_rfl, by simp +contextual [Between, SubBounded, Bounded, theta]⟩
  obtain ⟨p, p0, one, sep⟩ := exists_weights (P := Option κ) (c := -ε) (K := {v | ∃ r > 0, ∃ δ U V, IsTame F S z x y lo hi δ U V ∧
      v = fun o => -o.elim (r * δ) fun k => a k * (r * exc (img U (f k)) V - w (f k))}) (convex_iff_forall_pos.2 <| by
    rintro _ ⟨r, r0, δ, U, V, t, rfl⟩ _ ⟨r', r0', δ', U', V', t', rfl⟩ p q p0 q0 one
    obtain ⟨A, C, t, e⟩ := t.exists_mean (s := p * r / (p * r + q * r')) h t' (by positivity) (div_le_one_of_le₀ (by nlinarith) (by positivity))
    refine ⟨p * r + q * r', by positivity, _, A, C, t, funext ?_⟩
    rintro (_ | k) <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Option.elim]
    · field_simp; ring
    · rw [e _ (hom k).lies]; field_simp; linear_combination a k * w (f k) * one) ⟨_, 1, one_pos, _, _, _, zero, rfl⟩ (by
    rintro _ ⟨r, r0, δ, U, V, t, rfl⟩
    exact (le_or_gt ε (r * δ)).elim (fun l => ⟨none, neg_le_neg l⟩) fun l => (n r r0 δ U V t l).imp' some fun _ => neg_le_neg)
  let G (r : R → ℝ) := ∑ k, -(p (some k) * a k) * r (f k)
  replace sep {r δ U V} (r0 : 0 < r) (t : IsTame F S z x y lo hi δ U V) : r * (G (fun f => exc (img U f) V) - p none * δ) - G w ≤ -ε := by
    refine le_of_eq_of_le ?_ (sep _ ⟨r, r0, δ, U, V, t, rfl⟩)
    rw [Fintype.sum_option, mul_sub, sub_right_comm, mul_sum, ← sum_sub_distrib, sub_eq_neg_add]
    exact congrArg₂ _ (by simp; ring) (sum_congr rfl fun _ _ => by simp; ring)
  have := dual G (.sum fun k _ => .single _ (hom k) fun l => idem k (by nlinarith [l.resolve_left id, p0 (some k)])) fun δ U V t => by
    refine le_trans (not_lt.1 fun l => ?_) (mul_le_of_le_one_left t.nonneg (one ▸ single_le_sum (fun o _ => p0 o) (mem_univ none)))
    have := sep (div_pos (by positivity : 0 < |G w| + 1) (sub_pos.2 l)) t
    rw [div_mul_cancel₀ _ (sub_pos.2 l).ne'] at this; linarith [le_abs_self (G w)]
  linarith [sep one_pos zero, show G (fun f => exc (img ⊥ f) ⊥) = 0 by simp [G]]

end GaussianCohomology.Formula.Slices
