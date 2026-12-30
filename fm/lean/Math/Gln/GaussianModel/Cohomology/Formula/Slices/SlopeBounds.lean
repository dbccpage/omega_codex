import Gln.GaussianModel.Cohomology.Formula.Slices.Mean
import Gln.GaussianModel.Cohomology.Formula.Basic

noncomputable section
namespace GaussianCohomology.Formula.Slices
open GaussianFoundations GaussianFoundations.Laurent Filter
open FormsAsCovers.Hall (wild)
open RamanujanBound (IsHard)
variable {R N J : Type} [OpField R] [Ring N] [Norm N] [Neumann N] {A A' C C' U V W : Submodule N N} {B B' : Subring N} {s t c c' δ δ' : ℝ}

section
variable {x y e f : N}

theorem rank_sup (k : f ∈ keeping C) (l : C ≤ W) : exc (img (A ⊔ C) f) W = exc (img A f) W := by
  replace l := (mem_keeping.1 k).trans l
  rw [img_sup, relDim_sup, relDim_of_le l, sup_eq_right.2 l, add_zero]

theorem rank_sup_of_idem (i : e * e = e) (a : e ∈ keeping A') (c : e ∈ keeping C) : exc (img (A ⊔ A') e) C = exc (img A e) (A' ⊔ C) + exc (img A' e) C := by
  rw [← rank_sup c le_rfl, sup_assoc, rank_add_of_idem le_sup_right le_sup_right (keeping_sup a c) i, rank_sup (keeping_sup a c) le_rfl, rank_sup c le_rfl]

def theta (x y : N) (t : ℝ) (A C : Submodule N N) : ℝ := (1 - t) * exc (img A x) C - t * exc (img A y) C

theorem theta_anti (l : s ≤ t) : theta x y t A C ≤ theta x y s A C := by unfold theta; gcongr <;> simp

structure Summands (B : Subring N) (x y : N) : Prop where
  idem_x : x * x = x
  idem_y : y * y = y
  keeps_x {U : Submodule N N} : Definable B U → x ∈ keeping U
  keeps_y {U : Submodule N N} : Definable B U → y ∈ keeping U

namespace Summands
variable (h : Summands B x y)
include h

theorem sup (a : Definable B A') (c : Definable B C) (t A) : theta x y t (A ⊔ A') C = theta x y t A (A' ⊔ C) + theta x y t A' C := by
  unfold theta; rw [rank_sup_of_idem h.idem_x (h.keeps_x a) (h.keeps_x c), rank_sup_of_idem h.idem_y (h.keeps_y a) (h.keeps_y c)]; ring

theorem add (w : Definable B W) (v : Definable B V) (lo : V ≤ W) (hi : W ≤ U) (t) : theta x y t U V = theta x y t U W + theta x y t W V := by
  simpa only [sup_eq_left.2 lo, sup_eq_left.2 hi] using h.sup w v t U

theorem inf (a : Definable B A) (t C) : theta x y t A (A ⊓ C) = theta x y t A C := by
  have k {f} (k : f ∈ keeping A) : exc (img A f) (A ⊓ C) = exc (img A f) C := by rw [relDim_inf, relDim_of_le (mem_keeping.1 k), inf_eq_left.2 (mem_keeping.1 k), zero_add]
  rw [theta, k (h.keeps_x a), k (h.keeps_y a), theta]

theorem split (a : Definable B A) (w : Definable B W) (c : Definable B C) (l : C ≤ W) (t) : theta x y t A C = theta x y t A W + theta x y t (A ⊓ W) C := by
  have := h.sup (a.inf w) c t A
  rwa [sup_inf_self, ← h.inf a _ (_ ⊔ _), show A ⊓ (A ⊓ W ⊔ C) = A ⊓ W by order, h.inf a] at this

theorem abs_le (a : Definable B A) (t0 : 0 ≤ t) (t1 : t ≤ 1) (C) : |theta x y t A C| ≤ exc A C := by
  have p := relDim_mono (mem_keeping.1 (h.keeps_x a)) (le_refl C)
  have q := relDim_mono (mem_keeping.1 (h.keeps_y a)) (le_refl C)
  have := relDim_nonneg₃ (img A x) C; have := relDim_nonneg₃ (img A y) C
  rw [theta, _root_.abs_le]; constructor <;> nlinarith

end Summands

def Bounded (B : Subring N) (x y : N) (t c : ℝ) (A C : Submodule N N) : Prop := ∀ W, Definable B W → C ≤ W → theta x y t A W ≤ c

def SubBounded (B : Subring N) (x y : N) (t c : ℝ) (A C : Submodule N N) : Prop := ∀ W, Definable B W → W ≤ A → -c ≤ theta x y t W C

theorem Summands.subBounded_iff (h : Summands B x y) (a : Definable B A) (d : Definable B C) : SubBounded B x y t c A C ↔ Bounded B x y t (theta x y t A C + c) A C :=
  ⟨fun b W w l => by linarith [h.split a w d l t, b _ (a.inf w) inf_le_left], fun b W w l => by
    have := h.sup w d t A
    rw [sup_eq_left.2 l] at this; linarith [b _ (w.sup d) le_sup_right]⟩

theorem theta_img (a : Commute f x) (b : Commute f y) : theta x y t (img A f) C = theta x y t A (pre C f) := by
  rw [theta, img_comm a, img_comm b, relDim_img_eq_relDim_pre, relDim_img_eq_relDim_pre (f := f), theta]

theorem Bounded.img (h : Bounded B x y t c A C) (m : f ∈ B) (a : Commute f x) (b : Commute f y) (k : f ∈ keeping C) : Bounded B x y t c (img A f) C :=
  fun _ w l => (theta_img a b).trans_le (h _ (w.pre m) fun u n => l (k u n))

theorem SubBounded.pre (h : SubBounded B x y t c A C) (m : f ∈ B) (a : Commute f x) (b : Commute f y) (k : f ∈ keeping A) : SubBounded B x y t c A (pre C f) :=
  fun _ w l => (h _ (w.img m) (img_le.2 fun u n => k u (l n))).trans_eq (theta_img a b)

def Between (B : Subring N) (x y : N) (s t δ : ℝ) (A C : Submodule N N) : Prop := SubBounded B x y s δ A C ∧ Bounded B x y t δ A C

theorem Between.mono (h : Between B x y s t δ A C) (l : δ ≤ δ') : Between B x y s t δ' A C :=
  ⟨fun W a b => (neg_le_neg l).trans (h.1 W a b), fun W a b => (h.2 W a b).trans l⟩

theorem Between.moderate {L : ℝ} (p : 0 < L) (h : Between B x y (1 / (1 + L)) (L / (1 + L)) δ U V) : Moderate B x y L ((1 + L) * δ) U V := fun W w lo hi => by
  have a := h.1 W w hi; have b := h.2 W w lo
  unfold theta at a b; field_simp at a b; constructor <;> linarith

theorem Summands.between {L : ℝ} (h : Summands B x y) (p : 0 < L) (d : IsFormula B U V) (m : Moderate B x y L 0 U V) :
    Between B x y (1 / (1 + L)) (L / (1 + L)) 0 U V := by
  refine ⟨fun W w l => ?_, fun W w l => ?_⟩
  · have := (m _ (w.sup d.bot) le_sup_right (sup_le l d.le)).2
    rw [rank_sup (h.keeps_x d.bot) le_rfl, rank_sup (h.keeps_y d.bot) le_rfl] at this
    unfold theta; field_simp; linarith
  have := (m _ (d.top.inf w) (le_inf d.le l) inf_le_left).1
  rw [← h.inf d.top]; unfold theta; field_simp; linarith

theorem Between.exists_cut (b : Between B x y s t δ U V) (h : Summands B x y) (d : IsFormula B U V) (pos : 0 < δ) (u : ℝ) :
    ∃ W, IsFormula B U W ∧ IsFormula B W V ∧ Between B x y u t δ U W ∧ Between B x y s u δ W V := by
  obtain ⟨W, w, lo, hi, n⟩ := d.exists_near (theta x y u U) pos
  have bdd : BddAbove (.range (theta x y u U)) := ⟨|1 - u| + |u|, Set.forall_mem_range.2 fun W => by
    unfold theta; nlinarith [le_abs_self (1 - u), neg_abs_le u, abs_nonneg u, abs_nonneg (1 - u), relDim_nonneg₃ (img U x) W, relDim_nonneg₃ (img U y) W,
      relDim_le_one (img U x) W, relDim_le_one (img U y) W]⟩
  have max (X) (a : Definable B X) (l : V ≤ X) : theta x y u U X ≤ theta x y u U W + δ := by
    linarith [h.inf d.top u X, le_plus bdd (d.top.inf a) (le_inf d.le l) inf_le_left]
  refine ⟨W, ⟨d.top, w, hi⟩, ⟨w, d.bot, lo⟩, ⟨(h.subBounded_iff d.top w).2 fun X a l => max X a (lo.trans l), fun X a l => b.2 X a (lo.trans l)⟩,
    fun X a l => b.1 X a (l.trans hi), fun X a l => ?_⟩
  linarith [max _ (w.inf a) (le_inf lo l), h.add w (w.inf a) inf_le_left hi u, h.inf w u X]

theorem Summands.exists_chain (h : Summands B x y) (pos : 0 < δ) (t : ℕ → ℝ) (m : ℕ) (d : IsFormula B U V) (b : Between B x y (t 0) (t (m + 1)) δ U V) :
    ∃ W : ℕ → Submodule N N, W 0 = V ∧ W (m + 1) = U ∧ (∀ k, IsFormula B (W (k + 1)) (W k)) ∧ ∀ k ≤ m, Between B x y (t k) (t (k + 1)) δ (W (k + 1)) (W k) := by
  induction m generalizing t V with
  | zero => exact ⟨Nat.rec V fun _ _ => U, rfl, rfl, Nat.rec d fun _ _ => ⟨d.top, d.top, le_rfl⟩, by simpa⟩
  | succ m k =>
    obtain ⟨X, d₁, d₂, b₁, b₂⟩ := b.exists_cut h d pos (t 1)
    obtain ⟨W, rfl, top, f, thin⟩ := k (fun k => t (k + 1)) d₁ b₁
    exact ⟨Nat.rec V fun k _ => W k, rfl, top, Nat.rec d₂ fun k _ => f k, Nat.rec (fun _ => b₂) fun k _ l => thin k (by omega)⟩

end

variable {ρ : R →+* N} {S D : Set Site} {z : J → R} {x y e : R} {Λ : Set N} {U₀ V₀ : Submodule R R}

omit [Norm N] [Neumann N] in
theorem allWords_le_comap {N' : Type} [Ring N'] (j : N →+* N') : allWords ρ S z ≤ (allWords (j.comp ρ) S z).comap j :=
  words_le (arrow_mem_words (j.comp ρ ∘ z) _) fun _ m => mem_words <| let ⟨T, c, d, w⟩ := mem_off.1 m
    mem_off.2 ⟨T, c, d, FormsAsCovers.Hall.mem_wild.2 fun x o => (FormsAsCovers.Hall.mem_wild.1 w x o).map j⟩

variable (rep : IsRep S z x y)
include rep

theorem _root_.GaussianCohomology.Formula.IsRep.lies_arrows : Lies S z := (lies_prod.1 rep.lies).1
theorem _root_.GaussianCohomology.Formula.IsRep.isHom_x : IsHom S z x := ⟨(lies_prod.1 (lies_prod.1 rep.lies).2).1, rep.commute_x⟩
theorem _root_.GaussianCohomology.Formula.IsRep.isHom_y : IsHom S z y := ⟨(lies_prod.1 (lies_prod.1 rep.lies).2).2, rep.commute_y⟩

omit [Norm N] [Neumann N] in
theorem summands (o : Λ ⊆ off ρ S) : Summands (words (ρ ∘ z) Λ) (ρ x) (ρ y) :=
  ⟨by rw [← map_mul, rep.idem_x], by rw [← map_mul, rep.idem_y], rep.isHom_x.keeps o, rep.isHom_y.keeps o⟩

variable [IsHard (lin R)] [Finite J]

omit rep in
theorem IsGain.scale {ν} (wt : IsWeight S z ν) (cS : S.Countable) (lies : Lies S z)
    (b : ∀ W, Definable (words (ρ ∘ z) Λ) W → V ≤ W → ν (fun f => exc (img U (ρ f)) W) ≤ c) (co : Coeffs ρ (S ∪ D) Λ) (h : IsFormula (words (ρ ∘ z) Λ) U V)
    (cD : D.Countable) (d : Disjoint S D) (l : Lies D e) {N' : Type} [Ring N'] [Norm N'] [Neumann N'] (j : N →+* N') {W} (w : Definable (allWords (j.comp ρ) S z) W)
    (lo : along j (img V (ρ e)) ≤ W) : ν (fun f => exc (img (along j (img U (ρ e))) (j (ρ f))) W) ≤ ‖e‖ * c := by
  obtain ⟨T, cT, u, v, w⟩ := Site.exists_large ((h.top.exists_sites co.off).and ((h.bot.exists_sites co.off).and (w.exists_sites le_rfl)))
  obtain ⟨M, pos, S', sub, c', d', x', f, hx, hf, i, -, eq⟩ := ((eventually_gt_atTop 0).and (wt.exists_gain (T := T \ S ∪ D) cS lies
    ((cT.mono Set.sdiff_subset).union cD) (Set.disjoint_sdiff_right.union_right d))).exists
  rw [Set.disjoint_union_right] at d'
  let Λ' := Λ ∩ off ρ (S' ∪ D)
  have le : Λ ∩ wild ρ (T \ (S ∪ D)) ⊆ Λ' := Set.inter_subset_inter_right _ (wild_le_off (cT.mono Set.sdiff_subset) (by have := d'.1; clear * - this; grind))
  replace u := u.mono (words_mono le); replace v := v.mono (words_mono le)
  replace w : Definable (allWords (j.comp ρ) S' z) W := w.mono (words_mono fun _ m => wild_le_off (cT.mono Set.sdiff_subset) d'.1 m.2)
  have co' : Coeffs ρ S' Λ' := ⟨fun _ m => off_anti Set.subset_union_left m.2, let ⟨F, cF, m⟩ := co.fresh;
    ⟨_, cF.union (c'.union cD), fun a o => ⟨m a (o.mono (by simp)), act_mem_off (o.mono (Set.compl_subset_compl.2 Set.subset_union_right))⟩⟩⟩
  have all {X} (a : Definable (words (ρ ∘ z) Λ') X) := a.mono (words_mono co'.off)
  have mem {a : R} (o : Lies S' a) : ρ a ∈ off ρ D := act_mem_off (o.mono d'.2.subset_compl_right)
  have out : words (ρ ∘ z) Λ' ≤ off ρ D := words_le (fun j => mem ((lies.apply j).mono sub)) fun _ m => off_anti Set.subset_union_right m.2
  have me : ρ e ∈ allWords ρ S' z := mem_words (act_mem_off (l.mono d'.2.subset_compl_left))
  have bound : plus (words (ρ ∘ z) Λ') (gain (ρ x') (ρ f) U) U V ≤ c / M := IsFormula.plus_le ⟨u, v, h.le⟩ fun X a lo _ =>
    (le_div_iff₀' pos).2 ((eq _ (isRanks (all u) (all a))).ge.trans (b X (a.mono (words_mono Set.inter_subset_left)) lo))
  refine (eq _ (isRanks (((all u).img me).along (allWords_le_comap j)) w)).trans_le ((le_div_iff₀' pos).1 (le_of_forall_pos_le_add fun ε p => ?_))
  obtain ⟨ψ, gen, o, keep⟩ := ((frequently_generic (κ := Unit) c' (lies.mono sub) (fun _ => hx) (fun _ => i) (fun _ => hf) (fun _ => co')
    (fun _ => ⟨u, v, h.le⟩) (half_pos p)).and_eventually ((homs_lies cD d'.2).and ((w.tendsto_homs le_rfl).eventually_le_const (half_pos p)))).exists
  have m := mul_mem (mul_mem (mem hf.lies) (act_mem_off o)) (mem hx.lies)
  have a := (u.mono out).img (mem hx.lies)
  have b := ((u.mono out).img m).sup (v.mono out)
  have k := (((a.mono le_top).img (f := ρ e) trivial).relDim_along (j := j) ((b.mono le_top).img (f := ρ e) trivial)).trans (relDim_img_img_eq_norm_mul a b l)
  rw [img_sup, ← img_comm (commute_off m l), ← img_comm (commute_off (mem hx.lies) l), along_sup, along_img, along_img (f := _ * _), map_mul, map_mul, ← coker, ← coker] at k
  refine (gain_le_coker (j.comp ρ ψ) lo (hx.keeps le_rfl w)).trans ((add_le_add k.le keep).trans ?_)
  rw [mul_div_assoc]; nlinarith [(abs_le.1 (gen ())).2, norm_nonneg e, rank_le_one e]

theorem isWeight_theta (t : ℝ) : IsWeight S z fun r => (1 - t) * r x - t * r y := .sub (.mul (.dim rep.isHom_x rep.idem_x) _) (.mul (.dim rep.isHom_y rep.idem_y) _)

theorem Bounded.scale (b : Bounded (words (ρ ∘ z) Λ) (ρ x) (ρ y) t c U V) (co : Coeffs ρ (S ∪ D) Λ) (h : IsFormula (words (ρ ∘ z) Λ) U V) (cD : D.Countable)
    (d : Disjoint S D) (l : Lies D e) : Bounded (allWords ρ S z) (ρ x) (ρ y) t (‖e‖ * c) (Formula.img U (ρ e)) (Formula.img V (ρ e)) := fun W w lo => by
  simpa only [along_id] using! (isWeight_theta rep t).scale rep.countable rep.lies_arrows b co h cD d l (.id N) w (by simpa)

theorem Bounded.along (b : Bounded (ratWords S z) x y t c U₀ V₀) (h : IsFormula (ratWords S z) U₀ V₀) :
    Bounded (allWords ρ S z) (ρ x) (ρ y) t c (Formula.along ρ U₀) (Formula.along ρ V₀) := fun W w lo => by
  simpa [theta] using (isWeight_theta rep t).scale (ρ := .id R) (D := ∅) rep.countable rep.lies_arrows b (by simpa using coeffs_lying rep.countable) h (by simp) (by simp)
    (lying R _).one_mem ρ w (by simpa)

theorem Bounded.all (b : Bounded (words (ρ ∘ z) Λ) (ρ x) (ρ y) t c U V) (co : Coeffs ρ S Λ) (h : IsFormula (words (ρ ∘ z) Λ) U V) :
    Bounded (allWords ρ S z) (ρ x) (ρ y) t c U V := by
  simpa using b.scale (D := ∅) (e := 1) rep (by simpa) h (by simp) (by simp) (lying R _).one_mem

theorem Between.all (b : Between (words (ρ ∘ z) Λ) (ρ x) (ρ y) s t c U V) (co : Coeffs ρ S Λ) (h : IsFormula (words (ρ ∘ z) Λ) U V) :
    Between (allWords ρ S z) (ρ x) (ρ y) s t c U V :=
  ⟨((summands rep le_rfl).subBounded_iff (h.top.mono (words_mono co.off)) (h.bot.mono (words_mono co.off))).2
    ((((summands rep co.off).subBounded_iff h.top h.bot).1 b.1).all rep co h), b.2.all rep co h⟩

end GaussianCohomology.Formula.Slices
