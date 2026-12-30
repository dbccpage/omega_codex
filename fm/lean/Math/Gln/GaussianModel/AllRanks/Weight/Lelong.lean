import Gln.GaussianModel.AllRanks.Weight.LongWords
import Gln.GaussianModel.AllRanks.Weight.Markov
import Gln.GaussianModel.AllRanks.Weight.LetterTraps
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Defs

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField Filter Finset

variable {E : Type} [VField E] {G : Maass.HaarGroup} {F : FunField (lin E) G} {α γ : Type*} [MulAction 𝔖 α] [MulAction 𝔖 γ] {r D w : ℝ}
  {f : Laurent.Frame} {g : ℕ → 𝔖} {M A : Letter F} {k : 𝒪 E}

theorem copy_apart {x : α} {y : γ} {g : 𝔖} (l : Lies (Set.range f) x) (h : g • f ⫫ y) : g • x ⫫ y := by
  simpa using ((l.of_frame (by simpa using h.symm.smul g⁻¹)).smul g : g • g⁻¹ • y ⫫ _).symm

theorem finsetSup_apart [Nominal γ] {y : γ} {t : Finset ℕ} {B : ℕ → F.K.Sub Unit} (h : ∀ a ∈ t, B a ⫫ y) : t.sup B ⫫ y :=
  sup_induction (p := (· ⫫ y)) bot_apart (fun _ a _ => sup_apart a) h

theorem exists_sup (p : Pairwise fun a b => g a • M ⫫ g b • M) (t : Finset ℕ) :
    ∃ P : Letter F, P.word = M.word.sys ^ #t ∧ P.B = t.sup (g · • M.B) ∧ P.op = 1 := by
  induction t using Finset.induction with
  | empty => exact ⟨_, Word.one_def.symm, rfl, rfl⟩
  | insert a t n h =>
    obtain ⟨P, e, b, o⟩ := h
    have : P ⫫ g a • M := Letter.apart (b ▸ finsetSup_apart fun c m => Letter.B_apart (p (ne_of_mem_of_not_mem m n))) (by simp [o])
    exact ⟨P.mul (g a • M).sys (by apart), by simp [Word.word_mul, ← Word.sys_word, e, b, o, n, pow_succ, sup_comm]⟩

theorem cdf_sup_le {A B : F.K.Sub Unit} (p : A ≠ ⊤) (q : B ≠ ⊤) (o : (A, k) ⫫ B) (s x) : cdf (A ⊔ B) k s x ≤ cdf A k s x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  obtain ⟨d, h, -⟩ := exists_cdf p k y ()
  have := cdf_mul (b := 1) (d' := 1) p q (apart_prod.2 ⟨o, one_apart.symm⟩) h ((hasLaw_iff q).1 fun s => ?_) one_apart.symm s
  · simpa [h] using this.le
  rw [rks_one, 𝒪.coe_one, map_one]; split_ifs with l
  exacts [by simp [rksQuot_of_within within_one l], by simp [rksQuot_eq_zero within_one.le (not_le.1 l)]]

section
variable (z : HasZeros F.var ⊤ M.B (F.emb (ran (M.op * k : E))) r D) (l : Lies (Set.range f) (M, k)) (p : Pairwise fun a b => g a • f ⫫ g b • f)
include z l p

theorem ht_twist_le (o : ∀ a, g a • f ⫫ A) (n i : ℕ) {B} (e : B = A.B ⊔ (range n).sup (g · • M.twist.B)) :
    F.var.ht (B ⊓ F.emb (sorted (fun a => ran ((g a • k : 𝒪 E) : E)) n (n - i))) ≤ F.var.ht B - (1 - rk B) * (n * r - i * D) := by
  obtain ⟨lM, lk⟩ := lies_prod.1 l
  have lo : Lies (Set.range f) (M.op : E) := 𝒪.lies_coe.2 (lM.of fun _ => congrArg Letter.op)
  have lB : Lies (Set.range f) M.B := lM.of fun _ => congrArg Letter.B
  have li {c : E} {Y} (h : Lies (Set.range f) c) (k : Lies (Set.range f) Y) : Lies (Set.range f) (imageBy F.emb c Y) := (lies_pair h k).of (by simp +contextual)
  have lY : Lies (Set.range f) (F.emb (ran (k : E))) := (𝒪.lies_coe.2 lk).of (by simp +contextual)
  obtain ⟨u, U, oA, -, h⟩ : ∃ u : E, IsUnit u ∧ u ⫫ A ∧ (∀ a ≥ n, u ⫫ g a • f) ∧
      ∀ a < n, ∀ Y, Lies (Set.range f) Y → imageBy F.emb u (g a • Y) = g a • imageBy F.emb (M.op : E) Y := by
    clear e
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n h =>
      obtain ⟨u, U, x, y, h⟩ := h
      refine ⟨g n • (M.op : E) * u, .mul (by simpa using M.isUnit) U, mul_apart (copy_apart lo (o n)) x,
        fun a m => mul_apart (copy_apart lo (p (by omega))) (y a (by omega)), fun a m Y q => ?_⟩
      obtain m | rfl := Nat.lt_succ_iff_lt_or_eq.1 m
      · rw [imageBy_mul, h a m Y q, imageBy_of_apart (by simpa using M.isUnit) (copy_apart lo (copy_apart (li lo q) (p m.ne)).symm)]
      · rw [imageBy_mul, imageBy_of_apart U (copy_apart q (y a le_rfl).symm).symm, smul_imageBy]
  have lZ := li lo lY
  rw [imageBy_emb] at lZ
  obtain ⟨P, -, b, -⟩ := exists_sup (fun a b n => copy_apart lM (copy_apart lM (p n).symm).symm) (range n)
  have d : Pairwise fun a b => Disjoint (g a '' Set.range f) (g b '' Set.range f) := fun a b n => by
    simp only [← Set.range_comp, Set.disjoint_range_iff]; exact Frame.apart_frame.1 (p n)
  have y := z.pow M.bdl M.ne_top lB lZ d n i
  rw [← sorted_eq_atLeast fun a _ b _ n => On.indep (On.image lZ (g a)) (On.image lZ (g b)) (d n)] at y
  simp only [← smul_eq_perm, ← b] at y
  obtain ⟨S, s, s'⟩ : (P.B, sorted (g · • F.emb (ran (M.op * k : E))) n (n - i)) ⫫ A := .prod (b ▸ finsetSup_apart fun a _ => copy_apart lB (o a))
    (sorted_induction (· ⫫ A) top_apart bot_apart sup_apart inf_apart (fun a _ => copy_apart lZ (o a)) _)
  have a : Lies Sᶜ A.B := s'.of fun _ => congrArg Letter.B
  have := (y.mul (.top A.bdl A.ne_top) P.bdl A.bdl P.ne_top A.ne_top (lies_prod.1 s) ⟨a, Class.top _⟩).ht_inf_le
    (sup_ne_top ⟨S, (lies_prod.1 s).1, a⟩ P.ne_top A.ne_top).lt_top
  have c : F.var.Subbundle₃ B := e ▸ Class.sup _ A.bdl (Class.finsetSup _ (by simp [M.twist.bdl]))
  have eB : imageBy F.emb u B = P.B ⊔ A.B := by
    rw [e, imageBy_sup, imageBy_of_apart U (by apart), sup_comm, b, apply_sup_eq_sup_comp _ (imageBy_sup _ u) (imageBy_bot _)]
    exact congrArg (· ⊔ _) (sup_congr rfl fun a m => (h a (mem_range.1 m) _ (li (lies_inverse lo) lB)).trans (congrArg _ M.imageBy_twist))
  rw [← ht_imageBy (Class.inf _ c (F.bundle_emb _)) U, ← ht_imageBy c U, ← rk_imageBy F.emb U B, imageBy_inf _ U, eB, Hom.map_sorted,
    map_sorted (imageBy F.emb u) (by simp [imageBy_top, ran_eq_top.2 U]) (imageBy_bot _) (imageBy_sup _ _) (imageBy_inf _ U),
    sorted_congr (Y := (g · • F.emb (ran (M.op * k : E)))) fun a m => by simpa using h a m _ lY]
  simpa using this

theorem corank_le (T : Seed F w) (oA : A ⫫ T.z) (o : ∀ a, g a • f ⫫ (A, T.z)) {n i L : ℕ} {P : Letter F} (e : P.B = A.B ⊔ (range n).sup (g · • M.twist.B))
    (hi : i ≤ n) (hL : L ≤ n) (pos : 0 < L) (d : ∀ a < L, P.op ∣ 1 - g a • k) : 1 - rk (T.fat.ker P.B) - rksQuot 0 (T.fat.ker P.B) P.op ≤
      T.unit * (1 - rk P.B) * ((w + P.word.deg) * (1 + n / (i + 1) / L) - (n * r - i * D)) := by
  obtain ⟨lM, lk⟩ := lies_prod.1 l
  have lB : Lies (Set.range f) M.twist.B := lM.of fun g e => by rw [← Letter.smul_B, M.smul_twist, e]
  have oP : P.B ⫫ T.z := e ▸ sup_apart (by apart) (finsetSup_apart fun a _ => copy_apart lB (apart_prod.1 (o a)).2)
  have ρ : T.unit * (w * (1 - rk P.B) + F.var.ht P.B) = T.unit * (1 - rk P.B) * (w + P.word.deg) := by rw [Word.deg_word]; field_simp [P.pos.ne']
  have q := div_pos (mul_pos (mul_pos T.pos P.pos) (add_pos_of_pos_of_nonneg T.width P.word.deg_nonneg)) (Nat.cast_pos.2 pos)
  obtain ⟨t, s, c, h⟩ := exists_positions (k := (g · • k)) (fun a b n => (copy_apart lk (copy_apart lk (p n).symm).symm).comm) (T.fat.ker P.B) hi q.le
  replace c : #t ≤ L := Nat.cast_le.1 (le_of_mul_le_mul_right (c.trans ((T.corank_le P.bdl oP).trans_eq (by rw [ρ]; field_simp))) q)
  obtain ⟨σ, b⟩ := Equiv.Perm.exists_extending_pair (fun a : t => (⟨a, mem_range.1 (s a.2)⟩ : Fin n)) (fun a => (t.equivFin a).castLE (c.trans hL))
    (by simp [Function.Injective]) (by simp [Function.Injective])
  obtain ⟨π, x, y⟩ := Frame.exists_perm (a := fun a : Fin n => g a • f) (b := fun a => g (σ a) • f) (fun _ _ n => p (Fin.val_ne_of_ne n))
    (fun _ _ n => p (Fin.val_ne_of_ne (σ.injective.ne n))) (fun _ => o _) fun _ => o _
  have y {α : Type} [MulAction 𝔖 α] {x : α} (l : Lies (Set.range f) x) (a : Fin n) : π • g a • x = g (σ a) • x :=
    (mul_smul ..).symm.trans (l.congr (Set.forall_mem_range.2 (Frame.smul_eq_iff.1 (y a))))
  simp only [Prod.smul_mk, Prod.mk.injEq] at x
  have fix : π • P.B = P.B := .symm <| eq_of_le_of_rk_le (by
    rw [e, FunField.smul_sup, ← Letter.smul_B, x.1]
    refine sup_le_sup_left (Finset.sup_le fun a m => ?_) _
    refine le_trans (by simpa using (y lB (σ.symm ⟨a, mem_range.1 m⟩)).ge) (show π • g (σ.symm ⟨a, mem_range.1 m⟩) • M.twist.B ≤ _ from ?_)
    exact (perm π).mono (le_sup (f := (g · • M.twist.B)) (by simp))) rk_smul.le
  have := h (π⁻¹ • P.op) fun a m => by
    obtain ⟨u, j⟩ := d (σ ⟨a, mem_range.1 (s m)⟩) (by rw [b ⟨a, m⟩]; exact (t.equivFin _).2.trans_le c)
    exact ⟨π⁻¹ • u, by simp [← smul_mul', ← j, ← y lk, smul_sub]⟩
  rw [← rksQuot_smul π, 𝒪.coe_smul, smul_inv_smul, ← T.fat.map_smul x.2 oP, fix] at this
  grw [this, T.excess_fat_ker_le P.bdl oP, ht_twist_le z l p (fun a => (apart_prod.1 (o a)).1) n i e]
  exacts [by linear_combination ρ, T.pos.le, (Frame.apart_iff.2 (Class.sorted (On _) fun a _ => on_ran
    (apart_frame_iff.1 (𝒪.coe_apart (copy_apart lk (apart_prod.1 (o a)).2))))).symm]

end

variable [HasPure E]

theorem exists_test (z : HasZeros F.var ⊤ M.B (F.emb (ran (M.op * k : E))) r D) {Λ τ : ℝ} {L : ℕ} (u : 0 ≤ Λ) (pos : 0 < L) (t : τ ∈ Set.Ioc 0 1) :
    ∃ X : Word F, (∀ s < Λ, ∀ x, X.cdf s x ≤ L * cdf M.twist.B (1 - k) s x) ∧ ∀ w (T : Seed F w) (n : ℕ) (Q : Word F), M.word ^ n ∣ Q →
      T.fat.vol (Q.twist * X) ≤ T.unit * Λ * ((w + Q.deg + X.deg) * (1 + τ⁻¹ / L) - (n + L) * (r - τ * D)) := by
  obtain ⟨f, l⟩ := exists_frame (M, k)
  obtain ⟨fr, p, -⟩ := Frame.exists_family ℕ ()
  choose g e using fun i => Frame.exists_smul_eq f (fr i)
  simp only [← e] at p
  have lM : Lies (Set.range f) M.twist := l.of (by simp +contextual)
  have ap {α β : Type} [MulAction 𝔖 α] [MulAction 𝔖 β] {x : α} {y : β} (h : Lies (Set.range f) x) (k : Lies (Set.range f) y) :
    Pairwise fun a b => g a • x ⫫ g b • y := fun a b n => copy_apart h (copy_apart k (p n).symm).symm
  obtain ⟨P, -, b, -⟩ := exists_sup (ap lM lM) (range L)
  have small a (m : a < L) s x : cdf P.B (g a • (1 - k)) s x ≤ cdf M.twist.B (1 - k) s x := by
    obtain ⟨R, -, c, -⟩ := exists_sup (ap lM lM) ((range L).erase a)
    rw [b, ← insert_erase (mem_range.2 m), sup_insert, ← c]
    exact (cdf_sup_le (g a • M.twist).ne_top R.ne_top (c ▸ finsetSup_apart fun _ m => Letter.B_apart
      (ap (y := (M.twist.B, 1 - k)) lM (lies_pair (lM.of fun _ => congrArg Letter.B) (lies_sub lies_one (lies_prod.1 l).2)) (ne_of_mem_erase m))).symm ..).trans cdf_smul.le
  have row m (h : m ≤ L) : ∃ d : 𝒪 E, d ⫫ (fun a => g (L + a) • f) ∧ Within 0 Λ (d : E) ∧ (∀ a < m, d ∣ g a • (1 - k)) ∧
      ∀ s < Λ, ∀ x, cdf P.B d s x ≤ m * cdf M.twist.B (1 - k) s x := by
    induction m with
    | zero =>
      obtain ⟨d, w⟩ := HasPure.out (F := E) Λ
      obtain ⟨π, o⟩ := exists_apart_copy d fun a => g (L + a) • f
      have i := (w.smul π).mono u le_rfl
      refine ⟨.mk _ i.le, 𝒪.coe_apart_iff.1 o, i, by simp, fun s l x => ?_⟩
      obtain ⟨_, _, y, rfl⟩ := x.exists_point
      rw [cdf, y.rksQuot_space, rksQuot_eq_zero (y.hom.within_map.2 (by exact w.smul π)).le l]; simp
    | succ m ih =>
      obtain ⟨d, o, w, q, c⟩ := ih (by omega)
      have o' : g m • (1 - k) ⫫ fun a => g (L + a) • f := copy_apart (lies_sub lies_one (lies_prod.1 l).2) (Frame.apart_pi.2 fun _ => p (by omega))
      obtain ⟨γ, -, _, i⟩ := exists_isRow_apart (𝒪.coe_apart o') (𝒪.coe_apart o)
      refine ⟨g m • (1 - k) + d * 𝒪.ofConst E γ, by apart, (i.within (r := 0) (𝒪.v_nonneg _) w).mono (by simp) le_rfl,
        Nat.forall_lt_succ_right.2 ⟨fun a l => dvd_trans (𝒪.coe_divides.1 (by exact i.right)) (q a l), 𝒪.coe_divides.1 (by exact i.left)⟩, fun s l x => ?_⟩
      grw [cdf_add_le, small m h, cdf_le_of_dvd (dvd_mul_right d _), c s l]; push_cast; linarith
  obtain ⟨d, o, W, q, c⟩ := row L le_rfl
  let X : Letter F := ⟨P.B, d, P.bdl, P.ne_top, _, W⟩
  refine ⟨X.word, c, fun w T n Q ⟨R, e⟩ => ?_⟩
  obtain ⟨N, eN, bN, oN⟩ := exists_sup (ap lM lM) ((range n).map (addLeftEmbedding L))
  have oX a : X ⫫ g (L + a) • f := Letter.apart (M := X)
    (show P.B ⫫ _ from b ▸ finsetSup_apart fun i m => Letter.B_apart (copy_apart lM (p (by simp at m; omega)))) (o.symm.apply a).symm
  have NX : N ⫫ X := Letter.apart (bN ▸ finsetSup_apart (forall_mem_map.2 fun a _ => Letter.B_apart (copy_apart lM (oX a).symm))) (by simp [oN])
  obtain ⟨A, rfl, oA⟩ := R.exists_apart T.z
  obtain ⟨π, o⟩ := exists_apart_copy (N.mul X NX, fun a => g a • f) (A.twist, T.z)
  obtain ⟨o₁, o⟩ := prod_apart.1 o
  obtain ⟨o₁, o₂⟩ := apart_prod.1 o₁
  obtain ⟨S, eS, oS, bS, dS⟩ : ∃ S : Letter F, S.word = Q.twist * X.word ∧ S ⫫ T.z ∧ S.B = A.twist.B ⊔ (range (L + n)).sup (fun a => (π * g a) • M.twist.B) ∧ S.op = π • d := by
    refine ⟨A.twist.mul _ o₁.symm, ?_, Letter.mul_apart (by apart) o₂, congrArg (_ ⊔ ·) ?_, by simp [oN, X]⟩
    · simp only [Word.word_mul, Word.word_smul, eN, e, ← Word.twist_word, Word.sys_twist, map_mul, map_pow, card_map, card_range]; ac_rfl
    change perm π (N.B ⊔ P.B) = _
    rw [sup_comm, bN, b, ← sup_union, ← range_add_eq_union, Hom.map_finsetSup]; simp only [mul_smul]; rfl
  have j : (⌊τ * ↑(L + n)⌋₊ : ℝ) ≤ τ * ↑(L + n) := Nat.floor_le (mul_nonneg t.1.le (by positivity))
  have := corank_le (g := fun a => π * g a) z l (fun a b n => by simpa [mul_smul] using p n) T (Letter.twist_apart oA) (fun a => by rw [mul_smul]; exact o.apply a) bS
    (i := ⌊τ * ↑(L + n)⌋₊) (Nat.cast_le.1 (j.trans (mul_le_of_le_one_left (by positivity) t.2))) (by omega) pos
    fun a l => let ⟨c, e⟩ := q a l; ⟨π • c, by rw [dS, ← smul_mul', ← e]; simp [mul_smul, smul_sub]⟩
  rw [← eS, T.fat.vol_word oS, div_le_iff₀ S.pos]
  refine (colen_le (dS ▸ W.smul π) _).trans ((mul_le_mul_of_nonneg_left this u).trans ?_)
  rw [← mul_assoc, mul_right_comm _ _ (1 - rk S.B), mul_comm T.unit Λ, mul_assoc Λ T.unit, eS, Word.deg_mul, Word.deg_twist, ← add_assoc]
  refine mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left ?_ ?_) ?_) (mul_nonneg u (mul_pos T.pos S.pos).le)
  · gcongr _ + ?_ / _; rw [div_le_iff₀ (by positivity), le_inv_mul_iff₀ t.1]; exact (Nat.lt_floor_add_one _).le
  · linarith [T.width, Q.deg_nonneg, X.word.deg_nonneg]
  · have := mul_le_mul_of_nonneg_right j z.nonneg; push_cast at this ⊢; linarith

theorem cdf_twist_le (M : Letter F) (k : 𝒪 E) (s t : ℝ) (x) : M.word.cdf s x + cdf M.twist.B k t x ≤ 1 + cdf M.B (M.op * k) (s + t) x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  have := rksQuot_sylvester (m := y.hom M.op) (a := y.hom k) (by simp) (by simp) (by simp) (fun _ => y.ran_mul_le M.imageBy_twist.le) s t
  simpa [Word.cdf, cdf, add_div, M.pos.ne'] using div_le_div_of_nonneg_right this M.pos.le

theorem HasElementaryDivisorBound.state {M : ℝ → Word F} {f φ : F.Space → ℝ} (h : HasElementaryDivisorBound M (f + φ) r) (a : Tracks M f) {g : C(F.Space, ℝ)} {δ ε : ℝ} (d : 0 < δ)
    (u : ∀ x, g x ≤ 1) (s : ∀ x, φ x < δ → g x ≤ 0) (p : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ l in long F, ∀ n : ℕ, M j ^ n ∣ l.1.word → l.1.size * l.2 g + n * j * (r - ε) ≤ l.1.size * (1 + ε) := by
  obtain q | q := le_or_gt r ε
  · filter_upwards [eventually_ge_atTop 0] with j o
    filter_upwards [long_state] with l m n _
    nlinarith [m.le u, l.1.size_pos, mul_nonneg n.cast_nonneg o]
  obtain ⟨D, h⟩ := h
  obtain ⟨τ, t, b⟩ := exists_pos_mul_lt p (max D ε)
  obtain ⟨L, pos, c⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat τ⁻¹).eventually_le_const (div_pos p four_pos))).exists
  have η : 0 < ε / 16 / L := by positivity
  filter_upwards [h (div_pos d four_pos) η, a.high (div_pos d four_pos) η, eventually_gt_atTop 0] with j h a o
  generalize M j = Q at *
  induction Q with | h M =>
  obtain ⟨k, h⟩ := h
  obtain ⟨Λ, w, eΛ⟩ : ∃ Λ > 0, Λ = j * δ / 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨X, lo, hi⟩ := exists_test h.zeros w.le pos ⟨t, by nlinarith [le_max_right D ε]⟩
  have key x : (Λ • g - X.exponent) x ≤ Λ * (ε / 4) := by
    dsimp
    obtain l | l := lt_or_ge (φ x) δ
    · nlinarith [s x l, Word.exponent_nonneg (Q := X) (x := x)]
    have : Λ * (1 - ε / 8) ≤ X.exponent x := le_of_tendsto (x := nhdsWithin Λ (Set.Iio Λ)) (((continuous_mul_const _).tendsto Λ).mono_left nhdsWithin_le_nhds) <| by
      filter_upwards [Ioo_mem_nhdsLT w] with s m
      have i : cdf M.twist.B (1 - k) s x ≤ 2 * (ε / 16 / L) := by
        linarith [cdf_twist_le M (1 - k) (j * (f x + δ / 4)) s x, a x, (cdf_mono (s := j * (f x + δ / 4) + s) (by dsimp; nlinarith [m.2])).trans (h.small x)]
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) m.1.le) (Word.mul_le_exponent s)
      grw [lo s m.2, i]; apply le_of_eq; field_simp; ring
    nlinarith [u x]
  filter_upwards [long_state, long_size (X.deg * (1 + τ⁻¹ / L) / (ε / 4)), long_index X (ε := Λ * (ε / 4)) (by positivity)] with l m z i n d
  have k := m.le key
  rw [m.sub, m.smul] at k
  have k : Λ * (l.2 g - ε / 2) ≤ l.1.index X := by linarith [(abs_le.1 i).1]
  rw [Framed.index, le_div_iff₀ (mul_pos l.1.seed.pos l.1.size_pos), mul_mul_mul_comm, mul_comm Λ] at k
  replace k := le_of_mul_le_mul_left (k.trans (hi _ _ n _ d)) (mul_pos l.1.seed.pos w)
  rw [div_le_iff₀ (by positivity)] at z
  have : n * (j * (r - ε)) ≤ (n + L) * (j * (r - τ * D)) := by
    have := sub_pos.2 q
    gcongr; exacts [by simp, by nlinarith [le_max_left D ε]]
  rw [← Framed.size] at k
  linarith [mul_le_mul_of_nonneg_left c l.1.size_pos.le]

end Grand.Weight
