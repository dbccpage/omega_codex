import Gln.GaussianModel.AllRanks.Weight.LongWords
import Gln.GaussianModel.AllRanks.Weight.Sections.Division
import Gln.GaussianModel.MaassForms.Curve.Values

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField Weight Filter Topology

variable {E : Type} [VField E] {G : Maass.HaarGroup} {F : FunField (lin E) G} {A B : F.K.Sub Unit} {z z' : Laurent.Frame} {w ε δ : ℝ}

namespace FunField.FatPoint

variable (Ψ : F.FatPoint (.id E) z)

def Stable (B : F.K.Sub Unit) (ε : ℝ) : Prop :=
  ∃ e : E, 0 ≤ v e ∧ e * e = e ∧ ‖e‖ = 1 - rk B ∧ e ⫫ z ∧ (1 - ε) * (1 - rk (Ψ.ker B)) ≤ rksQuot 0 (Ψ.ker B) e

def shift (o : A ⫫ z) (l : Lies (Set.range z') (z, A)) : F.FatPoint (.id E) z' where
  ker B := Ψ.ker (A ⊔ B)
  map_smul {g B} e h := by
    have e := Prod.mk.inj (l.fixed (Set.forall_mem_range.2 (Frame.smul_eq_iff.1 e)))
    rw [← Ψ.map_smul e.1 (sup_apart o (apart_prod.1 (l.of_frame h)).1), FunField.smul_sup, show g • A = A from e.2]
  map_le a b c h := Ψ.map_le (apart_prod.1 (l.of_frame a)).1 (sup_apart o (apart_prod.1 (l.of_frame b)).1) (sup_apart o (apart_prod.1 (l.of_frame c)).1)
    ((imageBy_sup ..).trans_le (sup_le_sup (imageBy_le_of_apart (apart_prod.1 (l.of_frame a)).2) h))
  map_top := by simp [Ψ.map_top]

def copy (g : 𝔖) (Ψ : F.FatPoint (.id E) (g • z)) : F.FatPoint (.id E) z where
  ker B := g⁻¹ • Ψ.ker (g • B)
  map_smul {h B} e o := by simpa [mul_smul] using congrArg (g⁻¹ • ·) (Ψ.map_smul (g := g * h * g⁻¹) (by simp [mul_smul, e]) (o.smul g))
  map_le {c B B' a} p q r l m := by
    have := Ψ.map_le (a := g • a) (p.smul g) (q.smul g) (r.smul g) (smul_imageBy.ge.trans ((perm g).mono l)) (by simpa [Converse.perm_eq] using (perm g).mono m)
    simpa [Converse.perm_eq] using (perm g⁻¹).mono this
  map_top := by simp [Ψ.map_top, ← Converse.perm_eq]

theorem exists_normal (t : rk (Ψ.ker ⊥) < 1) : ∃ (z' : Laurent.Frame) (Ψ' : F.FatPoint (.id E) z'), Lies (Set.range z') z ∧
    ∀ B a s, B ⫫ z' → a ⫫ z' → rksQuot s (Ψ.ker B) a = (1 - rk (Ψ.ker ⊥)) * rksQuot s (Ψ'.ker B) a := by
  obtain ⟨p, h⟩ := exists_projAlong (Ψ.ker ⊥)
  obtain ⟨f, m, i, o, o', n, α, β, c⟩ := exists_corner h.idem h.int (norm_pos_iff.1 (by simpa [h.rank])) z
  obtain ⟨z', l⟩ := exists_frame (z, f, β, p)
  simp only [lies_prod] at l
  have comm {a : E} (h : a ⫫ z') i : β i * a = a * β i := ((l.2.2.1.apply i).of_frame h).commute.symm
  have key B (b : B ⫫ z') : ∃ X, (∀ x, ran x ≤ X ↔ ∀ i, ran (β i * x) ≤ Ψ.ker B) ∧
      ∀ a s, a ⫫ z' → rksQuot s (Ψ.ker B) a = (1 - rk (Ψ.ker ⊥)) * rksQuot s X a := by
    obtain ⟨q, k, _⟩ := exists_projAlong_apart (Ψ.ker_apart (l.1.of_frame b) (l.2.1.of_frame b) o'.symm)
    have e := h.mul_of_le k (Ψ.mono bot_apart (l.1.of_frame b) bot_le)
    have e' : q * (p * q) = q := by rw [← mul_assoc, e, k.idem]
    have mul {x : E} (h : x ⫫ f) y : f * x * (f * y) = f * (x * y) := by rw [h.commute.mul_mul_mul_comm, i]
    have u : p * q ⫫ f := by apart
    have P : ProjAlong _ (∑ i, α i * (f * (p * q)) * β i) := ⟨le_v_sum fun i _ =>
      v_mul_nonneg (v_mul_nonneg (c.left i) (v_mul_nonneg (v_const_nonneg m) (v_mul_nonneg h.int k.int))) (c.right i),
      by rw [c.map_mul, mul u, mul_assoc p, e, mul u, mul_assoc p, e'], rfl⟩
    have left : f * p * (f * (p * q)) = f * (p * q) := by rw [mul o.symm, ← mul_assoc p, h.idem]
    have fix i : f * p * β i = β i := by simpa [Finset.mul_sum, ← mul_assoc, c.mul] using congrArg (β i * ·) c.sum
    refine ⟨ran (1 - ∑ i, α i * (f * (p * q)) * β i), fun x => ?_, fun a s y => ?_⟩
    · have d i : f * (p * q) * β i = p * q * β i := by rw [← u.commute.eq, mul_assoc, ← fix, ← mul_assoc f, ← mul_assoc f, ‹f * f = f›]
      simp only [P.ran_le, k.ran_le]
      refine ⟨fun y i => ?_, fun y => by simp only [mul_assoc (α _), d]; simp [Finset.sum_mul, mul_assoc, y]⟩
      replace y := congrArg (β i * ·) y
      rw [← mul_assoc, c.apply_mul, left, d] at y
      rw [← e', mul_assoc, ← mul_assoc _ _ x, y]; simp
    have d : Commute a (f * p) := ((lies_mul l.2.1 l.2.2.2).of_frame y).commute
    have : (∑ i, α i * (f * (p * q)) * β i) * a = ∑ i, α i * (f * (p * q) * a) * β i := by simp only [Finset.sum_mul, mul_assoc, comm y]
    rw [P.rksQuot, this, c.rks_map (by rw [← mul_assoc, left]) (by rw [d.right_comm, mul u, mul_assoc p, e]), mul_assoc f,
      rks_const_mul (mul_apart u (l.2.1.of_frame y)).symm m, k.rksQuot, ← h.rank, mul_assoc p,
      (rks_int_mul_le h.int s _).antisymm (by simpa [← mul_assoc, e, k.idem] using rks_int_mul_le k.int s (p * (q * a)))]
    linear_combination -rks s (q * a) * (c.rank - n * o.rank_mul)
  choose! X a b using key
  refine ⟨z', ⟨X, fun {g B} e o => eq_of_forall_le_iff (ran_surjective.forall.2 ((MulAction.surjective g).forall.2 fun x => ?_)),
    fun p q r h k => (a _ r _).2 fun i => ?_, top_unique (ran_one (E := E) ▸ (a _ top_apart 1).2 (by simp [Ψ.map_top]))⟩, l.1, fun B x s o => b B o x s⟩
  · have f := (Set.forall_mem_range (p := fun s => g s = s)).2 (Frame.smul_eq_iff.1 e)
    have k (x : E) (Y : (lin E).Sub Unit) : ran (g • x) ≤ g • Y ↔ ran x ≤ Y := by rw [← smul_ran]; exact (perm g).le_iff
    rw [k, a _ o, a _ (e ▸ o.smul g), Ψ.map_smul (l.1.fixed f) (l.1.of_frame o)]
    exact forall_congr' fun i => by rw [← k (β i * x), smul_mul', (l.2.2.1.apply i).fixed f]
  rw [ValuedFieldHom.id_apply, ← mul_assoc, comm p, mul_assoc]
  exact Ψ.map_le (l.1.of_frame p) (l.1.of_frame q) (l.1.of_frame r) h ((a _ q _).1 k i)

end FunField.FatPoint

namespace Weight

theorem h0_sup_le (o : A ⫫ B) (p : 0 ≤ w) : (1 - rk B) * (w - F.var.h0 A w) ≤ w - F.var.h0 (A ⊔ B) w := by
  obtain ⟨X, ⟨r, e⟩, k⟩ : ∃ X, (rk X = 1 - rk B ∧ B ⊓ F.emb X = ⊥) ∧ X ⫫ A := by
    refine o.symm.exists_fresh ?_ fun g f X ⟨a, b⟩ => ⟨by simpa, by simpa [f] using congrArg (g • ·) b⟩
    obtain ⟨Y, e⟩ := F.const_iff.1 (F.var.const_val F.var.rational_base (F.field B))
    obtain ⟨X, c⟩ := exists_isCompl Y
    have r := rk_sup_add_inf Y X
    rw [c.sup_eq_top, c.inf_eq_bot, ← F.emb.rk_eq Y, e, (F.var.val _).rk_eq (F.field B)] at r
    have := (F.var.val F.var.base).inf_le (F.field B) (F.field (F.emb X))
    rw [← e, F.var.val_const _ (F.const_emb X), ← Hom.map_inf, c.inf_eq_bot, Lax.map_bot, le_bot_iff, ← rk_eq_zero, (F.var.val _).rk_eq (F.field _)] at this
    exact ⟨X, by simp at r; linarith, rk_eq_zero.1 this⟩
  have s := rk_sup_add_inf B (F.emb X)
  have t := rk_sup_add_inf (A ⊔ B) (F.emb X)
  have i : A ⫫ F.emb X := by apart
  have u := corank_sup (A := A) (B := B ⊔ F.emb X) (by apart)
  simp only [e, rk_bot, add_zero, Emb.rk_eq, r, sup_assoc] at s t
  have d : A ⊓ F.emb X = (A ⊔ B) ⊓ F.emb X := eq_of_le_of_rk_le (inf_le_inf_right _ le_sup_left) <| by
    rw [Indep.rk_inf (apart_iff_indep.1 i), Emb.rk_eq, r]; rw [s] at u; linarith [corank_sup o]
  have h := F.var.h0_sup_inf (F.field (A ⊔ B)) (F.field (F.emb X)) w
  have c := F.var.h0_inf_pow (F.field A) (F.const_emb X) i w
  have m := F.var.h0_mono (F.field (A ⊔ B ⊔ F.emb X)) (F.field _) le_top w
  simp only [F.var.h0_const (F.const_emb X), F.var.h0_const (Class.top _), max_eq_left p, Emb.rk_eq, r, ← d] at h c m
  simp at c m
  linarith

namespace Word

variable {P Q : Word F} {M N : Letter F}

def sections (Q : Word F) (w : ℝ) : ℝ := Q.lift (fun M => (w - F.var.h0 M.B w) / (1 - rk M.B)) (by simp [smul_eq_perm])

theorem sections_eq (M : Letter F) : M.word.sections w = w + M.word.deg - F.var.h1 M.B w / (1 - rk M.B) := by
  rw [sections, lift_word, deg_word, Maass.Curve.Var.h1]; field_simp [M.pos.ne']; ring

theorem sections_le (Q : Word F) (w) : Q.sections w ≤ w + Q.deg := by
  induction Q with | h M =>
  exact (sections_eq M).trans_le (sub_le_self _ (div_nonneg (sub_nonneg.2 (by linarith [F.var.le_ht M.bdl w])) M.pos.le))

theorem sections_mono (p : 0 ≤ w) : P ∣ Q → P.sections w ≤ Q.sections w := by
  rintro ⟨Q, rfl⟩
  induction P, Q using ind₂ with | h M N h =>
  rw [← word_mul h, sections, sections, lift_word, lift_word, Letter.mul_B, corank_sup (by apart), div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' N.pos).2 (h0_sup_le (by apart) p)) M.pos.le

theorem exists_factor {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} (o : M ⫫ z) (e : M.word = P * Q) : ∃ (N L : Letter F) (h : N ⫫ L), N.word = P ∧ L.word = Q ∧ N ⫫ z ∧ L ⫫ z ∧ N.mul L h = M := by
  obtain ⟨L, rfl, b⟩ := Q.exists_apart z
  obtain ⟨N, rfl, h⟩ := P.exists_apart (L, z)
  obtain ⟨h, a⟩ := apart_prod.1 h
  obtain ⟨g, rfl⟩ := word_eq.1 (e.trans (word_mul h).symm)
  obtain ⟨f, p, q⟩ := (Letter.mul_apart (o := h) a b).exists_glue (g := g) (h := 1) (by simpa)
  rw [one_smul] at q
  exact ⟨f • N, f • L, h.smul f, word_smul, word_smul, q ▸ a.smul f, q ▸ b.smul f, by simp [← p, Letter.ext_iff]⟩

theorem isJoin {n : ℕ} (e : N.word = M.word ^ n) : IsJoin M.B n N.B := by
  induction n generalizing N with
  | zero => obtain ⟨g, rfl⟩ := word_eq.1 e; simpa using .zero
  | succ n k =>
    obtain ⟨z, o⟩ := Frame.exists_fresh N
    obtain ⟨N, L, h, a, b, -, -, rfl⟩ := exists_factor o.symm (e.trans (pow_succ ..))
    obtain ⟨g, rfl⟩ := word_eq.1 b
    exact .succ g (k a) (show N.B ⫫ (g • M).B by apart)

end Word

namespace Seed

variable (T : Seed F w) {M : Letter F} (o : M ⫫ T.z)
include o

theorem corank_eq : 1 - rk (T.fat.ker M.B) = T.unit * (1 - rk M.B) * M.word.sections w := by
  rw [T.corank (by apart), Word.sections, Word.lift_word]; field_simp [M.pos.ne']

theorem near (p : 0 < δ) (h : 1 + w + M.word.deg ≤ (1 + δ) * M.word.sections w) : 0 < 1 - rk (T.fat.ker M.B) ∧ ∀ B, F.var.Subbundle₃ B → B ⫫ (T.z, M.B) →
    |1 - rk (T.fat.ker (M.B ⊔ B)) - (1 - rk (T.fat.ker M.B)) * (1 - rk B)| ≤ δ * (1 - rk (T.fat.ker M.B)) * (1 + F.var.ht B) := by
  have l := M.word.sections_le w
  have u := mul_pos T.pos M.pos
  refine ⟨T.corank_eq o ▸ mul_pos u (by nlinarith), fun B b k => ?_⟩
  obtain ⟨_, k⟩ := apart_prod.1 k
  rw [abs_of_nonneg]
  · grw [T.corank_le (Class.sup _ M.bdl b) (by apart)]
    rw [T.corank_eq o, corank_sup k.symm, ht_sup_of_indep M.bdl b k.symm, ← (div_eq_iff M.pos.ne').1 Word.deg_word.symm |>.symm]
    have : (1 - rk B) * (w + M.word.deg - M.word.sections w) + F.var.ht B ≤ δ * M.word.sections w * (1 + F.var.ht B) := by
      nlinarith [F.var.ht_nonneg b, rk_nonneg B]
    linarith [mul_le_mul_of_nonneg_left this u.le]
  rw [T.corank (by apart), T.corank (by apart)]
  linarith [mul_le_mul_of_nonneg_left (h0_sup_le k.symm T.width.le) T.pos.le]

end Seed

theorem exists_fatPoint_stable_index_eq (s : Finset (Letter F)) (p : 0 < ε) (z : Laurent.Frame) : ∃ P : Word F, ∃ δ > 0, ∀ w (T : Seed F w) (Q : Word F), Q.Regular w δ →
    ∃ (Ψ : F.FatPoint (.id E) z) (κ : ℝ), |κ - 1| ≤ ε ∧ Ψ.Near 1 ε ∧ (∀ M ∈ s, M.B ⫫ z → Ψ.Stable M.B ε) ∧ ∀ X, (Framed.mk T (Q * P)).index X = κ * Ψ.vol X := by
  choose j δ d div using fun M : Letter F => exists_division M.bdl M.ne_top p
  obtain ⟨η, q, l, l'⟩ := ((eventually_le_nhds p).and ((eventually_all_finset s).2 fun M _ => eventually_le_nhds (d M))).exists_gt
  obtain ⟨P, eP⟩ : ∃ P, P = ∏ M ∈ s, M.word.sys ^ j M := ⟨_, rfl⟩
  obtain ⟨δ, d, small⟩ := (ContinuousAt.eventually_lt (f := fun δ : ℝ => 1 + δ * P.deg) (g := fun δ => (1 + η) * (1 - δ)) (x₀ := 0)
    (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  refine ⟨P, δ, d, fun w T Q r => ?_⟩
  have reg R (h : R ∣ P.twist) : 1 + w + (Q.twist * R).deg ≤ (1 + η) * (Q.twist * R).sections w := by
    have a : R.deg ≤ P.deg := h.elim fun _ e => by simp [← P.deg_twist, e]
    have b : 1 + (1 - δ) * (w + Q.deg) ≤ Q.twist.sections w := by
      rw [Word.Regular] at r; rw [← Q.deg_twist] at r ⊢
      generalize Q.twist = Q at r
      induction Q; rw [Word.lift_word] at r; rw [Word.sections_eq]; linarith
    have c := Q.deg_twist ▸ Q.twist.sections_le w
    grw [← Word.sections_mono T.width.le (dvd_mul_right ..), ← b, Word.deg_mul, Word.deg_twist]
    nlinarith [P.deg_nonneg, mul_le_mul_of_nonneg_right small.le (add_nonneg T.width.le Q.deg_nonneg)]
  obtain ⟨A, eA, o⟩ := (Q.twist * P.twist).exists_apart T.z
  have rA := eA ▸ reg _ dvd_rfl
  obtain ⟨pos, near⟩ := T.near o q rA
  obtain ⟨z₁, l₁⟩ := exists_frame (T.z, A.B)
  obtain ⟨z₂, Ψ, l₂, e⟩ := (T.fat.shift (Letter.B_apart o) l₁).exists_normal (by simpa [FatPoint.shift] using pos)
  obtain ⟨g, rfl⟩ := Frame.exists_smul_eq z z₂
  have ap {α : Type} [MulAction 𝔖 α] {x : α} (h : x ⫫ z) : g • x ⫫ (T.z, A.B) := l₁.of_frame (l₂.of_frame (h.smul g))
  replace e {B a} s (b : B ⫫ z) (h : a ⫫ z) : rksQuot s (T.fat.ker (A.B ⊔ g • B)) (g • a) = (1 - rk (T.fat.ker A.B)) * rksQuot s ((Ψ.copy g).ker B) a := by
    rw [← rksQuot_smul (a := a) g]; simpa [FatPoint.shift, FatPoint.copy] using e _ _ s (b.smul g) (h.smul g)
  have c {B} (b : B ⫫ z) := e 0 b one_apart
  simp only [smul_one, rksQuot_of_within within_one le_rfl] at c
  have ρ := add_pos_of_pos_of_nonneg T.width A.word.deg_nonneg
  refine ⟨Ψ.copy g, A.word.sections w / (w + A.word.deg), ?_, fun B b h => ?_, fun M m h => ?_, fun X => ?_⟩
  · have := A.word.sections_le w
    rw [abs_of_nonpos (by simpa [div_le_one ρ]), neg_sub, sub_le_comm, le_div_iff₀ ρ]; nlinarith
  · have := near _ (bundle_smul_iff.2 b) (ap h)
    rw [c h, ← mul_sub, abs_mul, abs_of_pos pos, mul_comm η, mul_assoc, mul_le_mul_iff_right₀ pos] at this
    simpa using this.trans (mul_le_mul_of_nonneg_right l (by simpa using add_nonneg zero_le_one (F.var.ht_nonneg b)))
  · obtain ⟨R, f⟩ : (M.word.sys ^ j M).twist ∣ P.twist := map_dvd Word.twist (eP ▸ Finset.dvd_prod_of_mem (fun M : Letter F => M.word.sys ^ j M) m)
    obtain ⟨oz, oA⟩ := apart_prod.1 (ap h)
    obtain ⟨N, L, i, a, b, oN, oL, eq⟩ := Word.exists_factor (P := Q.twist * R) (Q := M.sys.word ^ j M)
      (apart_prod.2 ⟨Letter.sys_apart o, Letter.apart oA.symm one_apart⟩) (by
        rw [← Word.sys_word, eA, ← map_mul, Word.sys_twist, map_mul, f, map_pow, Word.twist_sys, Word.sys_word]; ac_rfl)
    replace eq : N.B ⊔ L.B = A.B := congrArg Letter.B eq
    obtain ⟨oN, _⟩ := apart_prod.1 oN
    obtain ⟨_, _⟩ := apart_prod.1 oL
    obtain ⟨z₃, o₃, l₃⟩ := Apart.exists_frame (x := (T.z, N.B)) (z := (L.B, g • M.B)) (by apart)
    obtain ⟨u, n⟩ := T.near oN q (a ▸ reg R (Dvd.intro_left _ f.symm))
    obtain ⟨x, x₁, x₂, x₃, x₄, x₅, x₆⟩ := div M z₃ (T.fat.shift (Letter.B_apart oN) l₃) _ L.B g u (fun B b h => (n B b (l₃.of_frame h)).trans <| by
      have := F.var.ht_nonneg b; gcongr; exact l' M m) (Word.isJoin (M := M.sys) b) (apart_prod.1 o₃).1.symm (apart_prod.1 o₃).2.symm (by apart)
    obtain ⟨_, _⟩ := apart_prod.1 (l₃.of_frame x₄)
    obtain ⟨π, a, b⟩ := h.exists_copy (g⁻¹ • x)
    obtain ⟨θ, u, u'⟩ := Apart.exists_glue (x := (g • M.B, x)) (y := (T.z, A.B)) (g := g * π * g⁻¹) (h := 1)
      ((ap h).prod (by rw [← eq]; apart)) (by simpa only [mul_smul, Prod.smul_mk, inv_smul_smul, a, one_smul] using (ap h).prod (ap b))
    simp only [mul_smul, Prod.smul_mk, inv_smul_smul, a, one_smul, Prod.mk.injEq] at u u'
    refine ⟨π • g⁻¹ • x, by simpa, by simp only [← smul_mul', x₂], by simpa, b, le_of_mul_le_mul_left ?_ pos⟩
    simp only [FatPoint.shift, ← sup_assoc, eq] at x₆
    rwa [← rksQuot_smul θ, ← T.fat.map_smul u'.1 (by apart), FunField.smul_sup, u.1, u.2, u'.2, e 0 h b, c h, mul_left_comm] at x₆
  obtain ⟨M, rfl, h⟩ := X.exists_apart z
  obtain ⟨_, k⟩ := apart_prod.1 (ap h)
  have i : A.sys ⫫ g • M := Letter.apart k.symm one_apart
  have s : (Q * P).twist * M.word = (A.sys.mul _ i).word := by simp [Word.word_mul, ← Word.sys_word, eA]
  have z : (Framed.mk T (Q * P)).size = w + A.word.deg := by simp [Framed.size, eA]
  rw [Framed.index, z, s, FatPoint.vol_word _ (by apart), FatPoint.vol_word _ h, Letter.mul_B, corank_sup (Letter.B_apart (Letter.B_apart i.symm).symm)]
  simp only [Letter.mul_op, Letter.sys_op, one_mul, ValuedFieldHom.id_apply, Letter.sys_B, Letter.smul_B, Letter.smul_op, 𝒪.coe_smul, rk_smul]
  rw [colen_eq_mul pos.le (c (by apart)) fun s => e s (by apart) (by apart), T.corank_eq o]
  field_simp [T.pos.ne', A.pos.ne']

end Weight

end Grand
