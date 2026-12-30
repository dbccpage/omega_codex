import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Iw
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def IsIwahoriElement₂ (g : GLv (Fin n) v) : Prop := g ∈ IntegralGLSubgroup v (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1
def mu (n : ℕ) : Fin n → ℤ := fun a => -(a : ℤ)
theorem ut {b : GLv (Fin n) v} : b ∈ weightParabolicGL v (mu n) ↔ Lc.IsUpperTriangular₂ b :=
  forall₂_congr fun a c => imp_congr_left (by simp [mu])
theorem IsIwahoriElement₂.mul {g h : GLv (Fin n) v} (a : IsIwahoriElement₂ g) (b : IsIwahoriElement₂ h) : IsIwahoriElement₂ (g * h) := ⟨mul_mem a.1 b.1, fun i j e => by
  rw [norm_lt_one_iff, Units.val_mul, mul_apply]
  refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun k _ => ?_
  rw [norm_mul]
  rcases lt_or_ge k i with l | l
  · exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 b.1).1 _ _)).trans ((norm_lt_one_iff _).1 (a.2 _ _ l))
  · exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_integralGLSubgroup.1 a.1).1 _ _)).trans
      ((norm_lt_one_iff _).1 (b.2 _ _ (e.trans_le l)))⟩
theorem IsIwahoriElement₂.c {g : GLv (Fin n) v} (h : g ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1) : IsIwahoriElement₂ g := ⟨principalCongruenceSubgroupGL_le₄ 1 h, fun a b e => by
  have := h.1 a b
  rw [Matrix.sub_apply, one_apply_ne e.ne', sub_zero, pow_one] at this
  exact (norm_lt_one_iff _).2 this⟩
theorem IsIwahoriElement₂.p {g : GLv (Fin n) v} (h : g ∈ weightParabolicGL v (mu n)) (k : g ∈ IntegralGLSubgroup v (Fin n)) : IsIwahoriElement₂ g :=
  ⟨k, fun a b e => by simp [ut.1 h a b e]⟩
theorem IsIwahoriElement₂.fac {g : GLv (Fin n) v} (h : IsIwahoriElement₂ g) : ∃ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1, j * g ∈ weightParabolicGL v (mu n) := by
  obtain ⟨h1, h2⟩ := h
  let X : Matrix (Fin n) (Fin n) (Fv F v) := of fun a b => if b < a then g.val a b else 0
  obtain ⟨j, hj, e⟩ := Cong.exists_gl one_pos (g := 1 - X * (g⁻¹).val) fun a b => by
    rw [sub_sub_cancel_left, Matrix.neg_apply, norm_neg, pow_one, ← mul_one (qv v)⁻¹]
    refine norm_mul_entry_le_nonarchimedean (inv_residueCard_pos₂ v).le zero_le_one (fun a b => ?_) (mem_integralGLSubgroup.1 h1).2 a b
    simp only [X, of_apply]; split_ifs with e
    exacts [(norm_lt_one_iff _).1 (h2 a b e), by simpa using (residueCard_pos₃ v).le]
  exact ⟨j, hj, ut.2 fun a b h => by
    rw [Units.val_mul, e, sub_mul, Matrix.mul_assoc, Units.inv_mul]; simp [X, h]⟩
theorem mem_I {g : GLv (Fin n) v} : g ∈ AutomorphicRepresentationsGL.Iw v n ↔ IsIwahoriElement₂ g := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact IsIwahoriElement₂.c (one_mem _)
  | mul _ _ _ _ a b => exact a.mul b
  | inv g _ a =>
    obtain ⟨j, hj, e⟩ := a.fac
    have := (IsIwahoriElement₂.p (inv_mem e) (inv_mem (mul_mem (principalCongruenceSubgroupGL_le₄ 1 hj) a.1))).mul (IsIwahoriElement₂.c hj)
    simpa using this
theorem I_le : AutomorphicRepresentationsGL.Iw v n ≤ IntegralGLSubgroup v (Fin n) := fun _ h => (mem_I.1 h).1
theorem c_le : PrincipalCongruenceSubgroupGL v (Fin n) 1 ≤ AutomorphicRepresentationsGL.Iw v n := fun _ h => mem_I.2 (IsIwahoriElement₂.c h)
theorem I_open : IsOpen (AutomorphicRepresentationsGL.Iw v n : Set (GLv (Fin n) v)) := Subgroup.isOpen_mono c_le (principalCongruenceSubgroupGL_open 1)
theorem I_cpt : IsCompact (AutomorphicRepresentationsGL.Iw v n : Set (GLv (Fin n) v)) :=
  integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ I_open) I_le
theorem uni (N : Matrix (Fin n) (Fin n) (Fv F v)) (h : N * N = 0) (h1 : IsIntegralMatrix₃ v N) (h2 : ∀ a b, b < a → ‖N a b‖ < 1) :
    ∃ a ∈ AutomorphicRepresentationsGL.Iw v n, a.val = 1 - N := by
  refine ⟨⟨1 - N, 1 + N, by simp [mul_add, sub_mul, h], by simp [add_mul, mul_sub, h]⟩,
    mem_I.2 ⟨mem_integralGLSubgroup.2 ⟨?_, IsIntegralMatrix₃.one.add h1⟩, fun a b e => ?_⟩, rfl⟩
  · show IsIntegralMatrix₃ v (1 - N)
    rw [sub_eq_add_neg]; exact IsIntegralMatrix₃.one.add h1.neg
  · simpa [one_apply_ne e.ne'] using h2 a b e
def Fin' (S : Finset (Fin n)) (y : GLv (Fin n) v) : Prop :=
  ∀ j ∈ S, ∃ i, (∀ k ≠ i, y.val k j = 0) ∧ ∀ l ≠ j, y.val i l = 0
theorem col_ne (y : GLv (Fin n) v) (j) : ∃ i, y.val i j ≠ 0 := by
  by_contra h; push Not at h
  exact y.det_ne_zero (det_eq_zero_of_column_eq_zero j h)
theorem step {S : Finset (Fin n)} {y : GLv (Fin n) v} (h : Fin' S y) {j0} (h0 : j0 ∉ S) :
    ∃ a ∈ AutomorphicRepresentationsGL.Iw v n, ∃ b ∈ AutomorphicRepresentationsGL.Iw v n, ∃ j ∉ S, Fin' (insert j S) (a * y * b) := by
  obtain ⟨⟨i, j⟩, hj, m⟩ := Finset.exists_max_image (Finset.univ.filter fun p : Fin n × Fin n => p.2 ∉ S)
    (fun p => toLex (‖y.val p.1 p.2‖, (p.1 : ℤ) - p.2)) ⟨(j0, j0), by simpa using h0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Prod.Lex.toLex_le_toLex] at hj m
  have m1 : ∀ k l, l ∉ S → ‖y.val k l‖ ≤ ‖y.val i j‖ := fun k l e => (m k l e).elim le_of_lt fun e => e.1.le
  have p : y.val i j ≠ 0 := fun e => by
    obtain ⟨k, hk⟩ := col_ne y j
    exact hk (by simpa [e] using m1 k j hj)
  have p' := norm_pos_iff.2 p
  have z : ∀ l ∈ S, y.val i l = 0 := fun l hl => by
    obtain ⟨k, a, b⟩ := h l hl
    refine a i fun e => p (e ▸ b j fun e => hj (e ▸ hl))
  let c : Fin n → Fv F v := fun k => if k = i then 0 else y.val k j / y.val i j
  let d : Fin n → Fv F v := fun l => if l = j then 0 else y.val i l / y.val i j
  obtain ⟨a, ha, ea⟩ := uni (v := v) (of fun k l => if l = i then c k else 0)
    (Matrix.ext fun k l => by simp [mul_apply, show c i = 0 from if_pos rfl]) (fun k l => by
      simp only [of_apply, c]; split_ifs <;> simp only [norm_zero, zero_le_one, norm_div, div_le_one p', m1 _ _ hj]) (fun k l e => by
      simp only [of_apply, c]; split_ifs with e1 e2 <;> simp only [norm_zero, one_pos, norm_div, div_lt_one p']
      subst e1; exact (m k j hj).resolve_right fun e' => by have := e'.2; omega)
  obtain ⟨b, hb, eb⟩ := uni (v := v) (of fun k l => if k = j then d l else 0)
    (Matrix.ext fun k l => by simp [mul_apply, show d j = 0 from if_pos rfl]) (fun k l => by
      simp only [of_apply, d]; split_ifs <;> simp only [norm_zero, zero_le_one, norm_div, div_le_one p']
      by_cases e : l ∈ S
      exacts [by simp [z l e], m1 _ _ e]) (fun k l e => by
      simp only [of_apply, d]; split_ifs with e1 e2 <;> simp only [norm_zero, one_pos, norm_div, div_lt_one p']
      subst e1
      by_cases e : l ∈ S
      · simpa [z l e] using p
      · exact (m i l e).resolve_right fun e' => by have := e'.2; omega)
  have e1 : ∀ k l, (a * y).val k l = y.val k l - c k * y.val i l := fun k l => by
    rw [Units.val_mul, ea, sub_mul, one_mul]; simp [mul_apply]
  have e2 : ∀ k l, (a * y * b).val k l = (y.val k l - c k * y.val i l) - (y.val k j - c k * y.val i j) * d l :=
    fun k l => by rw [Units.val_mul, eb, mul_sub, mul_one, ← e1, ← e1]; simp [mul_apply, -Units.val_mul]
  refine ⟨a, ha, b, hb, j, hj, fun l hl => ?_⟩
  rcases Finset.mem_insert.1 hl with rfl | hl
  · exact ⟨i, fun k e => by simp [e2, c, d, e, p], fun k e => by simp [e2, c, d, e]; field_simp; simp⟩
  · obtain ⟨k, u, w⟩ := h l hl
    have jl : j ≠ l := fun e => hj (e ▸ hl)
    exact ⟨k, fun k' e => by simp [e2, u k' e, z l hl, d], fun l' e => by simp [e2, c, w l' e, w j jl]⟩
theorem mono (x : GLv (Fin n) v) : ∃ a ∈ AutomorphicRepresentationsGL.Iw v n, ∃ b ∈ AutomorphicRepresentationsGL.Iw v n, Fin' Finset.univ (a * x * b) := by
  have : ∀ m ≤ n, ∃ S : Finset (Fin n), S.card = m ∧ ∃ a ∈ AutomorphicRepresentationsGL.Iw v n, ∃ b ∈ AutomorphicRepresentationsGL.Iw v n, Fin' S (a * x * b) := fun m => by
    induction m with
    | zero => exact fun _ => ⟨∅, rfl, 1, one_mem _, 1, one_mem _, by simp [Fin']⟩
    | succ m ih =>
      intro l
      obtain ⟨S, c, a, ha, b, hb, h⟩ := ih (by omega)
      obtain ⟨j0, h0⟩ : ∃ j, j ∉ S := by
        by_contra e; push Not at e
        rw [Finset.eq_univ_iff_forall.2 e] at c; simp at c; omega
      obtain ⟨a', ha', b', hb', j, hj, h'⟩ := step h h0
      exact ⟨_, by rw [Finset.card_insert_of_notMem hj, c], a' * a, mul_mem ha' ha, b * b', mul_mem hb hb',
        by simpa [mul_assoc] using h'⟩
  obtain ⟨S, c, h⟩ := this n le_rfl
  rwa [Finset.eq_univ_of_card S (by simpa using c)] at h
end SimpleTraceFormula.Iw
namespace SimpleTraceFormula
open Iw
theorem iwahoriBruhat : IwahoriBruhatDecomposition := fun F _ _ v n ϖ hϖ => ⟨I_open, I_cpt, fun _ => mem_I, fun x => by
  obtain ⟨a, ha, b, hb, h⟩ := mono x
  set y := a * x * b
  choose w h1 h2 using fun j => h j (Finset.mem_univ j)
  have nz : ∀ j, y.val (w j) j ≠ 0 := fun j e => by
    obtain ⟨i, hi⟩ := col_ne y j
    exact hi (if e' : i = w j then e' ▸ e else h1 j i e')
  have inj : Function.Injective w := fun j j' e => by_contra fun e' => nz j (e ▸ h2 j' j e')
  choose k hk using fun j => exists_norm_zpow (nz j)
  let u : Fin n → (Fv F v)ˣ := fun j => (Units.mk0 _ (nz j))⁻¹ * ϖ ^ (-k j)
  have hu : ∀ j, ‖(u j).val‖ = 1 := fun j => by
    simp [u, hk, hϖ, zpow_ne_zero _ (residueCard_ne_zero₄ v)]
  let d : GLv (Fin n) v := ⟨diagonal fun j => (u j).val, diagonal fun j => ((u j)⁻¹).val, by simp, by simp⟩
  have hd : d ∈ AutomorphicRepresentationsGL.Iw v n := mem_I.2 ⟨mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩, fun i j e => ?_⟩
  · refine ⟨a, ha, b * d, mul_mem hb hd, Equiv.ofBijective w inj.bijective_of_finite, fun j => -k j, ?_⟩
    rw [← mul_assoc]; refine Matrix.ext fun i j => ?_
    show (y.val * d.val) i j = _
    simp only [d, mul_diagonal, of_apply, Equiv.ofBijective_apply]
    split_ifs with e
    · subst e; simp [u, nz]
    · simp [h1 j i e]
  · by_cases e : i = j <;> simp [d, diagonal, e, hu]
  · by_cases e : i = j <;> simp [d, diagonal, e, hu]
  · simp [d, diagonal, e.ne']⟩
end SimpleTraceFormula
