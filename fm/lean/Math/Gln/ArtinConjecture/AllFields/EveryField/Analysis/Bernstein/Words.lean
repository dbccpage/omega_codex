import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Bernstein.IwahoriMatsumoto
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Bernstein.Algebra
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.Bern
open ArtinSoluble ArtinSoluble.L IwahoriModuleEnd Equiv
variable {p N q : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ϖ : Kˣ} {i j : Fin N}

@[elab_as_elim] theorem up {P : Fin N → Prop} (base : ∀ i : Fin N, i.1 = 0 → P i) (step : ∀ i j : Fin N, i.1 + 1 = j → P i → P j) (i) : P i := by
  cases N; exacts [i.elim0, Fin.induction (base _ rfl) (fun i => step _ _ rfl) i]
@[elab_as_elim] theorem down {P : Fin N → Prop} (base : ∀ i : Fin N, i.1 + 1 = N → P i) (step : ∀ i j : Fin N, i.1 + 1 = j → P j → P i) (i) : P i := by
  cases N; exacts [i.elim0, Fin.reverseInduction (base _ rfl) (fun i => step _ _ rfl) i]

def cy (i : Fin N) : Perm (Fin N) where
  toFun a := ⟨if a.1 < i.1 then a.1 else if a.1 = i.1 then N - 1 else a.1 - 1, by split_ifs <;> omega⟩
  invFun a := ⟨if a.1 < i.1 then a.1 else if a.1 = N - 1 then i.1 else a.1 + 1, by split_ifs <;> omega⟩
  left_inv a := Fin.ext (by dsimp only; split_ifs <;> omega)
  right_inv a := Fin.ext (by dsimp only; split_ifs <;> omega)

theorem cy_val (a) : (cy i a).1 = if a.1 < i.1 then a.1 else if a.1 = i.1 then N - 1 else a.1 - 1 := rfl
theorem cy_symm (a) : ((cy i).symm a).1 = if a.1 < i.1 then a.1 else if a.1 = N - 1 then i.1 else a.1 + 1 := rfl

def cc (ϖ : Kˣ) (i : Fin N) : IwahoriModuleEnd K N := T (mo ϖ (cy i) 0)
def yy (ϖ : Kˣ) (i : Fin N) : IwahoriModuleEnd K N := T (mo ϖ (cy i) fun a => if a.1 = i.1 then 1 else 0)

theorem T_in {Δ : Submonoid (GL (Fin N) K)} {x} (m : x ∈ Δ) : T x ∈ ring Δ := Subring.subset_closure ⟨_, m, rfl⟩
theorem in_top {Δ : Submonoid (GL (Fin N) K)} : ring Δ ≤ ring ⊤ := Subring.closure_mono (Set.image_mono fun _ _ => trivial)

local macro "roots" : tactic =>
  `(tactic| (intros; simp only [lo, cy_val, cy_symm, swap_val, Pi.zero_apply, Perm.one_apply]; grind (splits := 40)))

theorem cc_last (e : i.1 + 1 = N) : cc ϖ i = 1 := by
  rw [cc, show cy i = 1 by ext; roots, monomialGL_one, T_unit]

variable (h : IsUnif ϖ q)
include h

theorem reg : IsSMulRegular (IwahoriModuleEnd K N) q := fun a b e => LinearMap.ext fun f => Finsupp.ext fun c => by
  have n : q ≠ 0 := by rintro rfl; simpa using h.card
  exact nsmul_right_injective n (congrArg (fun a : IwahoriModuleEnd K N => a f c) e)

theorem descendingWord_mul_simpleReflection (e : i.1 + 1 = j) : cc ϖ j * ts ϖ i j = cc ϖ i := by apply heckeOperator_monomialGL_mul h <;> roots
theorem yy_mul_ts (e : i.1 + 1 = j) : yy ϖ i * ts ϖ i j = yy ϖ j := by apply heckeOperator_monomialGL_mul h <;> roots

theorem yy_mul_U_succ (i : Fin N) : yy ϖ i * U N ϖ (i + 1) = cc ϖ i * U N ϖ i := by
  simp only [U, stepDiagonal_eq_monomialGL]
  refine (heckeOperator_monomialGL_mul h (ρ := cy i) (d := fun a => if a.1 < i.1 then 0 else 1) ?_ ?_).trans (heckeOperator_monomialGL_mul h ?_ ?_).symm <;> roots

theorem commute_ts_U (e : i.1 + 1 = j) {k} (n : k ≠ j.1) : Commute (ts ϖ i j) (U N ϖ k) := by
  simp only [U, stepDiagonal_eq_monomialGL]
  refine (heckeOperator_monomialGL_mul h (ρ := swap i j) (d := fun a => if a.1 < k then 0 else 1) ?_ ?_).trans (heckeOperator_monomialGL_mul h ?_ ?_).symm <;> roots

theorem ts_quadratic_relation (e : i.1 + 1 = j) : (ts ϖ i j - (q - 1 : ℤ) • 1) * ts ϖ i j = q • 1 ∧ ts ϖ i j * (ts ϖ i j - (q - 1 : ℤ) • 1) = q • 1 := by
  have {R : Type} [Ring R] {t : R} (e : (t + 1) * t = q • (t + 1)) : (t - (q - 1 : ℤ) • 1) * t = q • 1 ∧ t * (t - (q - 1 : ℤ) • 1) = q • 1 := by
    rw [add_one_mul] at e
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_one, and_self, eq_sub_of_add_eq e]; module
  exact this (quad h e)

theorem isUnitAfterInverting_simpleReflection (e : i.1 + 1 = j) : IsUnitAfterInverting (ring ⊤) q (ts ϖ i j) :=
  ⟨ts ϖ i j - (q - 1 : ℤ) • 1, sub_mem (T_in trivial) (zsmul_mem (one_mem _) _), 1, by rw [pow_one]; exact ts_quadratic_relation h e⟩

theorem inv_cc (i : Fin N) : IsUnitAfterInverting (ring ⊤) q (cc ϖ i) := by
  induction i using down with
  | base i e => rw [cc_last e]; exact .one
  | step i j e ih => rw [← descendingWord_mul_simpleReflection h e]; exact ih.mul (isUnitAfterInverting_simpleReflection h e)

theorem isUnitAfterInverting_ascendingWord (i : Fin N) : IsUnitAfterInverting (ring ⊤) q (yy ϖ i) := by
  induction i using up with
  | base i e =>
    refine ⟨T (mo ϖ (cy i).symm fun a => if a.1 = N - 1 then -1 else 0), T_in trivial, 0, ?_⟩
    rw [pow_zero, one_smul, ← T_unit, ← monomialGL_one ϖ]
    constructor <;> apply heckeOperator_monomialGL_mul h <;> roots
  | step i j e ih => rw [← yy_mul_ts h e]; exact ih.mul (isUnitAfterInverting_simpleReflection h e)

theorem inv_U (k : ℕ) : IsUnitAfterInverting (ring ⊤) q (U N ϖ k) := by
  by_cases l : k < N
  · have := (isUnitAfterInverting_ascendingWord h ⟨k, l⟩).mul (inv_U (k + 1))
    rw [yy_mul_U_succ h ⟨k, l⟩] at this
    exact (inv_cc h _).of_mul (reg h) (T_in trivial) this
  · rw [U_top (not_lt.1 l)]; exact .one
termination_by N - k

theorem X_spec (Δ : Submonoid (GL (Fin N) K)) (ht : ∀ a b : Fin N, a.1 + 1 = b → i ≤ a → ts ϖ a b ∈ ring Δ) (hy : yy ϖ i ∈ ring Δ) :
    X ϖ q i ∈ ring Δ ∧ X ϖ q i * U N ϖ (i + 1) = q ^ i.rev.1 • U N ϖ i ∧ cc ϖ i * X ϖ q i = q ^ i.rev.1 • yy ϖ i := by
  obtain ⟨V, m, a, b⟩ : ∃ V ∈ ring Δ, V * cc ϖ i = q ^ i.rev.1 • 1 ∧ cc ϖ i * V = q ^ i.rev.1 • 1 := by
    clear hy
    induction i using down with
    | base i e => exact ⟨1, one_mem _, by simp [cc_last e, e]⟩
    | step i j e ih =>
      obtain ⟨V, m, a, b⟩ := ih fun a b x y => ht a b x (by omega)
      rw [← descendingWord_mul_simpleReflection h e, show i.rev.1 = j.rev.1 + 1 by simp only [Fin.val_rev]; omega]
      refine ⟨(ts ϖ i j - (q - 1 : ℤ) • 1) * V, mul_mem (sub_mem (ht _ _ e le_rfl) (zsmul_mem (one_mem _) _)) m, ?_, ?_⟩
      · rw [mul_assoc, ← mul_assoc V, a, smul_one_mul, mul_smul_comm, (ts_quadratic_relation h e).1, pow_succ, mul_smul]
      · rw [mul_assoc, ← mul_assoc _ _ V, (ts_quadratic_relation h e).2, smul_one_mul, mul_smul_comm, b, pow_succ', mul_smul]
  have c : V * yy ϖ i * U N ϖ (i + 1) = q ^ i.rev.1 • U N ϖ i := by rw [mul_assoc, yy_mul_U_succ h, ← mul_assoc, a, smul_one_mul]
  have ex : ∃ x : IwahoriModuleEnd K N, x ∈ ring ⊤ ∧ x * U N ϖ (i + 1) = q ^ i.rev.1 • U N ϖ i := ⟨_, in_top (mul_mem m hy), c⟩
  rw [show X ϖ q i = V * yy ϖ i from (inv_U h _).right (reg h) ((Classical.epsilon_spec ex).2.trans c.symm)]
  exact ⟨mul_mem m hy, c, by rw [← mul_assoc, b, smul_one_mul]⟩

theorem X_eq (i : Fin N) : X ϖ q i * U N ϖ (i + 1) = q ^ i.rev.1 • U N ϖ i ∧ cc ϖ i * X ϖ q i = q ^ i.rev.1 • yy ϖ i :=
  (X_spec h ⊤ (fun _ _ _ _ => T_in trivial) (T_in trivial)).2

theorem ts_mul_X_mul_ts (e : i.1 + 1 = j) : ts ϖ i j * X ϖ q i * ts ϖ i j = q • X ϖ q j := (inv_cc h j).left (reg h) <| by
  rw [← mul_assoc, ← mul_assoc, descendingWord_mul_simpleReflection h e, (X_eq h i).2, smul_mul_assoc, yy_mul_ts h e, mul_smul_comm, (X_eq h j).2,
    show i.rev.1 = j.rev.1 + 1 by simp only [Fin.val_rev]; omega, pow_succ', mul_smul]

theorem comm_X {t : IwahoriModuleEnd K N} (a : Commute t (U N ϖ i)) (b : Commute t (U N ϖ (i + 1))) : Commute t (X ϖ q i) :=
  (inv_U h _).comm (reg h) b (by rw [(X_eq h i).1]; exact a.smul_right _)

theorem ts_mem_ring_mon [NeZero N] (e : i.1 + 1 = j) (n : i ≠ 0) : ts ϖ i j ∈ ring (mon K N) :=
  T_in (mo_mem_mon h (fun _ => le_rfl) (swap_apply_of_ne_of_ne n.symm (by rintro rfl; simp at e)) rfl)

omit h in
theorem exists_tau {R : Type} [Ring R] {a b t : R} (hq : IsSMulRegular R q) (ab : Commute a b) (e : t * a * t = q • b)
    (H : (t - (q - 1 : ℤ) • 1) * t = q • 1 ∧ t * (t - (q - 1 : ℤ) • 1) = q • 1) :
    ∃ τ, (∀ S : Subring R, a ∈ S → b ∈ S → t ∈ S → τ ∈ S) ∧ (∀ x, Commute a x → Commute b x → Commute t x → Commute τ x) ∧
    τ * a = b * τ ∧ τ * b = a * τ ∧ τ * τ = (q • a - b) * (q • b - a) := by
  refine ⟨(a - b) * t + (q - 1 : ℤ) • b, fun S x y z => add_mem (mul_mem (sub_mem x y) z) (zsmul_mem y _),
    fun _ x y z => ((x.sub_left y).mul_left z).add_left (y.smul_left _), ?_⟩
  have ta : t * a = b * (t - (q - 1 : ℤ) • 1) := hq (by dsimp only; rw [← smul_mul_assoc q b, ← e, mul_assoc _ t, H.2, mul_smul_one])
  have tb : (t - (q - 1 : ℤ) • 1) * b = a * t := hq (by dsimp only; rw [← mul_smul_comm, ← e, mul_assoc t, ← mul_assoc, H.1, smul_one_mul])
  have tt := H.1
  rw [mul_sub, mul_smul_one] at ta
  rw [sub_mul, smul_one_mul, sub_eq_iff_eq_add] at tb tt
  simpa only [sub_add_cancel, natCast_zsmul] using tau ab (by rw [tt]; module) ta tb rfl

end ArtinAllFields.EF.An.Bern
