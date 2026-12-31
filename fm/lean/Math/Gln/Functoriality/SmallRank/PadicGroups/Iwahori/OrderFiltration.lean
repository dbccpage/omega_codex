import Mathlib
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SimpleSupercuspidal
variable {k : Type} [NormedField k] [IsUltrametricDist k] {n : ℕ}
class Val (k : Type) [NormedField k] (n : ℕ) (r : ℝ) : Prop where
  hr : 1 < r
  hn : 0 < n
  hv : ∀ x : k, x ≠ 0 → ∃ e : ℤ, ‖x‖ = r ^ ((n : ℤ) * e)
abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
def B (r : ℝ) (m : ℤ) (a : M k n) : Prop := ∀ i j, ‖a i j‖ ≤ r ^ ((j : ℤ) - i - m)
variable {r : ℝ} [V : Val k n r] {m m' : ℤ} {a b : M k n}
include V
theorem r0 : 0 < r := one_pos.trans V.hr
theorem rle {x y : ℤ} : r ^ x ≤ r ^ y ↔ x ≤ y := zpow_le_zpow_iff_right₀ V.hr
theorem rlt {x y : ℤ} : r ^ x < r ^ y ↔ x < y := zpow_lt_zpow_iff_right₀ V.hr
theorem B.zero : B r m (0 : M k n) := fun i j => by
  simpa using (zpow_pos (r0 (V := V)) _).le
theorem B.add (ha : B r m a) (hb : B r m b) : B r m (a + b) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i j) (hb i j))
theorem B.neg (ha : B r m a) : B r m (-a) := fun i j => by simpa using ha i j
theorem B.sub (ha : B r m a) (hb : B r m b) : B r m (a - b) := by rw [sub_eq_add_neg]; exact ha.add hb.neg
theorem B.mono (ha : B r m a) (h : m' ≤ m) : B r m' a := fun i j => (ha i j).trans ((rle (V := V)).2 (by omega))
theorem B.sum {ι : Type} {s : Finset ι} {f : ι → M k n} (h : ∀ i ∈ s, B r m (f i)) : B r m (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => B.add) B.zero h
theorem B.mul (ha : B r m a) (hb : B r m' b) : B r (m + m') (a * b) := fun i j => by
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_pos (r0 (V := V)) _).le fun l _ => ?_
  rw [norm_mul]
  refine (mul_le_mul (ha i l) (hb l j) (norm_nonneg _) (zpow_pos (r0 (V := V)) _).le).trans (le_of_eq ?_)
  rw [← zpow_add₀ (r0 (V := V)).ne']; congr 1; ring
theorem B.mul' (ha : B r m a) (hb : B r m' b) {e : ℤ} (h : e ≤ m + m') : B r e (a * b) := (ha.mul hb).mono h
theorem B.diag {d : Fin n → k} (h : ∀ i, ‖d i‖ ≤ r ^ (-m)) : B r m (diagonal d) := fun i j => by
  by_cases e : i = j
  · subst e; simpa using h i
  · rw [diagonal_apply_ne _ e]; exact B.zero (V := V) i j
theorem B.one : B r 0 (1 : M k n) := B.diag fun i => by simp
theorem B.smul {c : k} (hc : ‖c‖ ≤ r ^ (-m)) (hb : B r m' b) {e : ℤ} (h : e ≤ m + m') : B r e (c • b) := by
  rw [smul_eq_diagonal_mul]; exact (B.diag fun _ => hc).mul' hb h
theorem B.iwahoriFiltration_smul_of_norm_le_one {c : k} (hc : ‖c‖ ≤ 1) (hb : B r m b) : B r m (c • b) := B.smul (m := 0) (by simpa) hb (by simp)
theorem B.dle (ha : B r m a) (i) : ‖a i i‖ ≤ r ^ (-m) := by simpa using ha i i
theorem B.norm_diag_le_one (ha : B r 0 a) (i) : ‖a i i‖ ≤ 1 := by simpa using ha i i
theorem B.dlt (ha : B r 1 a) (i) : ‖a i i‖ < 1 := (ha.dle i).trans_lt (by simpa using (rlt (V := V) (x := -1) (y := 0)).2 (by simp))
theorem not_one : ¬ B r 1 (1 : M k n) := fun h => by simpa using h.dlt ⟨0, V.hn⟩
theorem B.single {i j : Fin n} {c : k} (h : ‖c‖ ≤ r ^ ((j : ℤ) - i - m)) : B r m (single i j c) := fun p q => by
  by_cases e : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := e; simpa
  · rw [single_apply_of_ne _ _ _ _ _ e]; exact B.zero (V := V) p q
theorem disc {x : k} {s t : ℤ} (h : ‖x‖ ≤ r ^ s) (H : ∀ e : ℤ, n * e ≤ s → n * e ≤ t) : ‖x‖ ≤ r ^ t := by
  by_cases e : x = 0
  · simpa [e] using (zpow_pos (r0 (V := V)) _).le
  obtain ⟨e, he⟩ := V.hv x e
  rw [he, rle (V := V)] at h ⊢; exact H e h
theorem small {x : k} (h : ‖x‖ < 1) : ‖x‖ ≤ r ^ (-(n : ℤ)) := by
  by_cases e : x = 0
  · rw [e, norm_zero]; exact (zpow_pos (r0 (V := V)) _).le
  obtain ⟨e, he⟩ := V.hv x e
  have hn := V.hn
  rw [he, ← zpow_zero r, rlt (V := V)] at h
  rw [he, rle (V := V)]
  have : e ≤ -1 := by by_contra c; have : 0 ≤ (n : ℤ) * e := mul_nonneg (by omega) (by omega); omega
  nlinarith
theorem small1 {x : k} (h : ‖x‖ < 1) : ‖x‖ ≤ r ^ (-(1 : ℤ)) :=
  (small (V := V) h).trans ((rle (V := V)).2 (by have := V.hn; omega))
theorem B.mem_radical_of_norm_lt_one (h : ∀ i j, ‖a i j‖ < 1) : B r 1 a := fun i j =>
  (small (V := V) (h i j)).trans ((rle (V := V)).2 (by omega))
theorem B.int (ha : B r 0 a) (i j) : ‖a i j‖ ≤ 1 := by
  rw [← zpow_zero r]
  refine disc (V := V) (ha i j) fun e h => ?_
  by_contra c
  have : 1 ≤ e := by by_contra c'; have : (n : ℤ) * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega); omega
  have : (n : ℤ) * 1 ≤ n * e := mul_le_mul_of_nonneg_left this (by omega)
  omega
theorem B.mem_iwahoriOrder_of_norm (h : ∀ i j, ‖a i j‖ ≤ 1) (h' : ∀ i j, j < i → ‖a i j‖ < 1) : B r 0 a := fun i j => by
  by_cases e : j < i
  · exact (small (V := V) (h' i j e)).trans ((rle (V := V)).2 (by omega))
  · exact (h i j).trans (by rw [← zpow_zero r, rle (V := V)]; omega)
theorem B.low (ha : B r 0 a) {i j} (h : j < i) : ‖a i j‖ < 1 :=
  (ha i j).trans_lt (by rw [← zpow_zero r, rlt (V := V)]; omega)
theorem B.sub_diagonal_mem_radical (ha : B r 0 a) {d : Fin n → k} (h : ∀ i, ‖a i i - d i‖ < 1) : B r 1 (a - diagonal d) := fun i j => by
  by_cases e : i = j
  · subst e; simpa using small1 (V := V) (h i)
  rw [Matrix.sub_apply, diagonal_apply_ne _ e, sub_zero]
  refine disc (V := V) (ha i j) fun e' h => ?_
  have : (n : ℤ) * e' ≠ j - i := fun c => by
    have h1 : (i : ℕ) ≠ j := fun c => e (Fin.ext c)
    rcases lt_trichotomy e' 0 with l | l | l
    · have : (n : ℤ) * e' ≤ n * -1 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · subst l; omega
    · have : (n : ℤ) * 1 ≤ n * e' := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  omega
theorem B.sub_own_diagonal_mem_radical (ha : B r 0 a) : B r 1 (a - diagonal fun i => a i i) := ha.sub_diagonal_mem_radical fun i => by simp
theorem B.diagonal_mem_iwahoriOrder (ha : B r 0 a) : B r 0 (diagonal fun i => a i i) := B.diag fun i => by simpa using ha.norm_diag_le_one i
theorem dinv (ha : B r 0 a) (hb : B r 0 b) (h : a * b = 1) (i) : ‖a i i * b i i - 1‖ < 1 := by
  have : B r 1 ((diagonal fun i => a i i) * (diagonal fun i => b i i) - 1) := by
    have := ((ha.sub_own_diagonal_mem_radical.mul' hb (e := 1) (by simp)).add (ha.diagonal_mem_iwahoriOrder.mul' hb.sub_own_diagonal_mem_radical (e := 1) (by simp))).neg
    convert this using 1
    rw [← h]; noncomm_ring
  simpa [diagonal_mul_diagonal] using this.dlt i
omit V in
theorem norm_eq_one_of_norm_sub_one_lt_one₁₀ {x : k} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)
  simpa [max_eq_right h.le] using this
theorem dunit (ha : B r 0 a) (hb : B r 0 b) (h : a * b = 1) (i) : ‖a i i‖ = 1 ∧ ‖b i i‖ = 1 := by
  have := norm_eq_one_of_norm_sub_one_lt_one₁₀ (dinv ha hb h i)
  rw [norm_mul] at this
  have h1 := ha.norm_diag_le_one i; have h2 := hb.norm_diag_le_one i
  have h3 := norm_nonneg (a i i); have h4 := norm_nonneg (b i i)
  constructor <;> nlinarith
def E (r : ℝ) (d : ℤ) (u : M k n) : Prop := B r d u ∧ ∃ u', B r (-d) u' ∧ u' * u = 1
theorem E.mul {d d'} (h : E r d a) (h' : E r d' b) : E r (d + d') (a * b) := by
  obtain ⟨h1, u, h2, h3⟩ := h
  obtain ⟨h4, u', h5, h6⟩ := h'
  exact ⟨h1.mul h4, u' * u, h5.mul' h2 (by omega), by rw [mul_assoc, ← mul_assoc u, h3, one_mul, h6]⟩
theorem E.pow {d} (h : E r d a) (j : ℕ) : E r (d * j) (a ^ j) := by
  induction j with
  | zero => exact ⟨by simpa using B.one, 1, by simpa using B.one, by simp⟩
  | succ j ih => rw [pow_succ]; convert ih.mul h using 1; push_cast; ring
theorem E.smul {c : k} {e : ℤ} (hc : ‖c‖ = r ^ (-e)) {d} (h : E r d a) : E r (e + d) (c • a) := by
  obtain ⟨h1, u, h2, h3⟩ := h
  have c0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ zpow_pos (r0 (V := V)) _)
  exact ⟨B.smul hc.le h1 le_rfl, c⁻¹ • u, B.smul (m := -e) (by simp [hc]) h2 (by omega), by
    simp [smul_smul, h3, c0]⟩
theorem E.not {d} (h : E r d a) : ¬ B r (d + 1) a := fun c => by
  obtain ⟨h1, u, h2, h3⟩ := h
  exact not_one (V := V) (h3 ▸ h2.mul' c (by omega))
theorem lead {d : ℤ} (hd : IsCoprime d n) (h : E r d a) {p : k[X]} (p0 : p ≠ 0) (hp : p.natDegree < n) :
    ∃ e u, E r e u ∧ B r (e + 1) (aeval a p - u) := by
  have : ∀ j, ∃ e : ℤ, p.coeff j ≠ 0 → ‖p.coeff j‖ = r ^ (-((n : ℤ) * e)) := fun j => by
    by_cases c : p.coeff j = 0
    · simp [c]
    obtain ⟨e, he⟩ := V.hv _ c
    exact ⟨-e, fun _ => by simpa using he⟩
  choose e he using this
  obtain ⟨j0, h0, hm⟩ := p.support.exists_min_image (fun j => n * e j + d * j) (support_nonempty.2 p0)
  have hE : ∀ j ∈ p.support, E r (n * e j + d * j) (p.coeff j • a ^ j) := fun j hj =>
    (h.pow j).smul (he j (mem_support_iff.1 hj))
  refine ⟨_, _, hE j0 h0, ?_⟩
  rw [aeval_def, eval₂_eq_sum, sum_def, ← Finset.add_sum_erase _ _ h0]
  simp only [← Algebra.smul_def, add_sub_cancel_left]
  refine B.sum fun j hj => ?_
  obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
  refine (hE j hj).1.mono (lt_of_le_of_ne (hm j hj) fun c => hne ?_)
  have l1 := le_natDegree_of_mem_supp _ hj
  have l2 := le_natDegree_of_mem_supp _ h0
  have : (n : ℤ) ∣ (j - j0 : ℤ) := hd.symm.dvd_of_dvd_mul_left ⟨e j0 - e j, by linarith⟩
  have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
  omega
theorem ell {d : ℤ} (hd : IsCoprime d n) (h : E r d a) : Irreducible a.charpoly := by
  have dg : a.charpoly.natDegree = n := by simp
  have hn := V.hn
  refine ⟨fun u => by have := natDegree_eq_zero_of_isUnit u; omega, fun p q e => ?_⟩
  by_contra c
  push Not at c
  have n0 : p * q ≠ 0 := e ▸ a.charpoly_monic.ne_zero
  have p0 := left_ne_zero_of_mul n0
  have q0 := right_ne_zero_of_mul n0
  have d1 := natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit p0 c.1)
  have d2 := natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit q0 c.2)
  rw [e, natDegree_mul p0 q0] at dg
  obtain ⟨e1, u1, h1, h2⟩ := lead hd h p0 (by omega)
  obtain ⟨e2, u2, h3, h4⟩ := lead hd h q0 (by omega)
  have z : aeval a p * aeval a q = 0 := by rw [← map_mul, ← e, aeval_self_charpoly]
  refine (h1.mul h3).not ?_
  have := (((h2.mul' h4 (e := e1 + e2 + 1) (by omega)).add (h2.mul' h3.1 (by omega))).add (h1.1.mul' h4 (by omega))).neg
  convert this using 1
  simp only [sub_mul, mul_sub, z]; abel
omit V in
theorem cyc (σ : Fin n → Fin n) (hσ : ∀ i, (σ i : ℕ) = (i + 1) % n) (P : Fin n → Prop) (h : ∀ i, P i → P (σ i))
    {a : Fin n} (ha : P a) (b) : P b := by
  have : ∀ t : ℕ, P ⟨(a + t) % n, Nat.mod_lt _ a.pos⟩ := fun t => by
    induction t with
    | zero => convert ha; simp [Nat.mod_eq_of_lt a.2]
    | succ t ih => convert h _ ih using 1; ext; simp [hσ, add_assoc]
  convert this (b + n - a) using 1
  ext
  have := a.2
  simp only
  rw [show (a : ℕ) + (b + n - a) = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
end SimpleTraceFormula.SimpleSupercuspidal
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SimpleSupercuspidal
variable {k : Type} [NormedField k] [IsUltrametricDist k] {n : ℕ}
structure Dat (k : Type) [NormedField k] (n : ℕ) (r : ℝ) where
  g : GL (Fin n) k
  σ : Fin n → Fin n
  γ : Fin n → k
  ψ : k → ℂ
  hg : B r 1 g.val
  hg' : B r (-1) (g⁻¹).val
  hσ : ∀ i, (σ i : ℕ) = (i + 1) % n
  hγ : ∀ i, ‖γ i‖ = r ^ ((σ i : ℤ) - i - 1)
  hX : ∀ i c, single i i c * g.val = single i (σ i) (c * γ i)
  pow : ∃ z : kˣ, ‖z.val‖ = r ^ (-(n : ℤ)) ∧ g ^ n = GeneralLinearGroup.scalar _ z
  add : ∀ x y, ψ (x + y) = ψ x * ψ y
  triv : ∀ x, ‖x‖ < 1 → ψ x = 1
  tr : ∀ x, ‖x‖ < 1 → ψ (x * trace (g⁻¹).val) = 1
  nt : ∀ i, σ i ≠ i → ∃ x, ‖x‖ ≤ 1 ∧ ψ x ≠ 1
theorem ex_psi : ∃ ψ : k → ℂ, (∀ x y, ψ (x + y) = ψ x * ψ y) ∧ (∀ x, ‖x‖ < 1 → ψ x = 1) ∧ ψ 1 ≠ 1 := by
  let P : AddSubgroup k :=
    { carrier := {x | ‖x‖ < 1}
      add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      neg_mem' := fun h => by simpa using h }
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (A := k ⧸ P) (a := ((1 : k) : k ⧸ P))
    (fun h => by have : ‖(1 : k)‖ < 1 := (QuotientAddGroup.eq_zero_iff _).1 h; simp at this)
  let f : ℚ →+ Additive Circle :=
    { toFun := fun q => Additive.ofMul (Circle.exp (2 * Real.pi * q))
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add, Circle.exp_add] }
  have hf : ∀ q, f q = 0 ↔ q ∈ AddSubgroup.zmultiples (1 : ℚ) := fun q => by
    change Circle.exp (2 * Real.pi * q) = 1 ↔ _
    rw [Circle.exp_eq_one, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun m => ?_
    rw [mul_comm, mul_left_inj' (by positivity)]
    simp only [zsmul_eq_mul, mul_one]
    exact ⟨fun h => by exact_mod_cast h.symm, fun h => by rw [← h]; simp⟩
  let e : AddCircle (1 : ℚ) →+ Additive Circle := QuotientAddGroup.lift _ f fun q h => (hf q).2 h
  refine ⟨fun x => (Additive.toMul (e (c (x : k ⧸ P))) : Circle), fun x y => by simp, fun x h => ?_, fun h => hc ?_⟩
  · have : (x : k ⧸ P) = 0 := (QuotientAddGroup.eq_zero_iff x).2 h
    simp [this]
  · obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (c ((1 : k) : k ⧸ P))
    beta_reduce at h
    rw [← hq] at h ⊢
    refine (QuotientAddGroup.eq_zero_iff _).2 ((hf q).1 ?_)
    exact Circle.coe_eq_one.1 h
def G (n : ℕ) (ϖ : k) (t : ℕ) : M k n := of fun i j => if (j : ℕ) = (i + t) % n then ϖ ^ ((i + t) / n) else 0
theorem G_add (ϖ : k) (s t : ℕ) : G n ϖ s * G n ϖ t = G n ϖ (s + t) := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single ⟨(i + s) % n, Nat.mod_lt _ i.pos⟩]
  · simp only [G, of_apply, if_true, Nat.mod_add_mod, add_assoc, mul_ite, mul_zero, ← pow_add]
    congr 2
    conv_rhs => rw [← add_assoc, ← Nat.div_add_mod (i + s) n, add_assoc, Nat.mul_add_div i.pos]
  · intro l _ h
    simp only [G, of_apply]
    rw [if_neg fun c => h (Fin.ext c), zero_mul]
  · simp
theorem G_n (ϖ : k) : G n ϖ n = ϖ • 1 := by
  ext i j
  simp [G, one_apply, Nat.mod_eq_of_lt i.2, Nat.add_div_right _ i.pos, Nat.div_eq_of_lt i.2, Fin.ext_iff, eq_comm]
theorem G_pow (ϖ : k) (t : ℕ) : G n ϖ 1 ^ (t + 1) = G n ϖ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ih, G_add]
variable {r : ℝ} [V : Val k n r]
theorem nG {ϖ : k} (h : ‖ϖ‖ = r ^ (-(n : ℤ))) (i t : ℕ) :
    ‖ϖ ^ ((i + t) / n)‖ = r ^ ((((i + t) % n : ℕ) : ℤ) - i - t) := by
  rw [norm_pow, h, ← zpow_natCast, ← _root_.zpow_mul]; congr 1
  have := Nat.div_add_mod (i + t) n
  zify at this ⊢; linarith
theorem G_B {ϖ : k} (h : ‖ϖ‖ = r ^ (-(n : ℤ))) (t : ℕ) : B r t (G n ϖ t) := fun i j => by
  simp only [G, of_apply]
  split_ifs with e
  · rw [nG h, e]
  · exact B.zero (V := V) i j
theorem ex_dat {ϖ : k} (h : ‖ϖ‖ = r ^ (-(n : ℤ))) : Nonempty (Dat k n r) := by
  have hn := V.hn
  have z : ϖ ≠ 0 := norm_pos_iff.1 (h ▸ zpow_pos (r0 (V := V)) _)
  obtain ⟨ψ, a1, a2, a3⟩ := ex_psi (k := k)
  let g : GL (Fin n) k := ⟨G n ϖ 1, ϖ⁻¹ • G n ϖ (n - 1),
    by rw [mul_smul_comm, G_add, show 1 + (n - 1) = n by omega, G_n]; simp [smul_smul, z],
    by rw [smul_mul_assoc, G_add, show n - 1 + 1 = n by omega, G_n]; simp [smul_smul, z]⟩
  refine ⟨⟨g, fun i => ⟨(i + 1) % n, Nat.mod_lt _ hn⟩, fun i => ϖ ^ ((i + 1) / n),
    fun x => if n = 1 then 1 else ψ x, G_B h 1, B.smul (m := -n) (by simp [h]) (G_B h (n - 1)) (by omega),
    fun _ => rfl, fun i => nG h i 1, fun i c => ?_, ⟨Units.mk0 ϖ z, h, Units.ext ?_⟩, fun x y => ?_, fun x hx => ?_,
    fun x hx => ?_, fun i hi => ⟨1, by simp, ?_⟩⟩⟩
  · ext p q
    by_cases e : p = i
    · subst e
      simp only [single_mul_apply_same, g, G, of_apply, single_apply, true_and, Fin.ext_iff, eq_comm]
      split_ifs <;> simp
    · rw [single_mul_apply_of_ne (h := e), single_apply_of_ne]; tauto
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    rw [Units.val_pow_eq_pow_val]
    change G _ ϖ 1 ^ _ = _
    rw [G_pow, G_n]; simp [smul_one_eq_diagonal]
  · split_ifs <;> simp [a1]
  · split_ifs <;> simp [a2 x hx]
  · split_ifs with e
    · rfl
    have : trace (g⁻¹).val = 0 := Finset.sum_eq_zero fun i _ => by
      change (ϖ⁻¹ • G n ϖ (n - 1)) i i = 0
      simp only [G, Matrix.smul_apply, of_apply]
      rw [if_neg, smul_zero]
      have := i.2
      by_cases c : (i : ℕ) = 0
      · rw [c, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show (i : ℕ) + (n - 1) = i - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [this, mul_zero, a2 0 (by simp)]
  · rw [if_neg]; exact a3
    rintro rfl; exact hi (Subsingleton.elim _ _)
end SimpleTraceFormula.SimpleSupercuspidal
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SimpleSupercuspidal
variable {k : Type} [NormedField k] [IsUltrametricDist k] {n : ℕ} {r : ℝ} [V : Val k n r]
def I (k : Type) [NormedField k] [IsUltrametricDist k] (n : ℕ) (r : ℝ) [Val k n r] : Subgroup (GL (Fin n) k) where
  carrier := {a | B r 0 a.val ∧ B r 0 (a⁻¹).val}
  mul_mem' ha hb := ⟨ha.1.mul hb.1, by rw [_root_.mul_inv_rev]; exact hb.2.mul ha.2⟩
  one_mem' := ⟨B.one, B.one⟩
  inv_mem' h := ⟨h.2, h.1⟩
def J (k : Type) [NormedField k] [IsUltrametricDist k] (n : ℕ) (r : ℝ) [Val k n r] : Subgroup (GL (Fin n) k) where
  carrier := {a | a ∈ I k n r ∧ ∃ s : k, ‖s‖ = 1 ∧ B r 1 (a.val - s • 1)}
  mul_mem' := fun {a b} ⟨ha, s, hs, h⟩ ⟨hb, t, ht, h'⟩ => ⟨mul_mem ha hb, s * t, by simp [hs, ht], by
    convert (h.mul' hb.1 (e := 1) (by simp)).add (h'.iwahoriFiltration_smul_of_norm_le_one hs.le) using 1
    simp [sub_mul, smul_sub, smul_smul]⟩
  one_mem' := ⟨one_mem _, 1, by simp, by simpa using B.zero⟩
  inv_mem' := fun {a} ⟨ha, s, hs, h⟩ => ⟨inv_mem ha, s⁻¹, by simp [hs], by
    have s0 : s ≠ 0 := norm_pos_iff.1 (hs ▸ one_pos)
    convert ((ha.2.mul' h (e := 1) (by simp)).iwahoriFiltration_smul_of_norm_le_one (c := s⁻¹) (by simp [hs])).neg using 1
    simp [mul_sub, smul_sub, smul_smul, s0]⟩
theorem conj_mem_iwahoriUnits {d : ℤ} {x a : GL (Fin n) k} (h : B r d x.val) (h' : B r (-d) (x⁻¹).val) (ha : a ∈ J k n r) :
    x * a * x⁻¹ ∈ J k n r := by
  obtain ⟨ha, s, hs, hb⟩ := ha
  refine ⟨⟨(h.mul ha.1).mul' h' (by omega), ?_⟩, s, hs, ?_⟩
  · rw [show (x * a * x⁻¹)⁻¹ = x * a⁻¹ * x⁻¹ by group]; exact (h.mul ha.2).mul' h' (by omega)
  · convert (h.mul hb).mul' h' (e := 1) (by omega) using 1
    simp [mul_sub, sub_mul]
theorem ntr {x : M k n} (h : B r 1 x) : ‖trace x‖ < 1 :=
  (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_pos (r0 (V := V)) _).le fun i _ => h.dle i).trans_lt
    (by simpa using (rlt (V := V) (x := -1) (y := 0)).2 (by simp))
def U (y : M k n) (h : y * y = 0) : GL (Fin n) k :=
  ⟨1 + y, 1 - y, by simp [mul_sub, add_mul, h], by simp [sub_mul, mul_add, h]⟩
namespace Dat
variable (D : Dat k n r)
def L (x : M k n) : ℂ := D.ψ (trace ((D.g⁻¹).val * x))
theorem L_add (x y) : D.L (x + y) = D.L x * D.L y := by simp only [L, mul_add, trace_add, D.add]
theorem L_two {x} (h : B r 2 x) : D.L x = 1 := D.triv _ (ntr (D.hg'.mul' h (by omega)))
theorem L_congr {x y} (h : B r 2 (x - y)) : D.L x = D.L y := by
  rw [← sub_add_cancel x y, L_add, D.L_two h, one_mul]
theorem L_sc {c : k} (h : ‖c‖ < 1) : D.L (c • 1) = 1 := by
  simpa [L] using D.tr c h
def χ (a : GL (Fin n) k) : ℂ := D.L ((a.val ⟨0, V.hn⟩ ⟨0, V.hn⟩)⁻¹ • a.val - 1)
theorem chi_eq {a : GL (Fin n) k} {s : k} (hs : ‖s‖ = 1) (h : B r 1 (a.val - s • 1)) :
    D.χ a = D.L (s⁻¹ • a.val - 1) := by
  have s0 : s ≠ 0 := norm_pos_iff.1 (hs ▸ one_pos)
  have h1 := h.dlt ⟨0, V.hn⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h1
  unfold χ
  generalize a.val ⟨0, V.hn⟩ ⟨0, V.hn⟩ = t at h1
  have h2 : ‖t * s⁻¹‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one₁₀ (by
    rw [show t * s⁻¹ - 1 = (t - s) * s⁻¹ by field_simp]; simpa [hs] using h1)
  have ht : ‖t‖ = 1 := by simpa [hs] using h2
  have t0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ one_pos)
  have h3 : ‖t⁻¹ - s⁻¹‖ < 1 := by
    rw [show t⁻¹ - s⁻¹ = -(t - s) * s⁻¹ * t⁻¹ by field_simp; ring]; simpa [hs, ht, norm_sub_rev] using h1
  rw [show t⁻¹ • a.val - 1 = (s⁻¹ • a.val - 1) + ((t⁻¹ - s⁻¹) * s) • (1 : M k n) + (t⁻¹ - s⁻¹) • (a.val - s • 1) by
    simp only [smul_sub, smul_smul, sub_smul]; abel, L_add, L_add, D.L_sc (by simpa [hs] using h3),
    D.L_two (B.smul (small1 (V := V) h3) h (by omega))]
  simp
theorem chi_mul (a) (ha : a ∈ J k n r) (b) (hb : b ∈ J k n r) : D.χ (a * b) = D.χ a * D.χ b := by
  obtain ⟨ha, s, hs, h⟩ := ha
  obtain ⟨hb, t, ht, h'⟩ := hb
  have s0 : s ≠ 0 := norm_pos_iff.1 (hs ▸ one_pos)
  have t0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ one_pos)
  rw [D.chi_eq hs h, D.chi_eq ht h', D.chi_eq (s := s * t) (by simp [hs, ht]) (by
    convert (h.mul' hb.1 (e := 1) (by simp)).add (h'.iwahoriFiltration_smul_of_norm_le_one hs.le) using 1
    simp [sub_mul, smul_sub, smul_smul]), ← L_add]
  refine D.L_congr ?_
  convert (h.iwahoriFiltration_smul_of_norm_le_one (c := s⁻¹) (by simp [hs])).mul' (h'.iwahoriFiltration_smul_of_norm_le_one (c := t⁻¹) (by simp [ht])) (e := 2) (by omega) using 1
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ s0, inv_mul_cancel₀ t0, one_smul]
  rw [show (s * t)⁻¹ • (a * b).val = s⁻¹ • a.val * t⁻¹ • b.val by simp [smul_smul, mul_comm]]
  generalize s⁻¹ • a.val = x; generalize t⁻¹ • b.val = y; noncomm_ring
theorem chi_one {a : GL (Fin n) k} (h : B r 1 (a.val - 1)) : D.χ a = D.L (a.val - 1) := by
  simpa using D.chi_eq (a := a) (s := 1) (by simp) (by simpa)
theorem nrm (a : GL (Fin n) k) : (D.g⁻¹ * a * D.g ∈ J k n r ↔ a ∈ J k n r) ∧
    (a ∈ J k n r → D.χ (D.g⁻¹ * a * D.g) = D.χ a) := by
  refine ⟨⟨fun h => ?_, fun h => conj_mem_iwahoriUnits D.hg' D.hg h⟩, fun ⟨_, s, hs, h⟩ => ?_⟩
  · simpa [mul_assoc] using conj_mem_iwahoriUnits D.hg D.hg' h
  rw [D.chi_eq hs h, D.chi_eq hs (by
    convert (D.hg'.mul h).mul' D.hg (e := 1) (by omega) using 1
    simp [mul_sub, sub_mul])]
  have : s⁻¹ • (D.g⁻¹ * a * D.g).val - 1 = (D.g⁻¹).val * (s⁻¹ • a.val - 1) * D.g.val := by simp [mul_sub, sub_mul]
  rw [this, L, L, ← mul_assoc, trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
theorem cu (x : GL (Fin n) k) {y : M k n} (h : y * y = 0) (hB : B r 1 (x.val * y * (x⁻¹).val)) :
    x * U y h * x⁻¹ ∈ J k n r ∧ D.χ (x * U y h * x⁻¹) = D.L (x.val * y * (x⁻¹).val) := by
  have e : (x * U y h * x⁻¹).val - 1 = x.val * y * (x⁻¹).val := by simp [U, mul_add, add_mul]
  refine ⟨⟨⟨?_, ?_⟩, 1, by simp, by rwa [one_smul, e]⟩, by rw [D.chi_one (e ▸ hB), e]⟩
  · rw [sub_eq_iff_eq_add.1 e]; exact (hB.mono (by omega)).add B.one
  · have : ((x * U y h * x⁻¹)⁻¹).val = 1 - x.val * y * (x⁻¹).val := by
      rw [show (x * U y h * x⁻¹)⁻¹ = x * (U y h)⁻¹ * x⁻¹ by group]
      change x.val * (1 - y) * (x⁻¹).val = _
      simp [mul_sub, sub_mul]
    rw [this]; exact B.one.sub (hB.mono (by omega))
def X (i : Fin n) (c : k) : M k n := single i (D.σ i) (c * D.γ i)
theorem elementary_mem_filtration_one (i) {c : k} (h : ‖c‖ ≤ 1) : B r 1 (D.X i c) :=
  B.single (by rw [norm_mul, D.hγ]; exact mul_le_of_le_one_left (zpow_pos (r0 (V := V)) _).le h)
theorem XX {i} (h : D.σ i ≠ i) (c) : D.X i c * D.X i c = 0 := single_mul_single_of_ne _ _ _ _ h _
theorem character_rootElement_eq (i c) : D.L (D.X i c) = D.ψ c := by
  rw [X, ← D.hX, L, ← mul_assoc, trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul, trace_single_eq_same]
theorem LF {b b' : M k n} (hb : B r 0 b) (hb' : B r 0 b') (i) {c : k} (h : ‖c‖ ≤ 1) :
    D.L (b * D.X i c * b') = D.ψ (b i i * c * b' (D.σ i) (D.σ i)) := by
  have : D.X i (b i i * c * b' (D.σ i) (D.σ i)) = (diagonal fun i => b i i) * D.X i c * diagonal fun i => b' i i := by
    ext p q
    simp only [X, mul_diagonal, diagonal_mul, single_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; ring
    · simp
  rw [← D.character_rootElement_eq i, this]
  refine D.L_congr ?_
  convert ((hb.sub_own_diagonal_mem_radical.mul (D.elementary_mem_filtration_one i h)).mul' hb' (e := 2) (by omega)).add
    ((hb.diagonal_mem_iwahoriOrder.mul (D.elementary_mem_filtration_one i h)).mul' hb'.sub_own_diagonal_mem_radical (by omega)) using 1
  noncomm_ring
theorem exc {i} (h : D.σ i ≠ i) {u u' : k} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) : ∃ c, ‖c‖ ≤ 1 ∧ D.ψ (u * c * u') ≠ 1 := by
  obtain ⟨x, h1, h2⟩ := D.nt i h
  have s0 : u ≠ 0 := norm_pos_iff.1 (hu ▸ one_pos)
  have t0 : u' ≠ 0 := norm_pos_iff.1 (hu' ▸ one_pos)
  exact ⟨u⁻¹ * x * u'⁻¹, by simpa [hu, hu'], by convert h2 using 2; field_simp⟩
theorem exists_character_conj_rootElement_ne_one {i} (h : D.σ i ≠ i) {b : GL (Fin n) k} (hb : b ∈ I k n r) :
    ∃ c, ‖c‖ ≤ 1 ∧ D.L (b.val * D.X i c * (b⁻¹).val) ≠ 1 := by
  obtain ⟨c, h1, h2⟩ := D.exc h (dunit hb.1 hb.2 b.mul_inv i).1 (dunit hb.1 hb.2 b.mul_inv (D.σ i)).2
  exact ⟨c, h1, by rwa [D.LF hb.1 hb.2 i h1]⟩
theorem psi_ne (x) : D.ψ x ≠ 0 := fun h => by
  have := D.add x (-x)
  rw [h, add_neg_cancel, D.triv 0 (by simp)] at this
  simp at this
theorem zpow_generator_mem_filtration (e : ℤ) : B r e (D.g ^ e).val ∧ B r (-e) ((D.g ^ e)⁻¹).val := by
  induction e using Int.induction_on with
  | zero => exact ⟨B.one, B.one⟩
  | succ e ih =>
    rw [_root_.zpow_add_one, _root_.mul_inv_rev]
    exact ⟨ih.1.mul D.hg, D.hg'.mul' ih.2 (by omega)⟩
  | pred e ih =>
    rw [_root_.zpow_sub_one, _root_.mul_inv_rev, inv_inv]
    exact ⟨ih.1.mul D.hg', D.hg.mul' ih.2 (by omega)⟩
theorem irreducible_charpoly_zpow_mul_of_isCoprime (e : ℤ) (he : IsCoprime e n) (a) (ha : a ∈ J k n r) : Irreducible (D.g ^ e * a).val.charpoly :=
  ell he ⟨(D.zpow_generator_mem_filtration e).1.mul' ha.1.1 (by omega), ((D.g ^ e * a)⁻¹).val, by
    rw [_root_.mul_inv_rev]; exact ha.1.2.mul' (D.zpow_generator_mem_filtration e).2 (by omega), Units.inv_mul _⟩
end Dat
end SimpleTraceFormula.SimpleSupercuspidal
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SimpleSupercuspidal
variable {k : Type} [NormedField k] [IsUltrametricDist k] {n : ℕ} {r : ℝ} [V : Val k n r]
section mon
omit V
variable {m : GL (Fin n) k} {w : Equiv.Perm (Fin n)} {d : Fin n → k}
  (h : m.val = of fun i j => if i = w j then d j else 0)
include h
theorem mon_inv (i j) : (m⁻¹).val i (w j) * d j = (1 : M k n) i j := by
  rw [← m.inv_mul, h, mul_apply]; simp
theorem mon_ne (j) : d j ≠ 0 := fun c => by simpa [c] using mon_inv h j j
theorem mon_conj (i j c) : m.val * single i j c * (m⁻¹).val = single (w i) (w j) (d i * c * (d j)⁻¹) := by
  rw [Units.mul_inv_eq_iff_eq_mul, h]
  ext p q
  have := mon_ne h j
  rw [mul_apply, mul_apply, Finset.sum_eq_single i, Finset.sum_eq_single (w j)]
  · simp only [of_apply, single_apply, true_and, and_true, w.injective.eq_iff, eq_comm (a := p)]
    by_cases e1 : w i = p <;> by_cases e2 : j = q <;> simp [e1, e2]
    subst e2; field_simp
  · intro l _ e; rw [single_apply_of_ne, zero_mul]; tauto
  · simp
  · intro l _ e; rw [single_apply_of_ne, mul_zero]; tauto
  · simp
end mon
omit V in
theorem nmul {a b : M k n} {s t : ℝ} (ha : ∀ i j, ‖a i j‖ ≤ s) (hb : ∀ i j, ‖b i j‖ ≤ t) (i j) : ‖(a * b) i j‖ ≤ s * t := by
  have h1 := (norm_nonneg _).trans (ha i j)
  have h2 := (norm_nonneg _).trans (hb i j)
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h1 h2) fun l _ => by
    rw [norm_mul]; exact mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) h1
section shape
omit V
def Up (p : M k n) : Prop := ∀ s t, t < s → p s t = 0
def Sh (c : Fin n) (y : M k n) : Prop := ∀ s t, ¬ (s ≤ c ∧ c < t) → y s t = 0
theorem Sh.l {c} {p y : M k n} (hy : Sh c y) (hp : Up p) : Sh c (p * y) := fun s t h => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases e : l < s
  · rw [hp _ _ e, zero_mul]
  · rw [hy l t (fun c => h ⟨by omega, c.2⟩), mul_zero]
theorem Sh.rr {c} {p y : M k n} (hy : Sh c y) (hp : Up p) : Sh c (y * p) := fun s t h => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases e : t < l
  · rw [hp _ _ e, mul_zero]
  · rw [hy s l (fun c => h ⟨c.1, by omega⟩), zero_mul]
theorem Sh.sq {c} {y : M k n} (hy : Sh c y) : y * y = 0 := by
  ext s t
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases e : c < l
  · rw [hy l t (fun c => by omega), mul_zero]
  · rw [hy s l (fun c => e c.2), zero_mul]
def up (b : M k n) : M k n := of fun i j => if j < i then 0 else b i j
theorem up_up (b : M k n) : Up (up b) := fun _ _ h => if_pos h
end shape
theorem up_sub {b : M k n} (h : B r 0 b) (i j) : ‖(up b - b) i j‖ ≤ r ^ (-1 : ℤ) := by
  refine small1 (V := V) ?_
  simp only [up, Matrix.sub_apply, of_apply]
  split_ifs with e
  · simpa using h.low e
  · simp
namespace Dat
variable (D : Dat k n r)
def Tw (x : GL (Fin n) k) : Prop := ∀ a ∈ J k n r, x * a * x⁻¹ ∈ J k n r → D.χ (x * a * x⁻¹) = D.χ a
theorem step2 {x} (hx : x ∈ I k n r) (h : D.Tw x) : x ∈ J k n r := by
  have u := dunit hx.1 hx.2 x.mul_inv
  have key : ∀ i, ‖x.val i i - x.val (D.σ i) (D.σ i)‖ < 1 := fun i => by
    by_cases e : D.σ i = i
    · simp [e]
    have h1 : ‖x.val i i * (x⁻¹).val (D.σ i) (D.σ i) - 1‖ < 1 := by
      by_contra c
      obtain ⟨y, y1, y2⟩ := D.nt i e
      set t := x.val i i * (x⁻¹).val (D.σ i) (D.σ i) - 1 with ht
      have t0 : t ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (not_lt.1 c))
      have hc : ‖y * t⁻¹‖ ≤ 1 := by
        rw [norm_mul, norm_inv]; exact mul_le_one₀ y1 (by positivity) (inv_le_one_of_one_le₀ (not_lt.1 c))
      have a1 := D.cu 1 (D.XX e (y * t⁻¹)) (by simpa using D.elementary_mem_filtration_one i hc)
      have a2 := D.cu x (D.XX e (y * t⁻¹)) ((hx.1.mul (D.elementary_mem_filtration_one i hc)).mul' hx.2 (by omega))
      simp only [one_mul, inv_one, mul_one, Units.val_one] at a1
      have := h _ a1.1 a2.1
      rw [a1.2, a2.2, D.LF hx.1 hx.2 i hc, D.character_rootElement_eq, show x.val i i * (y * t⁻¹) * (x⁻¹).val (D.σ i) (D.σ i) = y + y * t⁻¹ by
        rw [mul_right_comm, sub_eq_iff_eq_add.1 ht.symm]; field_simp, D.add] at this
      exact y2 (mul_right_cancel₀ (D.psi_ne _) (this.trans (one_mul _).symm))
    have h2 := dinv hx.1 hx.2 x.mul_inv (D.σ i)
    have h3 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 ((norm_neg _).trans_lt h2))
    rw [show ∀ a b c : k, a * c - 1 + -(b * c - 1) = (a - b) * c by intros; ring, norm_mul, (u _).2, mul_one] at h3
    exact h3
  let z : Fin n := ⟨0, V.hn⟩
  refine ⟨hx, x.val z z, (u z).1, ?_⟩
  rw [smul_one_eq_diagonal]
  refine hx.1.sub_diagonal_mem_radical (cyc D.σ D.hσ (fun i => ‖x.val i i - x.val z z‖ < 1) (fun i hi => ?_) (a := z) (by simp))
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hi ((norm_neg _).trans_lt (key i)))
  rwa [show ∀ a b c : k, a - b + -(a - c) = c - b by intros; ring] at this
theorem step1 {x a b : GL (Fin n) k} (ha : a ∈ I k n r) (hb : b ∈ I k n r) {w : Equiv.Perm (Fin n)} {d : Fin n → k}
    (hm : (a * x * b).val = of fun i j => if i = w j then d j else 0) (h : D.Tw x) :
    ∃ e, B r e x.val ∧ B r (-e) (x⁻¹).val := by
  choose e he using fun j => V.hv _ (mon_ne hm j)
  let t : Fin n → ℤ := fun j => j - w j - n * e j
  have key : ∀ i, t i ≤ t (D.σ i) := fun i => by
    by_contra c
    have e0 : D.σ i ≠ i := fun e => c (by rw [e])
    obtain ⟨c', c1, c2⟩ := D.exists_character_conj_rootElement_ne_one e0 hb
    have a1 := D.cu b (D.XX e0 c') ((hb.1.mul (D.elementary_mem_filtration_one i c1)).mul' hb.2 (by omega))
    have b2 : B r 2 ((x * b).val * D.X i c' * ((x * b)⁻¹).val) := by
      have : B r 2 ((a * x * b).val * D.X i c' * ((a * x * b)⁻¹).val) := by
        rw [X, mon_conj hm]
        refine B.single ?_
        rw [norm_mul, norm_mul, norm_mul, norm_inv, he, he, D.hγ, ← _root_.zpow_neg]
        have p := r0 (V := V)
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) c1)
          (by positivity)) (by positivity)).trans ?_
        rw [← zpow_add₀ p.ne', ← zpow_add₀ p.ne', rle (V := V)]
        simp only [t] at c; omega
      convert (ha.2.mul this).mul' ha.1 (e := 2) (by omega) using 1
      simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
    have a2 := D.cu (x * b) (D.XX e0 c') (b2.mono (by omega))
    rw [D.L_two b2, show x * b * U _ (D.XX e0 c') * (x * b)⁻¹ = x * (b * U _ (D.XX e0 c') * b⁻¹) * x⁻¹ by group] at a2
    exact c2 (a1.2.symm.trans ((h _ a1.1 a2.1).symm.trans a2.2))
  let z : Fin n := ⟨0, V.hn⟩
  have all : ∀ i j, t i ≤ t j := fun i => cyc D.σ D.hσ (fun j => t i ≤ t j) (fun j hj => hj.trans (key j)) le_rfl
  have m1 : B r (t z) (a * x * b).val := fun i j => by
    rw [hm, of_apply]
    split_ifs with c
    · have := all z j
      rw [he, rle (V := V), c]; simp only [t] at this ⊢; omega
    · exact B.zero (V := V) i j
  have m2 : B r (-t z) ((a * x * b)⁻¹).val := fun i j => by
    obtain ⟨j, rfl⟩ := w.surjective j
    rw [(eq_mul_inv_iff_mul_eq₀ (mon_ne hm j)).2 (mon_inv hm i j)]
    by_cases c : i = j
    · have := all j z
      rw [c, one_apply_eq, one_mul, norm_inv, he, ← _root_.zpow_neg, rle (V := V)]; simp only [t] at this ⊢; omega
    · rw [one_apply_ne c, zero_mul]; exact B.zero (V := V) i (w j)
  refine ⟨t z, ?_, ?_⟩
  · rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group]; exact (ha.2.mul m1).mul' hb.2 (by simp)
  · rw [show x⁻¹ = b * (a * x * b)⁻¹ * a by group]; exact (hb.1.mul m2).mul' ha.1 (by simp)
theorem character_conj_zpow_generator (e : ℤ) : ∀ a ∈ J k n r, D.χ ((D.g ^ e)⁻¹ * a * D.g ^ e) = D.χ a := by
  induction e using Int.induction_on with
  | zero => simp
  | succ e ih =>
    intro a ha
    rw [show (D.g ^ (e + 1 : ℤ))⁻¹ * a * D.g ^ (e + 1 : ℤ) = (D.g ^ (e : ℤ))⁻¹ * (D.g⁻¹ * a * D.g) * D.g ^ (e : ℤ) by group,
      ih _ ((D.nrm a).1.2 ha), (D.nrm a).2 ha]
  | pred e ih =>
    intro a ha
    have h1 := conj_mem_iwahoriUnits D.hg D.hg' ha
    rw [show (D.g ^ (-e - 1 : ℤ))⁻¹ * a * D.g ^ (-e - 1 : ℤ) = (D.g ^ (-e : ℤ))⁻¹ * (D.g * a * D.g⁻¹) * D.g ^ (-e : ℤ) by group,
      ih _ h1, ← (D.nrm _).2 h1]
    congr 1; group
theorem int {x a b : GL (Fin n) k} (ha : a ∈ I k n r) (hb : b ∈ I k n r) {w : Equiv.Perm (Fin n)} {d : Fin n → k}
    (hm : (a * x * b).val = of fun i j => if i = w j then d j else 0) (h : D.Tw x) :
    ∃ e : ℤ, (D.g ^ e)⁻¹ * x ∈ J k n r := by
  obtain ⟨e, h1, h2⟩ := D.step1 ha hb hm h
  refine ⟨e, D.step2 ⟨(D.zpow_generator_mem_filtration e).2.mul' h1 (by omega), by
    rw [_root_.mul_inv_rev, inv_inv]; exact h2.mul' (D.zpow_generator_mem_filtration e).1 (by omega)⟩ fun y hy _ => ?_⟩
  have := conj_mem_iwahoriUnits h1 h2 hy
  rw [← h y hy this, ← D.character_conj_zpow_generator e _ this]; congr 1; group
theorem cusp {c : Fin n} (hc : ∃ b, c < b) {x p a b : GL (Fin n) k} (hp : Up p.val) (hp' : Up (p⁻¹).val)
    (ha : a ∈ I k n r) (hb : b ∈ I k n r) {w : Equiv.Perm (Fin n)} {d : Fin n → k}
    (hm : (a * (x * p) * b).val = of fun i j => if i = w j then d j else 0)
    (m1 : ∀ i j, ‖(a * (x * p) * b).val i j‖ ≤ 1) (m2 : ∀ i j, ‖((a * (x * p) * b)⁻¹).val i j‖ ≤ 1) :
    ∃ y, ∃ h : Sh c y, x * U y h.sq * x⁻¹ ∈ J k n r ∧ D.χ (x * U y h.sq * x⁻¹) ≠ 1 := by
  obtain ⟨q, q1, q2⟩ : ∃ q, w.symm q ≤ c ∧ c < w.symm (D.σ q) := by
    by_contra H
    push Not at H
    obtain ⟨b, hb⟩ := hc
    have := cyc D.σ D.hσ (fun q => w.symm q ≤ c) H (a := w c) (by simp) (w b)
    simp only [Equiv.symm_apply_apply] at this; omega
  have e0 : D.σ q ≠ q := fun e => by rw [e] at q2; omega
  obtain ⟨c', c1, c2⟩ := D.exists_character_conj_rootElement_ne_one e0 (inv_mem ha)
  set m := a * (x * p) * b with hm'
  let S : M k n := single (w.symm q) (w.symm (D.σ q)) ((d (w.symm q))⁻¹ * (c' * D.γ q) * d (w.symm (D.σ q)))
  have hS : m.val * S * (m⁻¹).val = D.X q c' := by
    have := mon_ne hm (w.symm q); have := mon_ne hm (w.symm (D.σ q))
    rw [mon_conj hm, X]; simp only [Equiv.apply_symm_apply]; congr 1; field_simp
  have sh : Sh c S := fun s t h => single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact h ⟨q1, q2⟩)
  have r1 : r ^ (-1 : ℤ) < 1 := by simpa using (rlt (V := V) (x := -1) (y := 0)).2 (by simp)
  have z1 : B r 1 (m.val * ((b⁻¹).val * (up b.val - b.val)) * (m⁻¹).val) := B.mem_radical_of_norm_lt_one fun i j =>
    (nmul (nmul m1 (nmul hb.2.int (up_sub hb.1))) m2 i j).trans_lt (by simpa using r1)
  have z2 : B r 1 (m.val * ((up (b⁻¹).val - (b⁻¹).val) * b.val) * (m⁻¹).val) := B.mem_radical_of_norm_lt_one fun i j =>
    (nmul (nmul m1 (nmul (up_sub hb.2) hb.1.int)) m2 i j).trans_lt (by simpa using r1)
  have hX := D.elementary_mem_filtration_one q c1
  have key : B r 2 (x.val * (p.val * (up b.val * S * up (b⁻¹).val) * (p⁻¹).val) * (x⁻¹).val -
      (a⁻¹).val * D.X q c' * (a⁻¹⁻¹).val) := by
    have := (ha.2.mul ((((z1.mul hX).mul' z2 (e := 2) (by omega)).add (z1.mul' hX (by omega))).add
      (hX.mul' z2 (by omega)))).mul' ha.1 (e := 2) (by omega)
    convert this using 1
    rw [show x = a⁻¹ * m * b⁻¹ * p⁻¹ by rw [hm']; group, ← hS]
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, mul_sub, sub_mul,
      mul_add, add_mul, Units.inv_mul, Units.mul_inv, mul_one, one_mul]
    abel
  have sh' := (((sh.l (up_up b.val)).rr (up_up (b⁻¹).val)).l hp).rr hp'
  have a1 := D.cu x sh'.sq (by
    simpa using (key.mono (m' := 1) (by omega)).add ((ha.2.mul hX).mul' ha.1 (by omega)))
  exact ⟨_, sh', a1.1, by rwa [a1.2, D.L_congr key]⟩
end Dat
end SimpleTraceFormula.SimpleSupercuspidal
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SimpleSupercuspidal
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem nonempty_ssc_of_iwahoriBruhatDecomposition (hI : IwahoriBruhatDecomposition) (hn : 0 < n) : Nonempty (SimpleSupercuspidalType v n) := by
  obtain ⟨r, hr, hq⟩ : ∃ r : ℝ, 1 < r ∧ r ^ n = qv v :=
    ⟨qv v ^ (n⁻¹ : ℝ), Real.one_lt_rpow (one_lt_residueCard₇ v) (by positivity), Real.rpow_inv_natCast_pow (residueCard_pos₃ v).le hn.ne'⟩
  have V : Val (Fv F v) n r := ⟨hr, hn, fun x hx => by
    obtain ⟨e, he⟩ := exists_norm_zpow hx
    exact ⟨e, by rw [he, ← hq, _root_.zpow_mul, zpow_natCast]⟩⟩
  have hϖ : ‖(unif v).val‖ = r ^ (-(n : ℤ)) := by rw [norm_unif, ← hq, _root_.zpow_neg, zpow_natCast]
  obtain ⟨D⟩ := ex_dat hϖ
  obtain ⟨-, -, i1, i2⟩ := hI F v n (unif v) (norm_unif v)
  have iw : ∀ a ∈ AutomorphicRepresentationsGL.Iw v n, B r 0 a.val := fun a ha => B.mem_iwahoriOrder_of_norm (mem_integralGLSubgroup.1 ((i1 a).1 ha).1).1 ((i1 a).1 ha).2
  have iw' : ∀ a ∈ AutomorphicRepresentationsGL.Iw v n, a ∈ I (Fv F v) n r := fun a ha => ⟨iw a ha, iw _ (inv_mem ha)⟩
  have c2 : ∀ {a : M (Fv F v) n}, Cong v 2 a → B r 2 (a - 1) := fun h i j => (h i j).trans (by
    rw [← hq, ← inv_pow, ← pow_mul, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, rle (V := V)]; push_cast; omega)
  have c0 : ∀ {a : M (Fv F v) n}, Cong v 2 a → B r 0 a := fun h => by
    simpa using ((c2 h).mono (m' := 0) (by omega)).add B.one
  have op : IsOpen (J (Fv F v) n r : Set (GLv (Fin n) v)) :=
    Subgroup.isOpen_mono (H₁ := PrincipalCongruenceSubgroupGL v (Fin n) 2) (fun a ha => ⟨⟨c0 ha.1, c0 ha.2⟩, 1, by simp, by simpa using (c2 ha.1).mono (by omega)⟩)
      (principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) 2)
  have le : J (Fv F v) n r ≤ IntegralGLSubgroup v (Fin n) := fun a ha => mem_integralGLSubgroup.2 ⟨ha.1.1.int, ha.1.2.int⟩
  obtain ⟨z, z1, z2⟩ := D.pow
  refine ⟨⟨J _ n r, D.χ, D.g, op, integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ op) le, D.chi_mul, ?_, le,
    fun u hu => ⟨⟨B.diag fun _ => by simp [hu], B.diag fun _ => by simp [hu]⟩, u, hu, ?_⟩, D.nrm, ?_, ⟨z, z2⟩, fun c hc x => ?_,
    D.irreducible_charpoly_zpow_mul_of_isCoprime, fun x hx => ?_⟩⟩
  · filter_upwards [(principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) 2).mem_nhds (one_mem _)] with a ha
    rw [D.chi_one ((c2 ha.1).mono (by omega)), D.L_two (c2 ha.1)]
  · simpa [smul_one_eq_diagonal] using B.zero
  · have := congrArg (fun x : GLv (Fin n) v => ‖x.val.det‖) z2
    simp only [Units.val_pow_eq_pow_val, det_pow, norm_pow, GeneralLinearGroup.coe_scalar, scalar_apply, det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn.ne').1 this, z1, ← hϖ, norm_unif]
  · obtain ⟨u, μ, κ, hκ, hu, e⟩ := iwasawa_GL x⁻¹
    have hp : Up (u * tμ n v μ).val := fun s t h => by
      rw [Units.val_mul, show (tμ n v μ).val = diagonal _ from rfl, mul_diagonal, hu s t h.le, one_apply_ne h.ne', zero_mul]
    have hp' : Up ((u * tμ n v μ)⁻¹).val := by
      have := (u * tμ n v μ).invertible
      rw [coe_units_inv]
      exact fun s t h => blockTriangular_inv_of_blockTriangular (b := id) (fun s t h => hp s t h) h
    have e' : x * (u * tμ n v μ) = κ⁻¹ := by rw [← inv_inv x, e]; group
    obtain ⟨a, ha, b, hb, w, m, hm⟩ := i2 (x * (u * tμ n v μ))
    have hK : a * (x * (u * tμ n v μ)) * b ∈ IntegralGLSubgroup v (Fin n) :=
      mul_mem (mul_mem ((i1 a).1 ha).1 (e' ▸ inv_mem hκ)) ((i1 b).1 hb).1
    obtain ⟨y, h, h1⟩ := D.cusp hc hp hp' (iw' a ha) (iw' b hb) hm (mem_integralGLSubgroup.1 hK).1 (mem_integralGLSubgroup.1 hK).2
    refine ⟨_, mem_unipotentRadicalGL.2 fun s t l => ?_, h1⟩
    change (1 + y) s t = _
    rw [Matrix.add_apply, h s t, add_zero]
    rintro ⟨l1, l2⟩
    simp [l1, l2.not_ge] at l
  · obtain ⟨a, ha, b, hb, w, m, hm⟩ := i2 x
    exact D.int (iw' a ha) (iw' b hb) hm hx
end SimpleTraceFormula.SimpleSupercuspidal
end
end
