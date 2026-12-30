import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AutomorphyTheorems
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.CommutingNilpotents
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Iw
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open LocalHarmonicAnalysis.CasselmanShalikaSymplectic (R1)
theorem norm_diag_eq_one_of_mem_iwahori₂ {g : GLv (Fin n) v} (h : g ∈ AutomorphicRepresentationsGL.Iw v n) (a) : ‖g.val a a‖ = 1 := by
  have h1 := mem_I.1 h
  have h2 := mem_I.1 (inv_mem h)
  refine ((mem_integralGLSubgroup.1 h1.1).1 a a).eq_or_lt.resolve_right fun l => ?_
  have : ‖(g.val * (g⁻¹).val) a a‖ ≤ (qv v)⁻¹ := by
    rw [mul_apply]; refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun k _ => ?_
    rw [norm_mul]
    rcases lt_or_ge a k with e | e
    · exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_integralGLSubgroup.1 h1.1).1 _ _)).trans ((norm_lt_one_iff _).1 (h2.2 _ _ e))
    · exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 h2.1).1 _ _)).trans ((norm_lt_one_iff _).1
        (e.eq_or_lt.elim (fun e => e ▸ l) (h1.2 _ _)))
  rw [Units.mul_inv, one_apply_eq, norm_one] at this
  exact (inv_residueCard_lt_one₂ v).not_ge this
def RowOperationMatrix (k : GLv (Fin n) v) (a : Fin n) (S : Fin n → Prop) [DecidablePred S] : Matrix (Fin n) (Fin n) (Fv F v) :=
  of fun i j => if i = a then (if S j then k.val a j / k.val a a else 0) else 0
theorem RO_mul_self_eq_zero {k : GLv (Fin n) v} {a S} [DecidablePred S] (h : ¬ S a) : RowOperationMatrix k a S * RowOperationMatrix k a S = 0 :=
  Matrix.ext fun i j => by simp [RowOperationMatrix, mul_apply, h]
theorem elim {H : Subgroup (GLv (Fin n) v)} (h1 : ∀ k ∈ H, ∀ a, k.val a a ≠ 0) {κ : Fin n → ℤ} (hκ : Function.Injective κ)
    (h2 : ∀ k ∈ H, ∀ a, ∃ m ∈ H, m.val = 1 - RowOperationMatrix k a fun j => κ a < κ j) {k} (hk : k ∈ H) :
    ∃ m ∈ H, m ∈ unipotentRadicalGL (-κ) (Fv F v) ∧ k * m ∈ weightParabolicGL v κ := by
  have : ∀ s : Finset (Fin n), ∃ m ∈ H, m ∈ unipotentRadicalGL (-κ) (Fv F v) ∧ ∀ a ∈ s, ∀ b, κ a < κ b → (k * m).val a b = 0 := fun s => by
    induction s using Finset.induction_on_max_value κ with
    | empty => exact ⟨1, one_mem _, one_mem _, by simp⟩
    | insert a s ha mx ih =>
      obtain ⟨m, m1, m2, m3⟩ := ih
      obtain ⟨m', a1, a2⟩ := h2 _ (mul_mem hk m1) a
      refine ⟨m * m', mul_mem m1 a1, mul_mem m2 (mem_unipotentRadicalGL.2 fun i j e => ?_), fun x hx b e => ?_⟩
      · have : i = a → ¬ κ a < κ j := by rintro rfl; simpa using e
        simp only [a2, RowOperationMatrix, Matrix.sub_apply, of_apply]; split_ifs <;> simp_all
      · have p := h1 _ (mul_mem hk m1) a
        rw [← mul_assoc, Units.val_mul, a2]
        generalize k * m = y at *
        rw [mul_sub, mul_one, Matrix.sub_apply, mul_apply]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · simp [RowOperationMatrix, e]; field_simp; simp
        · simp [RowOperationMatrix, m3 x hx b e, m3 x hx a ((mx x hx).lt_of_ne fun e => ha (hκ e ▸ hx))]
  obtain ⟨m, a, b, c⟩ := this Finset.univ
  exact ⟨m, a, b, fun x => c x (Finset.mem_univ x)⟩
theorem exists_iwahori_radical_mul_mem_parabolic {κ : Fin n → ℤ} (hκ : Function.Injective κ) {k} (hk : k ∈ AutomorphicRepresentationsGL.Iw v n) :
    ∃ m ∈ AutomorphicRepresentationsGL.Iw v n, m ∈ unipotentRadicalGL (-κ) (Fv F v) ∧ k * m ∈ weightParabolicGL v κ :=
  elim (fun k h a => norm_pos_iff.1 (by simp [norm_diag_eq_one_of_mem_iwahori₂ h])) hκ (fun k h a => uni _ (RO_mul_self_eq_zero (lt_irrefl _))
    (fun i j => by simp only [RowOperationMatrix, of_apply]; split_ifs <;> simp [norm_diag_eq_one_of_mem_iwahori₂ h, (mem_integralGLSubgroup.1 (I_le h)).1 a j])
    fun i j e => by
      simp only [RowOperationMatrix, of_apply]; split_ifs with x <;> simp only [norm_zero, one_pos, norm_div, norm_diag_eq_one_of_mem_iwahori₂ h, div_one]
      exact (mem_I.1 h).2 _ _ (x ▸ e)) hk
abbrev NN (v : Pl F) (n : ℕ) := unipotentRadicalGL (mu n) (Fv F v)
theorem mem_N {g : GLv (Fin n) v} : g ∈ NN v n ↔ ∀ a b, b ≤ a → g.val a b = (1 : Matrix _ _ _) a b := by
  simp [mem_unipotentRadicalGL, Rad, mu]
theorem exists_radical_mul_mem_parabolic {κ : Fin n → ℤ} (hκ : Function.Injective κ) {k} (hk : k ∈ NN v n) :
    ∃ m ∈ NN v n, m ∈ unipotentRadicalGL (-κ) (Fv F v) ∧ k * m ∈ weightParabolicGL v κ :=
  elim (fun k h a => by simp [mem_N.1 h a a]) hκ (fun k h a => by
    have s := RO_mul_self_eq_zero (k := k) (S := fun j => κ a < κ j) (lt_irrefl (κ a))
    refine ⟨⟨1 - RowOperationMatrix k a _, 1 + RowOperationMatrix k a fun j => κ a < κ j, by simp [mul_add, sub_mul, s], by simp [add_mul, mul_sub, s]⟩,
      mem_N.2 fun i j e => ?_, rfl⟩
    simp only [RowOperationMatrix, Matrix.sub_apply, of_apply]; split_ifs with x y
    · subst x; rw [mem_N.1 h i j e, one_apply_ne (by rintro rfl; simp at y)]; simp
    all_goals exact sub_zero _) hk
theorem mu_inj : Function.Injective (mu n) := fun a b e => by simp only [mu] at e; omega
theorem fact {k} (hk : k ∈ AutomorphicRepresentationsGL.Iw v n) : ∃ u ∈ NN v n, u ∈ AutomorphicRepresentationsGL.Iw v n ∧ ∃ l ∈ AutomorphicRepresentationsGL.Iw v n, l ∈ weightParabolicGL v (-mu n) ∧ k = u * l := by
  obtain ⟨m, a, b, c⟩ := exists_iwahori_radical_mul_mem_parabolic (neg_injective.comp mu_inj) (inv_mem hk)
  exact ⟨m, by rw [NN, ← neg_neg (mu n)]; exact b, a, _, inv_mem (mul_mem (inv_mem hk) a), inv_mem c, by simp⟩
theorem norm_conj_perm_torus_entry (τ : Equiv.Perm (Fin n)) (d : Fin n → ℤ) (k : GLv (Fin n) v) (a b) :
    ‖((permGL _ τ * tG v d)⁻¹ * k * (permGL _ τ * tG v d)).val a b‖ = qv v ^ (d a - d b) * ‖k.val (τ a) (τ b)‖ := by
  have := uniformizerTorus_conj_val (μ := -d) (g := (permGL _ τ)⁻¹ * k * permGL (Fv F v) τ)
  rw [tG_map_neg, inv_inv] at this
  rw [show (permGL _ τ * tG v d)⁻¹ * k * (permGL _ τ * tG v d) = (tG v d)⁻¹ * ((permGL _ τ)⁻¹ * k * permGL _ τ) * tG v d by group,
    this, Cj, of_apply, norm_mul, norm_unif_zpow, mul_permGL, permGL_inv_mul]
  congr 2; simp only [Pi.neg_apply]; ring
theorem cj (τ : Equiv.Perm (Fin n)) (d : Fin n → ℤ) {k : GLv (Fin n) v} (h0 : ‖k.val.det‖ = 1)
    (h : ∀ a b, k.val (τ a) (τ b) = 0 ∨ ∃ m : ℤ, ‖k.val (τ a) (τ b)‖ ≤ qv v ^ m ∧ d a - d b + m ≤ if b < a then -1 else 0) :
    (permGL _ τ * tG v d)⁻¹ * k * (permGL _ τ * tG v d) ∈ AutomorphicRepresentationsGL.Iw v n := by
  have : ∀ a b, ‖((permGL _ τ * tG v d)⁻¹ * k * (permGL _ τ * tG v d)).val a b‖ ≤ qv v ^ (if b < a then -1 else 0 : ℤ) :=
    fun a b => by
      rw [norm_conj_perm_torus_entry]
      rcases h a b with e | ⟨m, e, l⟩
      · rw [e, norm_zero, mul_zero]; exact (zpow_pos (residueCard_pos₃ v) _).le
      · exact (mul_le_mul_of_nonneg_left e (zpow_pos (residueCard_pos₃ v) _).le).trans (by
          rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le l)
  refine mem_I.2 ⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => (this a b).trans (zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by split_ifs <;> simp)), ?_⟩,
    fun a b e => (norm_lt_one_iff _).2 (by simpa [e] using this a b)⟩
  rw [Units.val_mul, Units.val_mul, det_units_conj', h0]
theorem I_bd {k : GLv (Fin n) v} (h : k ∈ AutomorphicRepresentationsGL.Iw v n) (a b) : ‖k.val a b‖ ≤ qv v ^ (if b < a then -1 else 0 : ℤ) := by
  split_ifs with e
  exacts [by simpa using (norm_lt_one_iff _).1 ((mem_I.1 h).2 a b e), by simpa using (mem_integralGLSubgroup.1 (I_le h)).1 a b]
theorem conj_perm_mem_iwahori (τ : Equiv.Perm (Fin n)) {k : GLv (Fin n) v} (hk : k ∈ IntegralGLSubgroup v (Fin n))
    (h : ∀ a b, b < a → ‖k.val (τ a) (τ b)‖ < 1) : (permGL _ τ)⁻¹ * k * permGL _ τ ∈ AutomorphicRepresentationsGL.Iw v n :=
  mem_I.2 ⟨mul_mem (mul_mem (inv_mem (permGL_mem _)) hk) (permGL_mem _), fun a b e => by
    rw [mul_permGL, permGL_inv_mul]; exact h a b e⟩
theorem dg_mem_iwahori_of_norm_eq_one {s : Fin n → (Fv F v)ˣ} (h : ∀ i, ‖(s i).val‖ = 1) : dg s ∈ AutomorphicRepresentationsGL.Iw v n :=
  mem_I.2 ⟨diagonal_mem_integralGL_iff.2 h, fun a b e => by simp [diagonalGL_val, diagonal_apply_ne _ e.ne']⟩
variable {a b : Fin n}
def X (h : a ≠ b) (u : Fv F v) : GLv (Fin n) v := ⟨transvection a b u, transvection a b (-u),
  by simp [transvection_mul_transvection_same _ _ h], by simp [transvection_mul_transvection_same _ _ h]⟩
theorem X_val (h : a ≠ b) (u : Fv F v) (i j) : (X h u).val i j = (1 : Matrix _ _ _) i j + if a = i ∧ b = j then u else 0 := by
  simp [X, transvection, single]
theorem X_mul (h : a ≠ b) (u : Fv F v) (g : GLv (Fin n) v) (i j) :
    (X h u * g).val i j = g.val i j + if i = a then u * g.val b j else 0 := by
  by_cases e : i = a <;> simp [X, e]
theorem X_det (h : a ≠ b) (u : Fv F v) : ‖(X h u).val.det‖ = 1 := by simp [X, det_transvection_of_ne _ _ h]
theorem X_K (h : a ≠ b) {u : Fv F v} (l : ‖u‖ ≤ 1) : X h u ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
  rw [X_val]; exact norm_add_le_of_le_local (IsIntegralMatrix₃.one i j) (by split_ifs <;> simp [l]), X_det h u⟩
theorem diagonal_mul_val_apply (s : Fin n → (Fv F v)ˣ) (g : GLv (Fin n) v) (i j) : (dg s * g).val i j = (s i).val * g.val i j := by
  simp [diagonalGL_val]
def sg (b : Fin n) : GLv (Fin n) v := dg fun i => if i = b then -1 else 1
theorem sign_mem_iwahoriSubgroup : (sg b : GLv (Fin n) v) ∈ AutomorphicRepresentationsGL.Iw v n := dg_mem_iwahori_of_norm_eq_one fun i => by split_ifs <;> simp
theorem permGL_swap_inv : (permGL (Fv F v) (Equiv.swap a b))⁻¹ = permGL _ (Equiv.swap a b) := LocalHarmonicAnalysis.Sph.perm_sq (by simp)
theorem permGL_swap_mul_apply (g : GLv (Fin n) v) (i j) : (permGL _ (Equiv.swap a b) * g).val i j = g.val (Equiv.swap a b i) j := by
  rw [← permGL_swap_inv, permGL_inv_mul]
theorem conj_signedSwap_mem_iwahoriSubgroup {k : GLv (Fin n) v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (h : ∀ i j, j < i → ‖k.val (Equiv.swap a b i) (Equiv.swap a b j)‖ < 1) :
    (sg b * permGL _ (Equiv.swap a b)) * k * (sg b * permGL _ (Equiv.swap a b))⁻¹ ∈ AutomorphicRepresentationsGL.Iw v n := by
  have := mul_mem (mul_mem (sign_mem_iwahoriSubgroup (b := b)) (conj_perm_mem_iwahori _ hk h)) (inv_mem (sign_mem_iwahoriSubgroup (b := b)))
  rw [_root_.mul_inv_rev, permGL_swap_inv]; rw [permGL_swap_inv] at this; simpa only [mul_assoc] using this
theorem swap_lt_swap_or_eq (e : (b : ℕ) = a + 1) {i j : Fin n} (l : j < i) :
    Equiv.swap a b j < Equiv.swap a b i ∨ Equiv.swap a b i = a ∧ Equiv.swap a b j = b := by
  simp only [Equiv.swap_apply_def]; split_ifs <;> omega
def r1 (e : (b : ℕ) = a + 1) : R1 v (AutomorphicRepresentationsGL.Iw v n) :=
  have h : a ≠ b := by omega
  have xI : ∀ u : Fv F v, ‖u‖ ≤ 1 → X h u ∈ AutomorphicRepresentationsGL.Iw v n := fun u l => mem_I.2 ⟨X_K h l, fun i j l => by
    rw [X_val, one_apply_ne l.ne', if_neg (by omega)]; simp⟩
  { x := X h
    s := sg b * permGL _ (Equiv.swap a b)
    add := fun x y => Units.ext (transvection_mul_transvection_same _ _ h _ _).symm
    ct := cont_gl (fun i j => by simp only [X_val]; split_ifs <;> fun_prop) fun i j => by
      show Continuous fun u => (X h (-u)).val i j
      simp only [X_val]; split_ifs <;> fun_prop
    xI := xI
    sm := fun u l => conj_signedSwap_mem_iwahoriSubgroup (X_K h l.le) fun i j c => by
      rw [X_val, one_apply_ne (Equiv.injective _ |>.ne c.ne')]; split_ifs <;> simp [l]
    dec := fun j hj => by
      have l : ‖j.val a b / j.val a a‖ ≤ 1 := by simp [norm_diag_eq_one_of_mem_iwahori₂ hj, (mem_integralGLSubgroup.1 (I_le hj)).1 a b]
      have m := mul_mem hj (inv_mem (xI _ l))
      refine ⟨_, _, l, conj_signedSwap_mem_iwahoriSubgroup (I_le m) fun i k c => (swap_lt_swap_or_eq e c).elim ((mem_I.1 m).2 _ _) fun c => ?_, (inv_mul_cancel_right _ _).symm⟩
      have p : j.val a a ≠ 0 := norm_pos_iff.1 (by simp [norm_diag_eq_one_of_mem_iwahori₂ hj])
      rw [c.1, c.2, Units.val_mul]
      show ‖(j.val * transvection a b (-(j.val a b / j.val a a)) : Matrix _ _ _) a b‖ < 1
      rw [mul_transvection_apply_same, show j.val a b + -(j.val a b / j.val a a) * j.val a a = 0 by field_simp; simp]; simp
    ss := by
      have e : sg b * permGL _ (Equiv.swap a b) * (sg b * permGL _ (Equiv.swap a b)) = sg b * sg (v := v) a * 1 :=
        Units.ext (Matrix.ext fun i j => by
          rw [← mul_one (sg b * permGL _ (Equiv.swap a b) * (sg b * permGL _ (Equiv.swap a b)))]
          simp only [mul_assoc, sg, diagonal_mul_val_apply, permGL_swap_mul_apply, Equiv.swap_apply_self]
          by_cases x : i = a <;> by_cases y : i = b <;> simp_all [Equiv.swap_apply_of_ne_of_ne])
      rw [e, mul_one]; exact mul_mem sign_mem_iwahoriSubgroup sign_mem_iwahoriSubgroup
    un := fun u l => by
      have u0 : u ≠ 0 := norm_pos_iff.1 (by simp [l])
      let s : Fin n → (Fv F v)ˣ := fun i => if i = a then -(Units.mk0 u u0)⁻¹ else if i = b then -Units.mk0 u u0 else 1
      have hs : dg s ∈ AutomorphicRepresentationsGL.Iw v n := dg_mem_iwahori_of_norm_eq_one fun i => by simp only [s]; split_ifs <;> simp [l]
      refine ⟨dg s, hs, conj_signedSwap_mem_iwahoriSubgroup (I_le hs) fun i j c => by
        simp [diagonalGL_val, diagonal_apply_ne _ (Equiv.injective _ |>.ne c.ne')], ?_⟩
      rw [← mul_assoc, eq_mul_inv_iff_mul_eq, ← mul_one (_ * _ * _ * _), ← mul_one (X h (-u⁻¹) * _ * _)]
      refine Units.ext (Matrix.ext fun i j => ?_)
      simp only [mul_assoc, sg, diagonal_mul_val_apply, permGL_swap_mul_apply, X_mul, Equiv.swap_apply_self, Equiv.swap_apply_left, Equiv.swap_apply_right, s]
      by_cases x : i = a <;> by_cases y : i = b <;> simp_all [Equiv.swap_apply_of_ne_of_ne, h.symm] <;> field_simp <;> ring }
end SimpleTraceFormula.Iw
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Iw
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open LocalHarmonicAnalysis.CasselmanShalikaSymplectic (master)
variable {V X' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X'] [Module ℂ X']
  {π : Representation ℂ (GLv (Fin n) v) V} (hs : Smooth π) {μ ν : Fin n → ℤ}
theorem apply_translate_fixed_of_conj_mem_iwahori {g k : GLv (Fin n) v} {y : V} (hy : y ∈ fx π (AutomorphicRepresentationsGL.Iw v n)) (h : g⁻¹ * k * g ∈ AutomorphicRepresentationsGL.Iw v n) : π k (π g y) = π g y := by
  rw [← pi_mul, show k * g = g * (g⁻¹ * k * g) by group, pi_mul, hy _ h]
def Inj (g : GLv (Fin n) v) : Prop := ∀ y ∈ fx π (AutomorphicRepresentationsGL.Iw v n), ej hs I_cpt (π g y) = 0 → y = 0
theorem inj0 {g : GLv (Fin n) v} (h : ∀ k ∈ AutomorphicRepresentationsGL.Iw v n, g⁻¹ * k * g ∈ AutomorphicRepresentationsGL.Iw v n) : Inj hs g := fun y hy e => by
  rwa [ej_eq_self_of_mem_fx _ _ fun k hk => apply_translate_fixed_of_conj_mem_iwahori hy (h k hk), pi_eq_zero] at e
theorem perm_one : permGL (Fv F v) (1 : Equiv.Perm (Fin n)) = 1 := Units.ext rfl
theorem perm_mul (σ τ : Equiv.Perm (Fin n)) : permGL (Fv F v) (σ * τ) = permGL _ σ * permGL _ τ :=
  Units.ext (Matrix.ext fun i j => by rw [mul_permGL]; rfl)
theorem inj1 {d : Fin n → ℤ} (h01 : ∀ j, d j = 0 ∨ d j = 1) (ha : Antitone d) (τ : Equiv.Perm (Fin n)) :
    Inj hs (permGL _ τ * tG v d) := by
  let f : Equiv.Perm (Fin n) → Fin n → ℤ := fun τ i => (τ.symm i : ℤ) + n * d (τ.symm i)
  let m : Equiv.Perm (Fin n) → ℤ := fun τ => ∑ i : Fin n, (i : ℤ) * f τ i
  have wf : WellFounded fun τ' τ => m τ < m τ' := by
    have : IsTrans _ fun τ' τ => m τ < m τ' := ⟨fun _ _ _ a b => b.trans a⟩
    have : Std.Irrefl fun τ' τ => m τ < m τ' := ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction τ using wf.induction with | _ τ ih =>
  by_cases c : ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ f τ b < f τ a
  · obtain ⟨a, b, e, l⟩ := c
    have h : a ≠ b := by omega
    have ff : ∀ i, f (Equiv.swap a b * τ) i = f τ (Equiv.swap a b i) := fun i => rfl
    have ih := ih (Equiv.swap a b * τ) (by
      rw [← sub_pos, ← Finset.sum_sub_distrib, Fintype.sum_eq_add a b h fun x hx => by
        rw [ff, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, sub_self], ff, ff, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [show (b : ℤ) = a + 1 by omega]; linarith)
    have l' : f (Equiv.swap a b * τ) a < f (Equiv.swap a b * τ) b := by simpa [ff] using l
    have eτ : τ = Equiv.swap a b * (Equiv.swap a b * τ) := by simp
    generalize Equiv.swap a b * τ = σ at *
    refine fun y hy z => ih y hy ((r1 e).inj hs I_cpt (ej_mem_fx _ _ _) ?_)
    rw [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.R1.step]
    · show ej _ _ (π (sg b * _) _) = 0
      rw [pi_mul, ej_apply_translate _ _ sign_mem_iwahoriSubgroup, ← pi_mul, ← mul_assoc, ← perm_mul, ← eτ, z]
    · refine fun u hu => apply_translate_fixed_of_conj_mem_iwahori hy (cj _ _ (X_det h u) fun i j => ?_)
      by_cases x : i = j
      · exact .inr ⟨0, (zpow_zero (qv v)).symm ▸ (mem_integralGLSubgroup.1 (X_K h hu)).1 _ _, by simp [x]⟩
      by_cases w : a = σ i ∧ b = σ j
      · refine .inr ⟨0, (zpow_zero (qv v)).symm ▸ (mem_integralGLSubgroup.1 (X_K h hu)).1 _ _, ?_⟩
        simp only [f, w.1, w.2, Equiv.symm_apply_apply] at l'
        rcases h01 i with p | p <;> rcases h01 j with r | r <;> simp only [p, r] at l' ⊢ <;> split_ifs <;> omega
      · exact .inl (by show (X h u).val _ _ = 0; rw [X_val, if_neg w, one_apply_ne (σ.injective.ne x), add_zero])
  · have mo : Monotone (f τ) := by
      cases n with
      | zero => exact fun a => a.elim0
      | succ n => exact Fin.monotone_iff_le_succ.2 fun i => not_lt.1 fun l => c ⟨_, _, by simp, l⟩
    refine inj0 hs fun k hk => cj _ _ (norm_det_integralGLSubgroup (I_le hk)) fun a b => .inr ⟨_, I_bd hk _ _, ?_⟩
    have m1 := @mo (τ a) (τ b)
    have m2 := @mo (τ b) (τ a)
    have a1 := @ha b a
    simp only [f, Equiv.symm_apply_apply] at m1 m2
    rcases h01 a with p | p <;> rcases h01 b with r | r <;> simp only [p, r] at m1 m2 a1 ⊢ <;> split_ifs <;> omega
theorem cj1 (d : Fin n → ℤ) {k : GLv (Fin n) v} (h0 : ‖k.val.det‖ = 1)
    (h : ∀ a b, k.val a b = 0 ∨ ∃ m : ℤ, ‖k.val a b‖ ≤ qv v ^ m ∧ d a - d b + m ≤ if b < a then -1 else 0) :
    (tG v d)⁻¹ * k * tG v d ∈ AutomorphicRepresentationsGL.Iw v n := by simpa only [perm_one, one_mul] using cj 1 d h0 h
theorem low (h : Antitone μ) {l} (a : l ∈ AutomorphicRepresentationsGL.Iw v n) (b : l ∈ weightParabolicGL v (-mu n)) : (tG v μ)⁻¹ * l * tG v μ ∈ AutomorphicRepresentationsGL.Iw v n :=
  cj1 _ (norm_det_integralGLSubgroup (I_le a)) fun i j => (lt_or_ge i j).imp (fun e => b i j (by simpa [mu] using e))
    fun e => ⟨_, I_bd a i j, by linarith [h e]⟩
theorem upp (h : Antitone μ) {u} (b : u ∈ NN v n) (a : u ∈ AutomorphicRepresentationsGL.Iw v n) : tG v μ * u * (tG v μ)⁻¹ ∈ AutomorphicRepresentationsGL.Iw v n := by
  have := cj1 (-μ) (norm_det_integralGLSubgroup (I_le a)) fun i j => (lt_or_ge j i).imp (fun e => by rw [mem_N.1 b i j e.le, one_apply_ne e.ne'])
    fun e => ⟨_, I_bd a i j, by simp only [Pi.neg_apply]; linarith [h e]⟩
  rwa [tG_map_neg, inv_inv] at this
theorem iwahoriProjection_apply_of_conj_mem {g t : GLv (Fin n) v} (h : t * g * t⁻¹ ∈ AutomorphicRepresentationsGL.Iw v n) (z : V) :
    ej hs I_cpt (π t (π g z)) = ej hs I_cpt (π t z) := by
  rw [← ej_apply_translate hs I_cpt h (π t z), ← pi_mul, ← pi_mul, inv_mul_cancel_right]
theorem ee (h : Antitone μ) (h' : Antitone ν) {y : V} (hy : y ∈ fx π (AutomorphicRepresentationsGL.Iw v n)) :
    ej hs I_cpt (π (tG v μ) (ej hs I_cpt (π (tG v ν) y))) = ej hs I_cpt (π (tG v (μ + ν)) y) := by
  rw [tG_map_add, pi_mul]
  refine master hs I_cpt (ej hs I_cpt ∘ₗ π (tG v μ)) _ fun j hj => ?_
  obtain ⟨u, a, b, l, c, d, rfl⟩ := fact hj
  rw [pi_mul, apply_translate_fixed_of_conj_mem_iwahori hy (low h' c d)]; exact iwahoriProjection_apply_of_conj_mem hs (upp h a b) _
theorem injective_torus_of_antitone (h : Antitone μ) : Inj hs (tG v μ) := by
  obtain ⟨c, hc⟩ := (Set.finite_range μ).bddBelow
  obtain ⟨B, hB⟩ := (Set.finite_range μ).bddAbove
  have : ∀ (N : ℕ) (μ : Fin n → ℤ), Antitone μ → (∀ i, c ≤ μ i) → (∀ i, μ i ≤ c + N) → Inj hs (tG v μ) := fun N => by
    induction N with
    | zero =>
      exact fun μ _ a b => inj0 hs fun k hk => cj1 _ (norm_det_integralGLSubgroup (I_le hk)) fun i j =>
        .inr ⟨_, I_bd hk i j, by have := a j; have := b i; omega⟩
    | succ N ih =>
      intro μ h a b y hy e
      let d : Fin n → ℤ := fun i => if μ i = c + N + 1 then 1 else 0
      have d1 : Antitone d := fun i j l => by have := h l; have := b i; simp only [d]; split_ifs <;> omega
      have d2 : Antitone (μ - d) := fun i j l => by
        have := h l; have := b j; have := b i; simp only [d, Pi.sub_apply]; split_ifs <;> omega
      rw [← sub_add_cancel μ d, ← ee hs d2 d1 hy] at e
      have := inj1 hs (fun j => by simp only [d]; split_ifs <;> simp) d1 1
      rw [perm_one, one_mul] at this
      exact this y hy (ih _ d2 (fun i => by have := a i; simp only [d, Pi.sub_apply]; split_ifs <;> omega)
        (fun i => by have := b i; simp only [d, Pi.sub_apply]; split_ifs <;> omega) _ (ej_mem_fx _ _ _) e)
  exact this (B - c).toNat μ h (fun i => hc ⟨i, rfl⟩) fun i => by have := hB ⟨i, rfl⟩; omega
def IwahoriHeckeOperator₃ (μ : Fin n → ℤ) : Module.End ℂ (fx π (AutomorphicRepresentationsGL.Iw v n)) :=
  (ej hs I_cpt ∘ₗ π (tG v μ) ∘ₗ (fx π _).subtype).codRestrict _ fun _ => ej_mem_fx hs I_cpt _
theorem iwahoriHeckeOperator_add (h : Antitone μ) (h' : Antitone ν) : IwahoriHeckeOperator₃ hs (μ + ν) = IwahoriHeckeOperator₃ hs μ * IwahoriHeckeOperator₃ hs ν :=
  LinearMap.ext fun y => Subtype.ext (ee hs h h' y.2).symm
theorem UU_injective_of_antitone (h : Antitone μ) : Function.Injective (IwahoriHeckeOperator₃ hs μ) := (injective_iff_map_eq_zero _).2 fun y e =>
  Subtype.ext (injective_torus_of_antitone hs h y.1 y.2 (congrArg Subtype.val e))
theorem dgT {s : Fin n → (Fv F v)ˣ} (h : dg s ∈ AutomorphicRepresentationsGL.Iw v n) (μ) : tG v μ * dg s * (tG v μ)⁻¹ ∈ AutomorphicRepresentationsGL.Iw v n := by
  rwa [tG_commute_of_mem_levGL (mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ fun e' => e (by rw [e'])), mul_inv_cancel_right]
theorem deep (y : V) : ∃ m : ℕ, ∀ ν : Fin n → ℤ, (∀ i j, i < j → ν j + m ≤ ν i) → ∀ μ, Antitone μ →
    ej hs I_cpt (π (tG v μ) (ej hs I_cpt (π (tG v ν) y))) = ej hs I_cpt (π (tG v μ) (π (tG v ν) y)) := by
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (smooth_iff.1 hs y)
  refine ⟨m + 1, fun ν hν μ hμ => master hs I_cpt (ej hs I_cpt ∘ₗ π (tG v μ)) _ fun j hj => ?_⟩
  obtain ⟨u, a, b, l, c, d, rfl⟩ := fact hj
  rw [pi_mul]; refine (iwahoriProjection_apply_of_conj_mem hs (upp hμ a b) _).trans ?_
  have p : ∀ i, l.val i i ≠ 0 := fun i => norm_pos_iff.1 (by simp [norm_diag_eq_one_of_mem_iwahori₂ c])
  let s : Fin n → (Fv F v)ˣ := fun i => (Units.mk0 _ (p i))⁻¹
  have zI : dg s ∈ AutomorphicRepresentationsGL.Iw v n := dg_mem_iwahori_of_norm_eq_one fun i => by simp [s, norm_diag_eq_one_of_mem_iwahori₂ c]
  have h2 : (tG v ν)⁻¹ * (dg s * l) * tG v ν ∈ PrincipalCongruenceSubgroupGL v _ (m + 1) := by
    have := cong_up (μ := -mu n) (ν := -ν) (m + 1) (cong_zero.2 (mem_integralGLSubgroup.1 (I_le (mul_mem zI c))).1) (fun i j e => by
      rw [diagonal_mul_val_apply]
      rcases (show i ≤ j by simpa [mu] using e).eq_or_lt with rfl | e
      · simp [s, p]
      · rw [d i j (by simpa [mu] using e), one_apply_ne e.ne, mul_zero])
      fun i j e _ => by have := hν j i (by simpa [mu] using e); simp only [Pi.neg_apply]; omega
    rw [zero_add, ← uniformizerTorus_conj_val, tG_map_neg, inv_inv] at this
    exact (mem_principalCongruenceSubgroupGL_pos m.succ_pos).2 this
  have h3 : π (dg s * l) (π (tG v ν) y) = π (tG v ν) y := by
    rw [← pi_mul, show dg s * l * tG v ν = tG v ν * ((tG v ν)⁻¹ * (dg s * l) * tG v ν) by group, pi_mul,
      hm _ (principalCongruenceSubgroupGL_anti m.le_succ h2)]
  rw [← iwahoriProjection_apply_of_conj_mem hs (dgT zI μ), ← pi_mul (dg s), h3]; rfl
theorem dom (μ : Fin n → ℤ) (m : ℤ) : ∀ᶠ k : ℕ in atTop, ∀ i j, i < j → (k • mu n + μ) j + m ≤ (k • mu n + μ) i :=
  eventually_all.2 fun i => eventually_all.2 fun j => (eventually_ge_atTop (μ j - μ i + m).toNat).mono fun k l e => by
    have : (i : ℤ) + 1 ≤ j := by omega
    have : μ j - μ i + m ≤ k := by omega
    show k • (-(j : ℤ)) + μ j + m ≤ k • (-(i : ℤ)) + μ i
    simp only [nsmul_eq_mul]; nlinarith
theorem eventually_antitone_smul_add (μ : Fin n → ℤ) : ∀ᶠ k : ℕ in atTop, Antitone (k • mu n + μ) := (dom μ 0).mono fun k h i j l =>
  l.eq_or_lt.elim (fun e => e ▸ le_rfl) fun e => by simpa using h i j e
theorem frob (l : fx π (AutomorphicRepresentationsGL.Iw v n) →ₗ[ℂ] ℂ) (c : (Fin n → ℤ) → ℂ) (c1 : ∀ μ ν, c (μ + ν) = c μ * c ν) (c0 : ∀ μ, c μ ≠ 0)
    (hl : ∀ μ, Antitone μ → ∀ y, l (IwahoriHeckeOperator₃ hs μ y) = c μ * l y) :
    ∃ L : V →ₗ[ℂ] ℂ, (∀ y : fx π (AutomorphicRepresentationsGL.Iw v n), L y = l y) ∧ (∀ u ∈ NN v n, ∀ z, L (π u z) = L z) ∧
      (∀ μ z, L (π (tG v μ) z) = c μ * L z) ∧ ∀ s, dg s ∈ AutomorphicRepresentationsGL.Iw v n → ∀ z, L (π (dg s) z) = L z := by
  replace hl : ∀ μ, Antitone μ → ∀ y : fx π (AutomorphicRepresentationsGL.Iw v n), l ⟨_, ej_mem_fx hs I_cpt (π (tG v μ) y)⟩ = c μ * l y := hl
  obtain ⟨E, hE⟩ : ∃ E : V →ₗ[ℂ] ℂ, ∀ z, E z = l ⟨_, ej_mem_fx hs I_cpt z⟩ :=
    ⟨l ∘ₗ LinearMap.codRestrict _ (ej hs I_cpt) (ej_mem_fx hs I_cpt), fun _ => rfl⟩
  have Ec : ∀ z z', ej hs I_cpt z = ej hs I_cpt z' → E z = E z' := fun z z' e => by simp only [hE, e]
  have G : ∀ y, ∃ x, ∀ μ, ∀ᶠ k : ℕ in atTop, E (π (tG v (k • mu n + μ)) y) = c (k • mu n + μ) * x := fun y => by
    obtain ⟨m, hm⟩ := deep hs y
    obtain ⟨k, hk⟩ := (dom (n := n) 0 m).exists
    generalize k • mu n + 0 = ν at hk
    refine ⟨(c ν)⁻¹ * E (π (tG v ν) y), fun μ => (eventually_antitone_smul_add (μ - ν)).mono fun k h => ?_⟩
    rw [show k • mu n + μ = k • mu n + (μ - ν) + ν by abel, tG_map_add, pi_mul, ← Ec _ _ (hm ν hk _ h), hE,
      hl _ h ⟨_, ej_mem_fx hs I_cpt _⟩, ← hE, c1 _ ν, mul_assoc, mul_inv_cancel_left₀ (c0 _)]
  choose f hf using G
  have U : ∀ y x, (∀ᶠ k : ℕ in atTop, E (π (tG v (k • mu n + 0)) y) = c (k • mu n + 0) * x) → f y = x := fun y x h =>
    let ⟨k, a, b⟩ := ((hf y 0).and h).exists; mul_left_cancel₀ (c0 _) (a.symm.trans b)
  refine ⟨⟨⟨f, fun x y => U _ _ (((hf x 0).and (hf y 0)).mono fun k h => by rw [map_add, map_add, h.1, h.2, mul_add])⟩,
    fun a x => U _ _ ((hf x 0).mono fun k h => by rw [map_smul, map_smul, h]; simp [mul_left_comm])⟩,
    fun y => U _ _ ((eventually_antitone_smul_add 0).mono fun k h => by rw [hE, hl _ h]), fun u hu z => U _ _ ?_,
    fun μ z => U _ _ ((hf z μ).mono fun k h => by
      rw [add_zero, ← pi_mul, ← tG_map_add, h, c1, mul_assoc]; rfl),
    fun d h z => U _ _ ((hf z 0).mono fun k e => (Ec _ _ (iwahoriProjection_apply_of_conj_mem hs (dgT h _) z)).trans e)⟩
  obtain ⟨B, hB⟩ := (Set.finite_range fun x : Fin n × Fin n => ‖u.val x.1 x.2‖).bddAbove
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (one_lt_residueCard₇ v)
  refine ((hf z 0).and (dom (n := n) 0 m)).mono fun k e => (Ec _ _ (iwahoriProjection_apply_of_conj_mem hs ?_ z)).trans e.1
  have := cj1 (-(k • mu n + 0)) (k := u) (by
    rw [(ut.1 (rad_le_par hu)).det]; simp [fun a => mem_N.1 hu a a le_rfl]) fun i j => by
    rcases lt_trichotomy j i with x | rfl | x
    · exact .inl (by rw [mem_N.1 hu i j x.le, one_apply_ne x.ne'])
    · exact .inr ⟨0, by simp [mem_N.1 hu j j le_rfl], by simp⟩
    · exact .inr ⟨m, by simpa using (hB ⟨(i, j), rfl⟩).trans hm.le, by
        have := e.2 i j x; rw [if_neg x.not_gt]; simp only [Pi.neg_apply]; omega⟩
  rwa [tG_map_neg, inv_inv] at this
theorem npow (k : ℤ) (w : ℂ) : (‖(unif v ^ k).val‖ : ℂ) ^ w = ((qv v : ℂ) ^ (-w)) ^ k := by
  rw [norm_unif_zpow, LA.zpow_cpow, ← Complex.cpow_int_mul, ← Complex.cpow_int_mul]; congr 1; push_cast; ring
theorem borel₂ {ρ : Rp (GLv (Fin n) v)} (hs : Smooth ρ.π) (l : fx ρ.π (AutomorphicRepresentationsGL.Iw v n) →ₗ[ℂ] ℂ) (l0 : l ≠ 0) (w : Fin n → ℂ)
    (hl : ∀ μ, Antitone μ → ∀ y, l (IwahoriHeckeOperator₃ hs μ y) = (∏ a, ((qv v : ℂ) ^ (-w a)) ^ μ a) * l y) : Lc.HasBorelExponent ρ w := by
  have q0 : ∀ a, (qv v : ℂ) ^ (-w a) ≠ 0 := fun a => by simp [residueCard_ne_zero₄]
  obtain ⟨L, a, b, c, d⟩ := frob hs l _ (fun μ ν => by simp [zpow_add₀ (q0 _), Finset.prod_mul_distrib])
    (fun μ => Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (q0 a)) hl
  refine ⟨L, fun e => l0 (LinearMap.ext fun y => by rw [← a y, e]; rfl), fun p hp y => ?_⟩
  obtain ⟨u, μ, s, x1, x2, e, x3⟩ := LocalHarmonicAnalysis.Sph.Up.dec hp
  simp only [x3, norm_mul, diagonal_mem_integralGL_iff.1 x2 _, mul_one, npow]
  rw [e, pi_mul, pi_mul, b u (mem_N.2 x1), show tμ n v μ = tG v μ from Units.ext rfl]
  exact (c μ (ρ.π (dg s) y)).trans (by rw [d s (dg_mem_iwahori_of_norm_eq_one (diagonal_mem_integralGL_iff.1 x2))])
end SimpleTraceFormula.Iw
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Iw
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open MeasureTheory
open scoped Classical
variable {a : Fin n → ℤ} {R : Finset (GLv (Fin n) v)}
def TorusConjugateIntegralSubgroup (v : Pl F) (a : Fin n → ℤ) : Subgroup (GLv (Fin n) v) := (IntegralGLSubgroup v (Fin n)).comap (MulAut.conj (tG v a)⁻¹).toMonoidHom
theorem mem_H {g : GLv (Fin n) v} : g ∈ TorusConjugateIntegralSubgroup v a ↔ (tG v a)⁻¹ * g * tG v a ∈ IntegralGLSubgroup v (Fin n) := by simp [TorusConjugateIntegralSubgroup]
theorem H_open : IsOpen (TorusConjugateIntegralSubgroup v a : Set (GLv (Fin n) v)) :=
  integralGLSubgroup_open.preimage (f := fun g => (tG v a)⁻¹ * g * (tG v a)⁻¹⁻¹) (by fun_prop)
def Reps (a : Fin n → ℤ) (R : Finset (GLv (Fin n) v)) : Prop :=
  (∀ r ∈ R, r ∈ NN v n ⊓ IntegralGLSubgroup v (Fin n)) ∧ ∀ u ∈ NN v n ⊓ IntegralGLSubgroup v (Fin n), ∃! r, r ∈ R ∧ r⁻¹ * u ∈ TorusConjugateIntegralSubgroup v a
theorem ex_reps (a : Fin n → ℤ) : ∃ R : Finset (GLv (Fin n) v), Reps a R := by
  have := Subgroup.quotient_finite_of_isOpen ((TorusConjugateIntegralSubgroup v a).subgroupOf (IntegralGLSubgroup v (Fin n))) (H_open.preimage continuous_subtype_val)
  exact SteinbergAndConvergenceLemmas.reps fun e => (Subgroup.finiteIndex_of_finite_quotient
    (H := (TorusConjugateIntegralSubgroup v a).subgroupOf (IntegralGLSubgroup v (Fin n)))).1 (Subgroup.relIndex_eq_zero_of_le_right inf_le_right e)
theorem N_I {u : GLv (Fin n) v} (h : u ∈ NN v n ⊓ IntegralGLSubgroup v (Fin n)) : u ∈ AutomorphicRepresentationsGL.Iw v n := mem_I.2 (IsIwahoriElement₂.p (rad_le_par h.1) h.2)
theorem tN {u : GLv (Fin n) v} (h : u ∈ NN v n) (a) : (tG v a)⁻¹ * u * tG v a ∈ NN v n := by
  simpa using par_norm (inv_mem (tG_mem_levGL (μ := a)).1) h
theorem unipotent_mem_integral_of_antitone (ha : Antitone a) {u : GLv (Fin n) v} (h : u ∈ NN v n) (h' : u ∈ TorusConjugateIntegralSubgroup v a) : u ∈ IntegralGLSubgroup v (Fin n) := by
  simpa [mul_assoc] using I_le (upp ha (tN h a) (N_I ⟨tN h a, mem_H.1 h'⟩))
theorem cnt' {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {N P K H : Subgroup G} {R : Finset G} (cl : IsClosed ((N ⊓ P : Subgroup G) : Set G)) (μ : Measure (N ⊓ P : Subgroup G))
    [μ.IsHaarMeasure] (o : IsOpen (K : Set G)) (cp : IsCompact (K : Set G)) (o' : IsOpen (H : Set G))
    (h1 : ∀ r ∈ R, r ∈ N ⊓ K) (h2 : ∀ u ∈ N ⊓ K, ∃! r, r ∈ R ∧ r⁻¹ * u ∈ H) (nh : ∀ u ∈ N, u ∈ H → u ∈ K) {c : NNReal}
    (b : μ (Subtype.val ⁻¹' H) = c • μ (Subtype.val ⁻¹' K)) :
    ((R.filter fun r => ∃ x ∈ N ⊓ K, x ∈ P ∧ x⁻¹ * r ∈ H).card : ℝ) * c = 1 := by
  set R' := R.filter fun r => ∃ x ∈ N ⊓ K, x ∈ P ∧ x⁻¹ * r ∈ H
  have u : (Subtype.val ⁻¹' K : Set (N ⊓ P : Subgroup G)) = ⋃ r ∈ R', {x | r⁻¹ * x.1 ∈ H} := by
    ext x; simp only [Set.mem_iUnion, R', Finset.mem_filter]
    refine ⟨fun k => ?_, fun ⟨r, ⟨r1, _⟩, k⟩ => ?_⟩
    · obtain ⟨r, ⟨r1, r2⟩, -⟩ := h2 x ⟨x.2.1, k⟩
      exact ⟨r, ⟨r1, x, ⟨x.2.1, k⟩, x.2.2, by simpa using inv_mem r2⟩, r2⟩
    · simpa using mul_mem (h1 r r1).2 (nh _ (mul_mem (inv_mem (h1 r r1).1) x.2.1) k)
  have op : ∀ r : G, IsOpen {x : (N ⊓ P : Subgroup G) | r⁻¹ * x.1 ∈ H} := fun r => o'.preimage (by fun_prop)
  have k := congrArg μ u
  rw [measure_biUnion_finset (fun r r1 s s1 e => Set.disjoint_left.2 fun (x : (N ⊓ P : Subgroup G)) x1 x2 => e ((h2 x ⟨x.2.1, u.ge
      (Set.mem_biUnion r1 x1)⟩).unique ⟨(Finset.mem_filter.1 r1).1, x1⟩ ⟨(Finset.mem_filter.1 s1).1, x2⟩))
    fun r _ => (op r).measurableSet, Finset.sum_congr rfl (g := fun _ => c • μ (Subtype.val ⁻¹' K))
    fun r hr => by
      obtain ⟨-, x, x1, x2, x3⟩ := Finset.mem_filter.1 hr
      rw [← b, ← measure_preimage_mul _ (⟨x, x1.1, x2⟩ : (N ⊓ P : Subgroup G))]
      congr 1; ext y
      show r⁻¹ * (x * y.1) ∈ H ↔ y.1 ∈ H
      rw [← mul_assoc, mul_mem_cancel_left (by simpa using inv_mem x3)], Finset.sum_const] at k
  have p : μ (Subtype.val ⁻¹' K) ≠ 0 := (o.preimage continuous_subtype_val).measure_ne_zero _ ⟨1, one_mem K⟩
  have f : μ (Subtype.val ⁻¹' K) ≠ ⊤ := (cl.isClosedEmbedding_subtypeVal.isCompact_preimage cp).measure_lt_top.ne
  have k := congrArg ENNReal.toReal k
  simp only [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast,
    ← mul_assoc] at k
  exact (right_eq_mul₀ (ENNReal.toReal_ne_zero.2 ⟨p, f⟩)).1 k
theorem cnt (ha : Antitone a) (h : Reps a R) (l : Fin n → ℤ) :
    ((R.filter fun r => ∃ x ∈ NN v n ⊓ IntegralGLSubgroup v (Fin n), x ∈ weightParabolicGL v l ∧ x⁻¹ * r ∈ TorusConjugateIntegralSubgroup v a).card : ℝ) =
      qv v ^ (SS' 0 (mu n) l a) := by
  obtain ⟨c, e, b⟩ := (gt_gl (v := v)).mod_t (mu n) l a
  rw [show (glD v (Fin n)).t a = tG v a from (glD v _).φ_t trivial] at b
  have cl : IsClosed ((NN v n ⊓ weightParabolicGL v l : Subgroup _) : Set (GLv (Fin n) v)) :=
    ((glD v (Fin n)).U_closed (mu n)).inter ((glD v _).P_closed l)
  have := locallyCompactSpace_closed_subgroup cl
  have mK : MeasurableSet (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)) := integralGLSubgroup_open.measurableSet
  have b := congrArg (· (IntegralGLSubgroup v (Fin n))) b
  have m : Measurable fun y => (tG v a)⁻¹ * y * tG v a := by fun_prop
  simp only [hm] at b
  rw [Measure.map_apply m mK, Measure.smul_apply, Measure.map_apply measurable_subtype_coe (m mK),
    Measure.map_apply measurable_subtype_coe mK, show (fun y => (tG v a)⁻¹ * y * tG v a) ⁻¹' (IntegralGLSubgroup v (Fin n)) = TorusConjugateIntegralSubgroup v a from
      Set.ext fun _ => mem_H.symm] at b
  have := cnt' cl (haarAny _) integralGLSubgroup_open integralGLSubgroup_compact H_open h.1 h.2 (fun _ => unipotent_mem_integral_of_antitone ha) b
  rwa [e, Real.rpow_neg (residueCard_pos₃ v).le, Real.rpow_intCast, mul_inv_eq_one₀ (zpow_pos (residueCard_pos₃ v) _).ne'] at this
theorem doubleCosetIndicator_eq_sum_reps (ha : Antitone a) (h : Reps a R) (g : GLv (Fin n) v) :
    doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) (tG v a) g = ∑ r ∈ R, if (r * tG v a)⁻¹ * g ∈ AutomorphicRepresentationsGL.Iw v n then 1 else 0 := by
  unfold doubleCosetIndicator₄; split_ifs with e
  · obtain ⟨x, hx, y, hy, rfl⟩ := e
    obtain ⟨u, u1, u2, l, l1, l2, rfl⟩ := fact hx
    obtain ⟨r, ⟨r1, r2⟩, r3⟩ := h.2 u ⟨u1, I_le u2⟩
    have k : ∀ s, (s * tG v a)⁻¹ * (u * l * tG v a * y) ∈ AutomorphicRepresentationsGL.Iw v n ↔ (tG v a)⁻¹ * (s⁻¹ * u) * tG v a ∈ AutomorphicRepresentationsGL.Iw v n := fun s => by
      rw [← mul_mem_cancel_right (y := (tG v a)⁻¹ * (s⁻¹ * u) * tG v a) (mul_mem (low ha l1 l2) hy)]
      exact iff_of_eq (congrArg _ (by group))
    rw [Finset.sum_eq_single_of_mem r r1 fun s s1 e => if_neg fun z => e (r3 s ⟨s1, mem_H.2 (I_le ((k s).1 z))⟩),
      if_pos ((k r).2 (N_I ⟨tN (mul_mem (inv_mem (h.1 r r1).1) u1) a, mem_H.1 r2⟩))]
  · exact (Finset.sum_eq_zero fun r hr => if_neg fun z => e ⟨r, N_I (h.1 r hr), _, z, by group⟩).symm
theorem doubleCoset_locConstCompact_of_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {K : Subgroup G}
    (o : IsOpen (K : Set G)) (c : IsCompact (K : Set G)) (t : G) : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ K t) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro
    ((c.prod c).image (f := fun p => p.1 * t * p.2) (by fun_prop)) fun x hx =>
      if_neg fun ⟨a, b, c, d, e⟩ => hx ⟨(a, c), ⟨b, d⟩, e.symm⟩⟩
  have : ∀ᶠ y in nhds x, x⁻¹ * y ∈ K :=
    (o.preimage (f := fun y => x⁻¹ * y) (by fun_prop)).mem_nhds (by simp [K.one_mem])
  refine this.mono fun y hy => if_congr ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, _, mul_mem d (inv_mem hy), ?_⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨a, b, _, mul_mem d hy, ?_⟩⟩ rfl rfl
  all_goals rw [← mul_assoc, ← e]; group
theorem locallyConstantCompactSupport_iwahoriDoubleCoset (t : GLv (Fin n) v) : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) t) := doubleCoset_locConstCompact_of_open I_open I_cpt t
theorem localGL_locallyProfinite : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GLv (Fin n) v) := fun _ hU =>
  let ⟨m, h⟩ := exists_principalCongruenceSubgroupGL hU; ⟨_, principalCongruenceSubgroupGL_open m, principalCongruenceSubgroupGL_compact m, h⟩
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
  {ρ : Rp (GLv (Fin n) v)} (O : SmoothOperatorCalculus) (hs : Smooth ρ.π)
include O hs
theorem op_mem (t x) : opR μ ρ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) t) x ∈ fx ρ.π (AutomorphicRepresentationsGL.Iw v n) := fun k hk => by
  have := (((O _ μ localGL_locallyProfinite).2 ρ hs).2.2.2.1 _ k (locallyConstantCompactSupport_iwahoriDoubleCoset t)).1
  rw [show (fun x => doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) t (k⁻¹ * x)) = doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) t from funext fun x => if_congr
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨_, mul_mem hk b, c, d, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; group⟩,
     fun ⟨a, b, c, d, e⟩ => ⟨_, mul_mem (inv_mem hk) b, c, d, by rw [e]; group⟩⟩ rfl rfl] at this
  exact (LinearMap.congr_fun this x).symm
theorem op_val (ha : Antitone a) (h : Reps a R) {y} (hy : y ∈ fx ρ.π (AutomorphicRepresentationsGL.Iw v n)) :
    opR μ ρ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) (tG v a)) y = (μ.real (AutomorphicRepresentationsGL.Iw v n) : ℂ) • ∑ r ∈ R, ρ.π (r * tG v a) y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  have ms : ∀ g : GLv (Fin n) v, MeasurableSet ((g⁻¹ * ·) ⁻¹' (AutomorphicRepresentationsGL.Iw v n : Set _)) := fun g =>
    (I_open.preimage (by fun_prop)).measurableSet
  rw [map_sub, sub_eq_zero, ((O _ μ localGL_locallyProfinite).2 ρ hs).1 _ (locallyConstantCompactSupport_iwahoriDoubleCoset _) l y, map_smul, map_sum, Finset.smul_sum]
  have : ∀ g, doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) (tG v a) g * l (ρ.π g y) = ∑ r ∈ R, Set.indicator (((r * tG v a)⁻¹ * ·) ⁻¹' (AutomorphicRepresentationsGL.Iw v n : Set _))
      (fun _ => l (ρ.π (r * tG v a) y)) g := fun g => by
    rw [doubleCosetIndicator_eq_sum_reps ha h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with e
    · rw [Set.indicator_of_mem (by exact e), one_mul, ← mul_inv_cancel_left (r * tG v a) g, pi_mul, hy _ e]
    · rw [Set.indicator_of_notMem (by exact e), zero_mul]
  simp only [this]
  rw [integral_finset_sum _ fun r _ => (integrable_indicator_iff (ms _)).2 (integrableOn_const (by
    rw [measure_preimage_mul]; exact I_cpt.measure_lt_top.ne))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_indicator_const _ (ms _), Measure.real, measure_preimage_mul]; rfl
theorem trace_doubleCoset_eq_trace_iwahoriHeckeOperator [FiniteDimensional ℂ (fx ρ.π (AutomorphicRepresentationsGL.Iw v n))] (ha : Antitone a) :
    trR μ ρ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) (tG v a)) = μ.real (AutomorphicRepresentationsGL.Iw v n) * (qv v : ℂ) ^ SS' 0 (mu n) (mu n) a * LinearMap.trace ℂ _ (IwahoriHeckeOperator₃ hs a) := by
  obtain ⟨R, h⟩ := ex_reps (v := v) a
  have c := cnt ha h (mu n)
  rw [Finset.filter_true_of_mem fun r hr => ⟨r, h.1 r hr, rad_le_par (h.1 r hr).1, by simp⟩] at c
  rw [trR, ftr_eq_trace_restrict _ _ (op_mem μ O hs _), ← smul_eq_mul, ← map_smul]
  refine congrArg _ (LinearMap.ext fun y => Subtype.ext ?_)
  show opR μ ρ _ y.1 = _ • ej hs I_cpt (ρ.π (tG v a) y.1)
  rw [← ej_eq_self_of_mem_fx hs I_cpt (op_mem μ O hs _ y.1), op_val μ O hs ha h y.2, map_smul, map_sum,
    Finset.sum_congr rfl fun r hr => by rw [pi_mul, ej_apply_translate _ _ (N_I (h.1 r hr))], Finset.sum_const, mul_smul,
    ← Nat.cast_smul_eq_nsmul ℂ, ← Complex.ofReal_zpow, ← c, Complex.ofReal_natCast]
end SimpleTraceFormula.Iw
end
end
