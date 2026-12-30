import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Bernstein.DoubleCosets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Bernstein.IwahoriDecompositionFactor
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.Bern
open ArtinSoluble ArtinSoluble.L IwahoriModuleEnd Equiv
variable {N : ℕ}

section
variable {F : Type} [Field F] (ϖ : Fˣ) (σ τ : Perm (Fin N)) (e f : Fin N → ℤ) (g : GL (Fin N) F) (i j : Fin N)

def mm : Matrix (Fin N) (Fin N) F := .of fun i j => if i = σ j then (ϖ : F) ^ e j else 0

theorem monomialMatrix_mul₂ : mm ϖ σ e * mm ϖ τ f = mm ϖ (σ * τ) fun i => e (τ i) + f i := by
  ext; simp [mm, Matrix.mul_apply, zpow_add₀ ϖ.ne_zero]

def mo : GL (Fin N) F := ⟨mm ϖ σ e, mm ϖ σ.symm fun i => -e (σ.symm i),
  by rw [monomialMatrix_mul₂]; ext; simp [mm, Matrix.one_apply], by rw [monomialMatrix_mul₂]; ext; simp [mm, Matrix.one_apply]⟩

theorem monomialGL_apply : mo ϖ σ e i j = if i = σ j then (ϖ : F) ^ e j else 0 := rfl
theorem monomialGL_mul : mo ϖ σ e * mo ϖ τ f = mo ϖ (σ * τ) fun i => e (τ i) + f i := Units.ext (monomialMatrix_mul₂ ..)
theorem monomialGL_inv : (mo ϖ σ e)⁻¹ = mo ϖ σ.symm fun i => -e (σ.symm i) := Units.ext rfl
theorem monomialGL_one : mo (N := N) ϖ 1 0 = 1 := by ext; simp [monomialGL_apply, Matrix.one_apply]
theorem mo_mul_apply : (mo ϖ σ e * g) i j = (ϖ : F) ^ e (σ.symm i) * g (σ.symm i) j := by
  simp [Matrix.mul_apply, monomialGL_apply, ← σ.symm_apply_eq]
theorem mul_mo_apply : (g * mo ϖ σ e) i j = g i (σ j) * (ϖ : F) ^ e j := by simp [Matrix.mul_apply, monomialGL_apply]

theorem exists_transvection_mul_apply (n : i ≠ j) (a : F) : ∃ t : GL (Fin N) F, t.det = 1 ∧ ∀ g u v, (t * g) u v = if u = i then g i v + a * g j v else g u v := by
  refine ⟨.mkOfDetNeZero (Matrix.transvection i j a) (by simp [n]), Units.ext (Matrix.det_transvection_of_ne _ _ n _), fun g u v => ?_⟩
  show (Matrix.transvection i j a * g.1) u v = _
  split_ifs with e <;> simp [e]
end

variable {p q : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ϖ : Kˣ} {σ τ ρ : Perm (Fin N)} {e f d : Fin N → ℤ} {i j : Fin N}

theorem swap_val (a : Fin N) : (swap i j a).1 = if a.1 = i.1 then j.1 else if a.1 = j.1 then i.1 else a.1 := by
  rw [swap_apply_def]; split_ifs <;> omega

theorem stepDiagonal_eq_monomialGL (k : ℕ) : dg N k ϖ = mo ϖ 1 fun i => if i.1 < k then 0 else 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show (if a = b then ((if a.1 < k then 1 else ϖ : Kˣ) : K) else 0) = if a = b then (ϖ : K) ^ (if b.1 < k then 0 else 1 : ℤ) else 0
  split_ifs <;> first | omega | simp

variable (h : IsUnif ϖ q)
include h

theorem mo_mem_intg (he : ∀ i, 0 ≤ e i) : mo ϖ σ e ∈ intg K N := mem_integral_iff_norm_le_one.2 fun i j => by
  rw [monomialGL_apply]; split_ifs
  · rw [norm_zpow]; exact zpow_le_one₀ (norm_pos_iff.2 ϖ.ne_zero) (lt_one h).le (he j)
  · simp

theorem mo_mem_mon [NeZero N] (he : ∀ i, 0 ≤ e i) (s0 : σ 0 = 0) (e0 : e 0 = 0) : mo ϖ σ e ∈ mon K N := by
  have : mo ϖ σ e 0 0 = 1 := by simp [monomialGL_apply, s0, e0]
  rw [mem_mon, this, norm_one]
  exact ⟨le_rfl, mem_integral_iff_norm_le_one.1 (mo_mem_intg h he), fun i n => by simp [monomialGL_apply, s0, n]⟩

theorem mo_conj_mem_iw_iff (σ e) (g : GL (Fin N) K) : mo ϖ σ e * g * (mo ϖ σ e)⁻¹ ∈ iwahoriSubgroup₈ K N ↔ HasValuationPattern ϖ (fun i j => lo (σ i) (σ j) + e j - e i) g := by
  have pos : 0 < ‖(ϖ : K)‖ := norm_pos_iff.2 ϖ.ne_zero
  refine (mem_iwahori_iff_hasValuationPattern h).trans (and_congr (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])
    (σ.surjective.forall₂.trans (forall₂_congr fun i j => ?_)))
  rw [monomialGL_inv, mul_mo_apply, mo_mul_apply]
  simp only [symm_apply_apply, norm_mul, norm_zpow]
  rw [zpow_neg, mul_inv_le_iff₀ (zpow_pos pos _), zpow_sub₀ pos.ne', zpow_add₀ pos.ne', le_div_iff₀' (zpow_pos pos _)]

theorem heckeOperator_monomialGL_mul (H₁ : ∀ i, (σ (τ i)).1 = (ρ i).1 ∧ e (τ i) + f i = d i)
    (H : ∀ i j, lo (ρ i) (ρ j) + e (τ j) - e (τ i) = lo (τ i) (τ j) ∨ lo i j + -f j + f i = lo (τ i) (τ j)) :
    T (mo ϖ σ e) * T (mo ϖ τ f) = T (mo ϖ ρ d) := by
  obtain rfl : σ * τ = ρ := Equiv.ext fun i => Fin.ext (H₁ i).1
  obtain rfl := funext fun i => (H₁ i).2
  have hB := mo_conj_mem_iw_iff h σ e
  have hC := mo_conj_mem_iw_iff h τ.symm fun i => -f (τ.symm i)
  rw [← monomialGL_inv] at hC
  have H' (i j) : lo (σ i) (σ j) + e j - e i = lo i j ∨ lo (τ.symm i) (τ.symm j) + -f (τ.symm j) - -f (τ.symm i) = lo i j := by
    simpa using H (τ.symm i) (τ.symm j)
  rw [← monomialGL_mul]
  generalize mo ϖ σ e = x at *
  generalize mo ϖ τ f = y at *
  refine T_prod (fun k hk => ?_) fun g b c => ?_
  · exact factor h (B := (iwahoriSubgroup₈ K N).comap (MulAut.conj x).toMonoidHom) (C := (iwahoriSubgroup₈ K N).comap (MulAut.conj y⁻¹).toMonoidHom)
      (fun g => (hB g).2) (fun g => (hC g).2) (by simp [lo]) (by simp [lo]) H' hk
  · refine (mem_iwahori_iff_hasValuationPattern h).2 ⟨((hB g).1 b).1, fun i j => ?_⟩
    obtain a | a := H' i j <;> rw [← a]
    exacts [((hB g).1 b).2 i j, ((hC g).1 c).2 i j]

def ts (ϖ : Kˣ) (i j : Fin N) : IwahoriModuleEnd K N := T (mo ϖ (swap i j) 0)

theorem quad (e : i.1 + 1 = j) : (ts ϖ i j + 1) * ts ϖ i j = q • (ts ϖ i j + 1) := by
  have ne : i ≠ j := by omega
  have sl := mo_mul_apply ϖ (swap i j) 0
  have sr := mul_mo_apply ϖ (swap i j) 0
  have si : (mo ϖ (swap i j) 0)⁻¹ = mo ϖ (swap i j) 0 := monomialGL_inv ..
  simp only [Pi.zero_apply, zpow_zero, one_mul, mul_one, symm_swap] at sl sr
  unfold ts
  generalize mo ϖ (swap i j) 0 = s at *
  have sd : ‖(s.det : K)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq, ← norm_mul, ← Units.val_mul, ← map_mul,
      inv_eq_iff_mul_eq_one.1 si, map_one, Units.val_one, norm_one]
  obtain ⟨r, r1, r2⟩ := h.exists_reps
  choose n nd nl using fun a => exists_transvection_mul_apply i j ne (r a)
  let P (g : GL (Fin N) K) := g ∈ Vec.cpt K N ∧ ∀ u v : Fin N, v.1 < u.1 ∧ (u.1 ≠ j.1 ∨ v.1 ≠ i.1) → ‖g u v‖ < 1
  have pj {g} (m : g ∈ iwahoriSubgroup₈ K N) : P g := ⟨(mem_iwahori_iff₆.1 m).1, fun u v a => (mem_iwahori_iff₆.1 m).2 u v a.1⟩
  have jp {g} (m : P g) : g ∈ iwahoriSubgroup₈ K N ↔ ‖g j i‖ < 1 := by
    refine mem_iwahori_iff₆.trans ⟨fun a => a.2 _ _ (by omega), fun a => ⟨m.1, fun u v l => ?_⟩⟩
    by_cases c : u = j ∧ v = i
    · rwa [c.1, c.2]
    · exact m.2 u v (by omega)
  have dm {a b : GL (Fin N) K} (x : ‖(a.det : K)‖ = 1) (y : ‖(b.det : K)‖ = 1) : ‖((a * b).det : K)‖ = 1 := by
    rw [map_mul, Units.val_mul, norm_mul, x, y, one_mul]
  have pl {g} (m : P g) : P (s * g) := ⟨⟨fun u v => by rw [sl]; exact m.1.1 _ _, dm sd m.1.2⟩, fun u v a => by
    rw [sl]; refine m.2 _ _ ?_; rw [swap_val]; split_ifs <;> omega⟩
  have pr {g} (m : P g) : P (g * s) := ⟨⟨fun u v => by rw [sr]; exact m.1.1 _ _, dm m.1.2 sd⟩, fun u v a => by
    rw [sr]; refine m.2 _ _ ?_; rw [swap_val]; split_ifs <;> omega⟩
  have pn {g} (m : P g) (a) : P (n a * g) := by
    have le (v) : ‖g i v + r a * g j v‖ ≤ max ‖g i v‖ ‖g j v‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max_left _ ((norm_mul_le_of_le (r1 a) le_rfl).trans_eq (one_mul _)))
    refine ⟨⟨fun u v => ?_, dm (by rw [nd, Units.val_one, norm_one]) m.1.2⟩, fun u v l => ?_⟩ <;> rw [nl] <;> split_ifs
    exacts [(le v).trans (max_le (m.1.1 _ _) (m.1.1 _ _)), m.1.1 _ _, (le v).trans_lt (max_lt (m.2 _ _ (by omega)) (m.2 _ _ (by omega))), m.2 _ _ l]
  have key {g} (m : P g) (u : ‖g j i‖ = 1) : ∃! a, s * (n a * g) ∈ iwahoriSubgroup₈ K N := by
    refine (existsUnique_congr fun a => ?_).1 (r2 (-g i i / g j i) (by rw [norm_div, u, div_one, norm_neg]; exact m.1.1 _ _))
    rw [jp (pl (pn m a)), sl, nl, swap_apply_right, if_pos rfl, norm_sub_rev, sub_div' (norm_ne_zero_iff.1 (u.trans_ne one_ne_zero)),
      norm_div, u, div_one, sub_neg_eq_add, add_comm]
  have nj (a) : n a ∈ iwahoriSubgroup₈ K N := cv ((jp (pn (pj (one_mem _)) a)).2 (by rw [nl]; simp [ne.symm]))
  refine T_quad (r := n) ⟨nj, fun k hk => ?_⟩ si (fun m => ?_) fun k hk => ?_
  · refine (existsUnique_congr fun a => ?_).1 (key (pr (pj (inv_mem hk))) (by rw [sr, swap_apply_left, norm_diag (inv_mem hk)]))
    rw [← inv_mem_iff]; simp only [mul_inv_rev, si, inv_inv, mul_assoc]
  · have := (jp (pl (pj (one_mem _)))).1 (cv m)
    rw [sl] at this; simp at this
  · have m := pr (pl (pj hk))
    rw [si]
    refine (m.1.1 j i).lt_or_eq.imp (jp m).2 fun u => ?_
    obtain ⟨a, ha, -⟩ := key m u
    exact ⟨_, nj a, cv ha⟩

end ArtinAllFields.EF.An.Bern
