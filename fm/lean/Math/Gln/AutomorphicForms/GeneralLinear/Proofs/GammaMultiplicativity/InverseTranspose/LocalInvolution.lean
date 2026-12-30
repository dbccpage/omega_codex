import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.InvolutionLocalWhittaker

section mat
variable {R : Type} [CommRing R] {n : ℕ}

theorem inverseTranspose_mul₆ (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := by
  apply Units.ext
  show ((g * h)⁻¹).valᵀ = (g⁻¹).valᵀ * (h⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem th_mul (g x : GL (Fin n) R) : th (g * x) = th g * transposeInverse₃ x := by
  unfold th; rw [inverseTranspose_mul₆]; group

theorem longWeyl_mul_apply (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) : ((wl n : GL (Fin n) R).val * M) a b = M (Fin.rev a) b := by
  simp [wl, Matrix.mul_apply, Matrix.one_apply]

theorem mul_longWeyl_inv_apply (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) : (M * (wl n : GL (Fin n) R).inv) a b = M a (Fin.rev b) := by
  simp [wl, Matrix.mul_apply, Matrix.one_apply]

def cj (y : GL (Fin n) R) : GL (Fin n) R := (dg (fun i => (-1) ^ i.val) * wl n) * transposeInverse₃ y * (dg (fun i => (-1) ^ i.val) * wl n)⁻¹

theorem th_left (y g : GL (Fin n) R) : th (y * g) = cj y * th g := by
  unfold th cj; rw [inverseTranspose_mul₆]; group

theorem involution_entry (y : GL (Fin n) R) (a b : Fin n) : (cj y).val a b = (-1) ^ a.val * (y⁻¹).val (Fin.rev b) (Fin.rev a) * (-1) ^ b.val := by
  have e : (cj y).val = Matrix.diagonal (fun i : Fin n => ((-1 : R)) ^ i.val) * ((wl n : GL (Fin n) R).val * ((y⁻¹).valᵀ * (wl n : GL (Fin n) R).inv)) * Matrix.diagonal (fun i : Fin n => ((-1 : R)) ^ i.val) := by
    unfold cj
    rw [_root_.mul_inv_rev]
    simp only [Units.val_mul]
    have h1 : (dg (fun i : Fin n => ((-1 : Rˣ)) ^ i.val) : GL (Fin n) R).val = Matrix.diagonal (fun i : Fin n => ((-1 : R)) ^ i.val) := by
      simp [dg]
    have h2 : ((dg (fun i : Fin n => ((-1 : Rˣ)) ^ i.val) : GL (Fin n) R)⁻¹).val = Matrix.diagonal (fun i : Fin n => ((-1 : R)) ^ i.val) := by
      show (dg (fun i : Fin n => ((-1 : Rˣ)) ^ i.val) : GL (Fin n) R).inv = _
      simp [dg]
    have h3 : (transposeInverse₃ y).val = (y⁻¹).valᵀ := rfl
    have h4 : ((wl n : GL (Fin n) R)⁻¹).val = (wl n : GL (Fin n) R).inv := rfl
    rw [h1, h2, h3, h4]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_diagonal, Matrix.diagonal_mul, longWeyl_mul_apply, mul_longWeyl_inv_apply, Matrix.transpose_apply]

theorem involution_unipotent (hmat : ReductionTheory.St_mat) (y : GL (Fin n) R) (hy : Uni y) : Uni (cj y) ∧ sup 0 (cj y) = sup 0 y := by
  have M := hmat R n
  have hz : Uni y⁻¹ := ((M.z0 _).2.1).mpr ((M.zs 0).2.2 y (((M.z0 _).2.1).mp hy))
  have h1 : Uni (1 : GL (Fin n) R) := ((M.z0 _).2.1).mpr (M.zs 0).1
  have hs1 : sup 0 (1 : GL (Fin n) R) = 0 := by
    have := M.sup 0 1 1 h1 h1
    rw [mul_one] at this
    exact left_eq_add.mp this
  have hsz : sup 0 y⁻¹ = -sup 0 y := by
    have := M.sup 0 y y⁻¹ hy hz
    rw [mul_inv_cancel, hs1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have hsq : ∀ i : ℕ, ((-1 : R)) ^ i * (-1) ^ i = 1 := fun i => by rw [← mul_pow]; simp
  constructor
  · intro a b hab
    rw [involution_entry, hz (Fin.rev b) (Fin.rev a) (Fin.rev_le_rev.mpr hab)]
    by_cases h : a = b
    · subst h; simp [hsq]
    · have : Fin.rev b ≠ Fin.rev a := fun e => h (Fin.rev_injective e).symm
      simp [h, this]
  · have e : sup 0 (cj y) = -sup 0 y⁻¹ := by
      unfold sup
      rw [← Finset.sum_neg_distrib, Finset.sum_comm, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.revPerm_apply, involution_entry, Fin.rev_rev, Fin.val_rev, Nat.zero_le, true_and]
      by_cases h : a.val + 1 = b.val
      · have h' : n - (b.val + 1) + 1 = n - (a.val + 1) := by have := b.2; omega
        rw [if_pos h, if_pos h', ← h', pow_succ]
        have := hsq (n - (b.val + 1))
        linear_combination (-(y⁻¹).val a b) * this
      · have h' : ¬ (n - (b.val + 1) + 1 = n - (a.val + 1)) := by have := b.2; have := a.2; omega
        rw [if_neg h, if_neg h', neg_zero]
    rw [e, hsz, neg_neg]
end mat

theorem norm_finsetSum_le_adic (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (((hbas k).nrm v (f a)).2.2 _).2 (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem one_norm {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := by
  by_cases h : a = b
  · subst h; rw [Matrix.one_apply_eq, norm_one]
  · rw [Matrix.one_apply_ne h, norm_zero]; exact zero_le_one

theorem tri (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hX : ∀ i j, ‖X i j‖ ≤ x) (hY : ∀ i j, ‖Y i j‖ ≤ y) (i j : Fin n) : ‖(A * X * Y) i j‖ ≤ a * x * y := by
  rw [Matrix.mul_apply]
  apply norm_finsetSum_le_adic hbas v _ _ _ (by positivity)
  intro c _
  rw [norm_mul]
  apply mul_le_mul _ (hY c j) (norm_nonneg _) (by positivity)
  rw [Matrix.mul_apply]
  apply norm_finsetSum_le_adic hbas v _ _ _ (by positivity)
  intro d _
  rw [norm_mul]
  exact mul_le_mul (hA i d) (hX d c) (norm_nonneg _) ha

theorem one_le_localMatrixSize {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) : 1 ≤ localMatrixSize v x := le_max_left _ _

theorem norm_entry_le_localMatrixSize₂ {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (a b : Fin n) : ‖x.val a b‖ ≤ localMatrixSize v x :=
  le_trans (norm_le_pi_norm (fun p : Fin n × Fin n => x.val p.1 p.2) (a, b)) (le_trans (le_max_left _ _) (le_max_right _ _))

theorem norm_inv_entry_le_localMatrixSize₂ {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (a b : Fin n) : ‖x.inv a b‖ ≤ localMatrixSize v x :=
  le_trans (norm_le_pi_norm (fun p : Fin n × Fin n => x.inv p.1 p.2) (a, b)) (le_trans (le_max_right _ _) (le_max_right _ _))

theorem localMatrixSize_mul_le₂ (hbas : AdelicAnalysis.St_bas) {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (g x : GL (Fin n) (v.adicCompletion k)) : localMatrixSize v (g * x) ≤ localMatrixSize v g * localMatrixSize v x := by
  have h1 := one_le_localMatrixSize v g
  have h2 := one_le_localMatrixSize v x
  have hp : 0 ≤ localMatrixSize v g * localMatrixSize v x := by positivity
  conv_lhs => unfold localMatrixSize
  refine max_le (by nlinarith) (max_le ?_ ?_)
  · rw [pi_norm_le_iff_of_nonneg hp]
    rintro ⟨a, b⟩
    show ‖(g.val * x.val) a b‖ ≤ _
    rw [Matrix.mul_apply]
    apply norm_finsetSum_le_adic hbas v _ _ _ hp
    intro c _
    rw [norm_mul]
    exact mul_le_mul (norm_entry_le_localMatrixSize₂ v g a c) (norm_entry_le_localMatrixSize₂ v x c b) (norm_nonneg _) (by linarith)
  · rw [pi_norm_le_iff_of_nonneg hp]
    rintro ⟨a, b⟩
    show ‖(x.inv * g.inv) a b‖ ≤ _
    rw [Matrix.mul_apply]
    apply norm_finsetSum_le_adic hbas v _ _ _ hp
    intro c _
    rw [norm_mul, mul_comm (localMatrixSize v g)]
    exact mul_le_mul (norm_inv_entry_le_localMatrixSize₂ v x a c) (norm_inv_entry_le_localMatrixSize₂ v g c b) (norm_nonneg _) (by linarith)

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → ReductionTheory.St_mat → InvolutionPreservesLocalWhittaker := by
  intro hcmp hbas hmat k _ _ u n c t w
  have hko := (hcmp k n).ko u
  have tK : ∀ x ∈ KO u n, transposeInverse₃ x ∈ KO u n := fun x hx => (hko _).mpr fun a b => ⟨((hko x).mp hx b a).2, ((hko x).mp hx b a).1⟩
  refine ⟨fun hW y g hy => ?_, fun hS κ hκ hk g => ?_, fun hM => ?_, fun hS x hx g => ?_, fun μ => ?_⟩
  · show w (th (y * g)) = _ * w (th g)
    obtain ⟨h1, h2⟩ := involution_unipotent hmat y hy
    rw [th_left, hW _ _ h1, h2]
  · show w (th (g * κ)) = w (th g)
    rw [th_mul]
    refine hS _ (tK κ hκ) (fun a b => ?_) _
    have e : (transposeInverse₃ κ).val - 1 = ((κ⁻¹).val * (1 - κ.val) * 1)ᵀ := by
      have h0 : (κ⁻¹).val * κ.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, h0, Matrix.transpose_sub, Matrix.transpose_one]
      rfl
    rw [e, Matrix.transpose_apply]
    have := tri hbas u (κ⁻¹).val (1 - κ.val) 1 1 ‖t‖ 1 zero_le_one (norm_nonneg _) zero_le_one (fun i j => ((hko κ).mp hκ i j).2)
      (fun i j => by rw [← norm_neg]; simpa using hk i j) (fun i j => one_norm u i j) b a
    simpa using this
  · obtain ⟨C, r, hC⟩ := hM
    set A : GL (Fin n) (u.adicCompletion k) := dg (fun i => (-1) ^ i.val) * wl n with hA
    refine ⟨|C| * localMatrixSize u A ^ r, r, fun g => ?_⟩
    have hti : localMatrixSize u (transposeInverse₃ g) ≤ localMatrixSize u g := by
      have hp : 0 ≤ localMatrixSize u g := le_trans zero_le_one (one_le_localMatrixSize u g)
      conv_lhs => unfold localMatrixSize
      refine max_le (one_le_localMatrixSize u g) (max_le ?_ ?_)
      · rw [pi_norm_le_iff_of_nonneg hp]
        rintro ⟨a, b⟩
        exact norm_inv_entry_le_localMatrixSize₂ u g b a
      · rw [pi_norm_le_iff_of_nonneg hp]
        rintro ⟨a, b⟩
        exact norm_entry_le_localMatrixSize₂ u g b a
    have h0 : 0 ≤ localMatrixSize u (th g) := le_trans zero_le_one (one_le_localMatrixSize u _)
    have hA0 : 0 ≤ localMatrixSize u A := le_trans zero_le_one (one_le_localMatrixSize u _)
    have h1 : localMatrixSize u (th g) ≤ localMatrixSize u A * localMatrixSize u g := le_trans (localMatrixSize_mul_le₂ hbas u A (transposeInverse₃ g)) (by gcongr)
    calc ‖w (th g)‖ ≤ C * localMatrixSize u (th g) ^ r := hC _
      _ ≤ |C| * localMatrixSize u (th g) ^ r := by gcongr; exact le_abs_self C
      _ ≤ |C| * (localMatrixSize u A * localMatrixSize u g) ^ r := by gcongr
      _ = |C| * localMatrixSize u A ^ r * localMatrixSize u g ^ r := by rw [mul_pow]; ring
  · show w (th (g * x)) = w (th g)
    rw [th_mul]
    exact hS _ (tK x hx) _
  · funext g
    show act (μ.mapDomain transposeInverse₃) w (th g) = act μ (w ∘ th) g
    unfold act
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
    refine Finsupp.sum_congr fun x _ => ?_
    show _ = μ x * w (th (g * x))
    rw [th_mul]

end GeneralLinearForms.Proofs₂.InvolutionLocalWhittaker
