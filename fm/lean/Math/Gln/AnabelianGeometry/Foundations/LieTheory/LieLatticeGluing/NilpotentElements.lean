import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.KernelVanishing

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem isUnit_one_add_p_sq (p : ℕ) [Fact p.Prime] : IsUnit ((1 : ℤ_[p]) + (p : ℤ_[p]) ^ 2) := by
  by_contra hn
  have hm : (1 + (p : ℤ_[p]) ^ 2) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal _).2 hn
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
  obtain ⟨c, hc⟩ := hm
  have hu : IsUnit (p : ℤ_[p]) := isUnit_iff_exists_inv.2 ⟨c - p, by linear_combination hc⟩
  rw [PadicInt.isUnit_iff, PadicInt.norm_p] at hu
  exact inv_ne_one.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne') hu

theorem coe_inv_eq_of_mul_eq_one_fin_two {R0 : Type} [CommRing R0] (g : Matrix.GeneralLinearGroup (Fin 2) R0)
    (D : Matrix (Fin 2) (Fin 2) R0) (hD : (g : Matrix (Fin 2) (Fin 2) R0) * D = 1) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R0) : Matrix (Fin 2) (Fin 2) R0) = D := by
  calc ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R0) : Matrix (Fin 2) (Fin 2) R0)
      = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R0) * ((g : Matrix (Fin 2) (Fin 2) R0) * D) := by rw [hD, mul_one]
    _ = D := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem one_add_pow_of_mul_self_eq_zero {M : Type} [Ring M] (Y : M) (hY2 : Y * Y = 0) (k : ℕ) :
    (1 + Y) ^ k = 1 + k • Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hY2, smul_zero, add_zero,
      succ_nsmul]
    abel

section
variable {p : ℕ} [Fact p.Prime] {R R0 HH : Type} [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [TopologicalSpace R] [WRing p R] [CommRing R0] [IsDomain R0] [Algebra ℤ_[p] R0]
    [TopologicalSpace R0] [WRing p R0] [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH]
    [CompactSpace HH] {n : ℕ} {rh : HH →* Matrix.GeneralLinearGroup (Fin n) R}
    {pi : HH →* Matrix.GeneralLinearGroup (Fin 2) R0}

theorem exists_log_snd_eq_nsmul_of_unipotent (hG : CompactGroupLogLieLattice)
    (hrh : ∀ i j, Continuous fun g => (rh g : Matrix (Fin n) (Fin n) R) i j)
    (hpi : ∀ i j, Continuous fun g => (pi g : Matrix (Fin 2) (Fin 2) R0) i j)
    {h : HH} (hh : h ∈ ClosedCommutator HH) (Y : Matrix (Fin 2) (Fin 2) R0)
    (hY : (pi h : Matrix (Fin 2) (Fin 2) R0) = 1 + Y) (hY2 : Y * Y = 0) :
    ∃ x ∈ LL p (CommutatorClosureImage rh pi), ∃ N : ℕ, 1 ≤ N ∧ x.2 = N • Y := by
  haveI : Module.Free ℤ_[p] R := WRing.free
  haveI : Module.Finite ℤ_[p] R := WRing.fin
  haveI : Module.Free ℤ_[p] R0 := WRing.free
  haveI : Module.Finite ℤ_[p] R0 := WRing.fin
  haveI : IsModuleTopology ℤ_[p] (MatrixProdAlgebra n R R0) := isModuleTopology_matrixProdAlgebra
  obtain ⟨-, -, huniq, -, hlg, -⟩ :=
    hG p (MatrixProdAlgebra n R R0) (CommutatorClosureImage rh pi) (isCompact_commutatorClosureImage rh pi hrh hpi)
  obtain ⟨N, hN1, hNd⟩ := exists_pow_sub_one_isDivisibleByPrimePow_two p (RepresentationPairHom rh pi h)
  have hmem : RepresentationPairHom rh pi (h ^ N) ∈ CommutatorClosureImage rh pi :=
    Subgroup.mem_map_of_mem _ (Subgroup.pow_mem _ hh N)
  have hcoe : ((RepresentationPairHom rh pi (h ^ N) : (MatrixProdAlgebra n R R0)ˣ) : MatrixProdAlgebra n R R0) =
      ((RepresentationPairHom rh pi h : (MatrixProdAlgebra n R R0)ˣ) : MatrixProdAlgebra n R R0) ^ N := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  obtain ⟨X, hX, hXlg⟩ := hlg _ hmem (by rw [hcoe]; exact hNd)
  have h2 : IsPadicLog p ((RepresentationPairHom rh pi (h ^ N) : (MatrixProdAlgebra n R R0)ˣ) : MatrixProdAlgebra n R R0).2
      (N • Y) := by
    rw [representationPairHom_coe]
    simp only
    rw [map_pow, Units.val_pow_eq_pow_val, hY]
    intro m
    refine ⟨0, ?_⟩
    rw [← pow_mul, one_add_pow_of_mul_self_eq_zero Y hY2, smul_zero, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
      smul_smul, Nat.mul_comm (p ^ m) N]
    abel
  have hX' : IsPadicLog p ((RepresentationPairHom rh pi (h ^ N) : (MatrixProdAlgebra n R R0)ˣ) : MatrixProdAlgebra n R R0)
      (X.1, N • Y) := isPadicLog_prod_mk (isPadicLog_fst hXlg) h2
  have he := huniq _ (by rw [hcoe]; exact hNd) _ _ hXlg hX'
  exact ⟨X, hX, N, hN1, by rw [he]⟩


theorem exists_mem_lieLattice_snd_upper_nilpotent (hG : CompactGroupLogLieLattice)
    (hrh : ∀ i j, Continuous fun g => (rh g : Matrix (Fin n) (Fin n) R) i j)
    (hpi : ∀ i j, Continuous fun g => (pi g : Matrix (Fin 2) (Fin 2) R0) i j)
    (hsurj : ∀ s : Matrix.SpecialLinearGroup (Fin 2) R0, ∃ h, (pi h : Matrix (Fin 2) (Fin 2) R0) = s) :
    ∃ x ∈ LL p (CommutatorClosureImage rh pi), ∃ N : ℕ, 0 < N ∧ x.2 = !![0, (N : R0); 0, 0] := by
  obtain ⟨u, hu⟩ := isUnit_one_add_p_sq p
  set A : R0 := algebraMap ℤ_[p] R0 (u : ℤ_[p]) with hAdef
  set B : R0 := algebraMap ℤ_[p] R0 ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) with hBdef
  have hAB : A * B = 1 := by rw [hAdef, hBdef, ← map_mul, Units.mul_inv, map_one]
  have hA : A = 1 + (p : R0) ^ 2 := by rw [hAdef, hu]; simp
  let d : Matrix.SpecialLinearGroup (Fin 2) R0 := ⟨!![A, 0; 0, B], by rw [Matrix.det_fin_two_of]; linear_combination hAB⟩
  let u1 : Matrix.SpecialLinearGroup (Fin 2) R0 := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  obtain ⟨h1, e1⟩ := hsurj d
  obtain ⟨h2, e2⟩ := hsurj u1
  have hh : h1 * h2 * h1⁻¹ * h2⁻¹ ∈ ClosedCommutator HH := by
    apply Subgroup.le_topologicalClosure
    rw [← commutatorElement_def, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have i1 : (pi h1⁻¹ : Matrix (Fin 2) (Fin 2) R0) = !![B, 0; 0, A] := by
    rw [map_inv]; apply coe_inv_eq_of_mul_eq_one_fin_two; rw [e1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply, hAB, mul_comm]
  have i2 : (pi h2⁻¹ : Matrix (Fin 2) (Fin 2) R0) = !![1, -1; 0, 1] := by
    rw [map_inv]; apply coe_inv_eq_of_mul_eq_one_fin_two; rw [e2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [u1, Matrix.mul_apply]
  have hY : (pi (h1 * h2 * h1⁻¹ * h2⁻¹) : Matrix (Fin 2) (Fin 2) R0) = 1 + !![0, A * A - 1; 0, 0] := by
    simp only [map_mul, Units.val_mul]
    rw [e1, e2, i1, i2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, u1, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (1 - A) * hAB | linear_combination (-(1 + A)) * hAB |
        linear_combination A * hAB | linear_combination (-A) * hAB | linear_combination hAB |
        linear_combination -hAB | linear_combination (A - 1) * hAB | linear_combination (1 + A) * hAB
  have hY2 : !![0, A * A - 1; 0, 0] * !![0, A * A - 1; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  obtain ⟨x, hx, N, hN, hx2⟩ := exists_log_snd_eq_nsmul_of_unipotent (p := p) hG hrh hpi hh _ hY hY2
  have hp := (Fact.out : p.Prime).pos
  refine ⟨x, hx, N * (2 * p ^ 2 + p ^ 4), by positivity, ?_⟩
  rw [hx2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hA, nsmul_eq_mul]
  all_goals first | ring1 | (left; trivial) | (left; ring1)

theorem exists_mem_lieLattice_snd_lower_nilpotent (hG : CompactGroupLogLieLattice)
    (hrh : ∀ i j, Continuous fun g => (rh g : Matrix (Fin n) (Fin n) R) i j)
    (hpi : ∀ i j, Continuous fun g => (pi g : Matrix (Fin 2) (Fin 2) R0) i j)
    (hsurj : ∀ s : Matrix.SpecialLinearGroup (Fin 2) R0, ∃ h, (pi h : Matrix (Fin 2) (Fin 2) R0) = s) :
    ∃ x ∈ LL p (CommutatorClosureImage rh pi), ∃ N : ℕ, 0 < N ∧ x.2 = !![0, 0; (N : R0), 0] := by
  obtain ⟨u, hu⟩ := isUnit_one_add_p_sq p
  set A : R0 := algebraMap ℤ_[p] R0 (u : ℤ_[p]) with hAdef
  set B : R0 := algebraMap ℤ_[p] R0 ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) with hBdef
  have hAB : A * B = 1 := by rw [hAdef, hBdef, ← map_mul, Units.mul_inv, map_one]
  have hA : A = 1 + (p : R0) ^ 2 := by rw [hAdef, hu]; simp
  let d : Matrix.SpecialLinearGroup (Fin 2) R0 := ⟨!![B, 0; 0, A], by rw [Matrix.det_fin_two_of]; linear_combination hAB⟩
  let u1 : Matrix.SpecialLinearGroup (Fin 2) R0 := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩
  obtain ⟨h1, e1⟩ := hsurj d
  obtain ⟨h2, e2⟩ := hsurj u1
  have hh : h1 * h2 * h1⁻¹ * h2⁻¹ ∈ ClosedCommutator HH := by
    apply Subgroup.le_topologicalClosure
    rw [← commutatorElement_def, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have i1 : (pi h1⁻¹ : Matrix (Fin 2) (Fin 2) R0) = !![A, 0; 0, B] := by
    rw [map_inv]; apply coe_inv_eq_of_mul_eq_one_fin_two; rw [e1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply, hAB, mul_comm]
  have i2 : (pi h2⁻¹ : Matrix (Fin 2) (Fin 2) R0) = !![1, 0; -1, 1] := by
    rw [map_inv]; apply coe_inv_eq_of_mul_eq_one_fin_two; rw [e2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [u1, Matrix.mul_apply]
  have hY : (pi (h1 * h2 * h1⁻¹ * h2⁻¹) : Matrix (Fin 2) (Fin 2) R0) = 1 + !![0, 0; A * A - 1, 0] := by
    simp only [map_mul, Units.val_mul]
    rw [e1, e2, i1, i2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, u1, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (1 - A) * hAB | linear_combination (-(1 + A)) * hAB |
        linear_combination A * hAB | linear_combination (-A) * hAB | linear_combination hAB |
        linear_combination -hAB | linear_combination (A - 1) * hAB | linear_combination (1 + A) * hAB
  have hY2 : !![0, 0; A * A - 1, 0] * !![0, 0; A * A - 1, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  obtain ⟨x, hx, N, hN, hx2⟩ := exists_log_snd_eq_nsmul_of_unipotent (p := p) hG hrh hpi hh _ hY hY2
  have hp := (Fact.out : p.Prime).pos
  refine ⟨x, hx, N * (2 * p ^ 2 + p ^ 4), by positivity, ?_⟩
  rw [hx2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hA, nsmul_eq_mul]
  all_goals first | ring1 | (left; trivial) | (left; ring1)

end

end Hzk
end G
end PadicSections
