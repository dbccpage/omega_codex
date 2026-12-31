import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements

noncomputable section
namespace ProPGrothendieck.SO.P
open Module Polynomial
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {A D : End k V} {u v : V}
theorem exists_pow_apply_ne_zero_mem_ker {m : ℕ} (h : (A ^ m) u = 0) (n : u ≠ 0) : ∃ j, (A ^ j) u ≠ 0 ∧ A ((A ^ j) u) = 0 := by
  induction m with
  | zero => exact (n h).elim
  | succ m q => exact (em _).elim q fun o => ⟨m, o, by rwa [pow_succ'] at h⟩
theorem add_pow_apply_eq_zero_of_commute₃ (c : Commute A D) {m n : ℕ} (a : (A ^ m) u = 0) (b : (D ^ n) u = 0) : ((A + D) ^ (m + n)) u = 0 := by
  rw [c.add_pow', LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun z o => (LinearMap.smul_apply _ _ _).trans (smul_eq_zero_of_right _ ((le_or_gt n z.2).elim (fun l => ?_) fun l => ?_))
  · rw [End.mul_apply, End.pow_map_zero_of_le l b, map_zero]
  · rw [(c.pow_pow _ _).eq, End.mul_apply, End.pow_map_zero_of_le (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 o; omega) a, map_zero]
theorem bilinear_eq_zero_of_mem_maxGenEigenspace {ω : LinearMap.BilinForm k V} {e a b : k} (h : ∀ u v, ω (A u) v + ω u (A v) = e * ω u v) (x : u ∈ A.maxGenEigenspace a) (y : v ∈ A.maxGenEigenspace b) (n : a - (e - b) ≠ 0) : ω u v = 0 := by
  obtain ⟨i, x⟩ := (End.mem_maxGenEigenspace _ _ _).1 x
  obtain ⟨j, y⟩ := (End.mem_maxGenEigenspace _ _ _).1 y
  have w : ∀ (j : ℕ) u, ω (((A - (e - b) • 1) ^ j) u) v = (-1) ^ j * ω u (((A - b • 1) ^ j) v) := fun j => j.rec (by simp) fun j q u => by
    rw [Nat.succ_eq_add_one, pow_succ (-1), pow_succ, End.mul_apply, q, pow_succ' (A - b • 1), End.mul_apply]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul, smul_eq_mul]
    linear_combination (-1) ^ j * h u (((A - b • 1) ^ j) v)
  obtain ⟨f, g, o⟩ := (isCoprime_X_sub_C_of_isUnit_sub n.isUnit).pow (m := i) (n := j)
  have := congrArg (aeval A · u) o
  simp only [mul_comm g, map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.add_apply, End.mul_apply, x, map_zero, zero_add, map_one, End.one_apply, ← sub_smul] at this
  rw [← this, w, y, map_zero, mul_zero]
theorem commutingPairsBilinearForm_holds : CommutingPairsBilinearForm := by
  intro k V _ _ _ _ _ _ ω A D e nd e0 c h H
  classical
  have sp : ∀ S : Submodule k V, (∀ a b, ∀ u ∈ A.maxGenEigenspace a, u ∈ D.maxGenEigenspace b → u ∈ S) → ∀ u, u ∈ S := fun S o u => ((End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo (cond · A D)
    (fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (by cases i <;> cases j <;> first | exact c | exact c.symm | exact .refl _) φ) fun _ => End.iSup_maxGenEigenspace_eq_top _).ge.trans
      (iSup_le fun χ u m => o _ _ u ((Submodule.mem_iInf _).1 m true) ((Submodule.mem_iInf _).1 m false))) trivial
  have cc : ∀ a b a' b' : k, Commute (a • A + b • D) (a' • A + b' • D) := fun a b a' b' =>
    ((((Commute.refl A).smul_right _).add_right (c.smul_right _)).smul_left _).add_left (((c.symm.smul_right _).add_right ((Commute.refl D).smul_right _)).smul_left _)
  have K : ∀ a b, ∀ u ∈ A.maxGenEigenspace a, u ∈ D.maxGenEigenspace b → (b • A + -a • D) u = 0 := fun a b u x y => by_contra fun n => by
    obtain ⟨i, x⟩ := (End.mem_maxGenEigenspace _ _ _).1 x
    obtain ⟨j, y⟩ := (End.mem_maxGenEigenspace _ _ _).1 y
    obtain ⟨r, s, β, m, b0, t⟩ : ∃ (r s β : k) (m : ℕ), β ≠ 0 ∧ ((r • A + s • D - β • 1) ^ m) u = 0 := (ne_or_eq a 0).elim (fun o => ⟨1, 0, a, i, o, by simpa using x⟩) fun o => ⟨0, 1, b, j, fun w => n (by simp [o, w]), by simpa using y⟩
    have z := add_pow_apply_eq_zero_of_commute₃ (A := b • (A - a • 1)) (D := -a • (D - b • 1)) (m := i) (n := j) (u := u) ((((c.sub_right ((Commute.one_right _).smul_right _)).sub_left ((Commute.one_left _).smul_left _)).smul_right _).smul_left _) (by simp [_root_.smul_pow, x]) (by rw [_root_.smul_pow]; simp [y])
    rw [show b • (A - a • 1) + -a • (D - b • 1) = b • A + -a • D by module] at z
    have g := (cc r s b (-a)).sub_left ((Commute.one_left _).smul_left β)
    replace H := fun u m => H r s b (-a) β _ _ u m rfl rfl
    generalize b • A + -a • D = N at *
    generalize r • A + s • D = T at *
    have ap : ∀ {X Y : End k V}, Commute X Y → ∀ v, X (Y v) = Y (X v) := fun h => LinearMap.congr_fun h
    obtain ⟨l, l1, l2⟩ := exists_pow_apply_ne_zero_mem_ker (m := i + j) (by rw [ap ((Commute.refl N).pow_left _), z, map_zero]) n
    obtain ⟨q, q1, q2⟩ := exists_pow_apply_ne_zero_mem_ker (m := m) (by rw [ap (g.pow_pow _ _), ap (g.pow_left _), t, map_zero, map_zero]) l1
    rw [ap ((Commute.refl N).pow_left _)] at l2 q1 q2
    rw [ap (g.pow_left _)] at q1 q2
    exact q1 (H _ m b0 (by rw [ap (Commute.pow_pow_self _ _ _), ap (g.pow_pow _ _), t, map_zero, map_zero]) (by rw [← ap (g.pow_left _), ← ap (g.pow_left _), l2, map_zero]) (sub_eq_zero.1 q2))
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id : (∏ b ∈ (minpoly k D).roots.toFinset, (X - C b)).Separable).squarefree (LinearMap.ext (sp (LinearMap.ker _) fun a b u x y => (eq_or_ne u 0).elim (· ▸ zero_mem _) fun n => ?_))
  have w : D.HasEigenvector b u := ⟨End.mem_eigenspace_iff.2 (sub_eq_zero.1 (nd.1 _ (sp (ω _).ker fun a' b' v x' y' => by_contra fun o => o (mul_left_cancel₀ e0 (by
    have i := not_not.1 (mt (bilinear_eq_zero_of_mem_maxGenEigenspace (fun u v => (h u v).1) (sub_mem (End.mapsTo_maxGenEigenspace_of_comm c a x) (Submodule.smul_mem _ b x)) x') o)
    have j := not_not.1 (mt (bilinear_eq_zero_of_mem_maxGenEigenspace (e := 0) (fun u v => (h u v).2.trans (zero_mul _).symm) (sub_mem (End.mapsTo_maxGenEigenspace_of_comm (.refl D) b y) (Submodule.smul_mem _ b y)) y') o)
    have s := congrArg (ω · v) (K a b u x y)
    have t := congrArg (ω u) (K a' b' v x' y')
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, map_smul, map_zero, LinearMap.zero_apply, smul_eq_mul] at s t ⊢
    linear_combination t - s + b * (h u v).1 + a' * (h u v).2 - ω (D u) v * i - ω u (A v) * j))))), n⟩
  rw [LinearMap.mem_ker, End.aeval_apply_of_hasEigenvector w, eval_prod, Finset.prod_eq_zero (Multiset.mem_toFinset.2 ((mem_roots (minpoly.ne_zero_of_finite k D)).2 (End.isRoot_of_hasEigenvalue (End.hasEigenvalue_of_hasEigenvector w)))) (by simp), zero_smul]
end ProPGrothendieck.SO.P
