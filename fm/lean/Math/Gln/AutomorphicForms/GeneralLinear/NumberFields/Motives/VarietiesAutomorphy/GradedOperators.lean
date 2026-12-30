import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.LefschetzSteps

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open GaussianVarieties GaussianVarieties.Weil Filter Finset Super Module Setting Ground

theorem eq_zero_of_roots {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {S : Module.End ℂ V} {T : Module.End ℂ W} (g : V →ₗ[ℂ] W) (h : ∀ x, g (S x) = T (g x)) (r : ∀ a ∈ S.charpoly.roots, a ∉ T.charpoly.roots) (x) : g x = 0 := by
  have e (p : Polynomial ℂ) (x) : g (p.aeval S x) = p.aeval T (g x) := by
    induction p using Polynomial.induction_on generalizing x with
    | C a => simp
    | add p q a b => simp [a, b]
    | monomial n a k => simp only [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval _) _ Polynomial.X, Polynomial.aeval_X, Module.End.mul_apply, k, h]
  obtain ⟨u, v, k⟩ : IsCoprime S.charpoly T.charpoly := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ ..).2 fun a => by
    by_contra! n
    exact r a ((Polynomial.mem_roots S.charpoly_monic.ne_zero).2 (by simpa using n.1)) ((Polynomial.mem_roots T.charpoly_monic.ne_zero).2 (by simpa using n.2))
  have := congr(g (Polynomial.aeval S $k x))
  rw [map_add, LinearMap.add_apply, map_add, e (v * _)] at this
  simpa [LinearMap.aeval_self_charpoly] using this.symm

theorem exists_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {A : End ℂ V} {U : Submodule ℂ V} (h : ∀ y ∈ U, A y ∈ U) {a}
    (m : a ∈ (A.restrict h).charpoly.roots) : ∃ y ∈ U, y ≠ 0 ∧ A y = a • y := by
  obtain ⟨x, h⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly ..).2 (Polynomial.isRoot_of_mem_roots m)).exists_hasEigenvector
  exact ⟨x, x.2, fun e => h.2 (Subtype.ext e), congr($(h.apply_eq_smul).1)⟩

variable [Ground] {P : Factor} {A : End ℂ (Coh P)} {z : Z}

instance : DirectSum.Decomposition (dg P) := (acts.theorem1.graded P).toDecomposition

theorem ac_mem (z : Z) (j) : ∀ y ∈ dg P j, ac P z y ∈ dg P j := acts.theorem1.act_mem P j z
theorem ac_mul (y z : Z) : ac P (y * z) = ac P y * ac P z := map_mul (AlgHom.toEnd.comp (acts.act (W := obj P))) y z
theorem ac_pow (z : Z) (n : ℕ) : ac P (z ^ n) = ac P z ^ n := map_pow (AlgHom.toEnd.comp (acts.act (W := obj P))) z n
theorem ac_one : ac P 1 = 1 := map_one (AlgHom.toEnd.comp (acts.act (W := obj P)))
theorem dg_eq_bot_of_two_mul_lt {j} (l : 2 * P.d < j) : dg P j = ⊥ := acts.theorem1.deg_eq_bot P l

theorem norm_eigen {j y} {a : ℂ} (m : y ∈ dg P j) (n : y ≠ 0) (h : ac P z y = a • y) : ‖a‖ ^ 2 = modulus z ^ j := by
  obtain ⟨k, e, u⟩ := acts.unitary P j
  have := u z y m
  rw [show acts.act z y = a • y from h] at this
  simpa [norm_smul, mul_pow, n] using this

theorem map_mem_degree_of_commute (l : 1 < modulus z) (h : ac P z * A = A * ac P z) (j) : ∀ y ∈ dg P j, A y ∈ dg P j := fun y m => by
  classical
  let π (i) : Coh P →ₗ[ℂ] dg P i := DirectSum.component ℂ ℕ (fun i => dg P i) i ∘ₗ (DirectSum.decomposeLinearEquiv (dg P)).toLinearMap
  have πe (i) (w) : π i w = DirectSum.decompose (dg P) w i := rfl
  have c (i) (w : Coh P) : π i (ac P z w) = (ac P z).restrict (ac_mem z i) (π i w) := by
    induction w using DirectSum.Decomposition.inductionOn (dg P) with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | @homogeneous k w =>
      have m := ac_mem z k _ w.2
      refine Subtype.ext ?_
      change _ = ac P z (π i w)
      obtain rfl | n := eq_or_ne k i
      · rw [πe, πe, DirectSum.decompose_of_mem_same _ w.2]; exact DirectSum.decompose_of_mem_same _ m
      · rw [πe, πe, DirectSum.decompose_of_mem_ne _ w.2 n, map_zero]; exact DirectSum.decompose_of_mem_ne _ m n
  rw [← DirectSum.sum_support_decompose (dg P) (A y)]
  refine sum_mem fun i _ => ?_
  obtain rfl | n := eq_or_ne i j
  · exact Subtype.prop _
  have := eq_zero_of_roots (S := (ac P z).restrict (ac_mem z j)) (T := (ac P z).restrict (ac_mem z i)) (π i ∘ₗ A ∘ₗ (dg P j).subtype)
    (fun x => (congrArg (π i) (LinearMap.congr_fun h x.1).symm).trans (c i _))
    (fun a u v => have ⟨_, a, b, c⟩ := exists_eigen _ u; have ⟨_, a', b', c'⟩ := exists_eigen _ v
      n (pow_right_injective₀ (one_pos.trans l) l.ne' ((norm_eigen a' b' c').symm.trans (norm_eigen a b c)))) ⟨y, m⟩
  rw [← πe, show π i (A y) = 0 from this]
  exact zero_mem _

theorem str_eq (h : ∀ j, ∀ y ∈ dg P j, A y ∈ dg P j) : H.str A = ∑ j ∈ range (2 * P.d + 1), (-1) ^ j * (A.restrict (h j)).trace ℂ _ := by
  classical
  have par (j) (y) (m : y ∈ dg P j) : (H.par.toLinearMap * A : End ℂ (Coh P)) y = (-1 : ℂ) ^ j • A y := Count.par_eq acts P j _ (h j y m)
  have k (j) : Set.MapsTo (H.par.toLinearMap * A : End ℂ (Coh P)) (dg P j) (dg P j) := fun y m => by rw [par j y m]; exact Submodule.smul_mem _ _ (h j y m)
  have fin : {j | dg P j ≠ ⊥} ⊆ range (2 * P.d + 1) := fun j n => by simpa using not_lt.1 (mt dg_eq_bot_of_two_mul_lt n)
  have f := (range (2 * P.d + 1)).finite_toSet.subset fin
  change (H.par.toLinearMap * A : End ℂ (Coh P)).trace ℂ _ = _
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.Decomposition.isInternal (dg P)) f k, sum_subset (s₂ := range (2 * P.d + 1)) (by simpa using fin)]
  · refine sum_congr rfl fun j _ => ?_
    refine .trans (congrArg _ ?_) (map_smul (LinearMap.trace ℂ (dg P j)) ((-1 : ℂ) ^ j) (A.restrict (h j)))
    exact LinearMap.ext fun y => Subtype.ext (par j y y.2)
  · intro j _ n
    have : Subsingleton (dg P j) := Submodule.subsingleton_iff_eq_bot.2 (by simpa using n)
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

theorem str_pow (h : ∀ j, ∀ y ∈ dg P j, A y ∈ dg P j) (n : ℕ) :
    H.str (A ^ n) = ∑ j ∈ range (2 * P.d + 1), (-1) ^ j * GaussianCohomology.Weil.powerSum (A.restrict (h j)).charpoly.roots n := by
  rw [str_eq fun j => End.pow_apply_mem_of_forall_mem n (h j)]
  exact sum_congr rfl fun j _ => by rw [← GaussianCohomology.Weil.trace_pow_complex, End.pow_restrict]

theorem str_conj (z : Z) (A : End ℂ (Coh P)) : H.str (ac P z * A) = H.str (A * ac P z) := by
  have : H.par.toLinearMap * ac P z = ac P z * H.par.toLinearMap := LinearMap.ext fun y => (Symmetry.onH_par ..).symm
  change (H.par.toLinearMap * _).trace ℂ _ = (H.par.toLinearMap * _).trace ℂ _
  rw [← mul_assoc, this, mul_assoc, LinearMap.trace_mul_comm, mul_assoc]

end GeneralLinearForms.Link.VarietiesAutomorphy
