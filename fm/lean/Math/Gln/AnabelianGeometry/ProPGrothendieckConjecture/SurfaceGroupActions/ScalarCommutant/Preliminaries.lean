import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open PowerSeries
theorem scalarCommutant_CB_holds : FirstOrderTiedBlocks := by
  intro K W J _ _ _ n _ A a b h hc hs
  have step (Z : Matrix (ZMod n × J) (ZMod n × J) K⟦X⟧) (z : ∀ w, Z * A w = A w * Z) : ∃ s : K, Z.map (coeff 0) = scalar _ s := by
    have c0 (P Q : Matrix (ZMod n × J) (ZMod n × J) K⟦X⟧) (x y) : coeff 0 ((P * Q) x y) = ∑ i, ∑ k, coeff 0 (P x (i, k)) * coeff 0 (Q (i, k) y) := by
      simp [mul_apply, Fintype.sum_prod_type]
    have c1 (P Q : Matrix (ZMod n × J) (ZMod n × J) K⟦X⟧) (x y) : coeff 1 ((P * Q) x y) = ∑ i, ∑ k, coeff 1 (P x (i, k)) * coeff 0 (Q (i, k) y) + ∑ i, ∑ k, coeff 0 (P x (i, k)) * coeff 1 (Q (i, k) y) := by
      simp [mul_apply, Fintype.sum_prod_type, coeff_one_mul, Finset.sum_add_distrib, mul_comm]
    choose s s1 s2 using fun i j => hc i j (of fun k l => coeff 0 (Z (i, k) (j, l))) fun w => Matrix.ext fun k l => by
      have := congrArg (fun P => coeff 0 (P (i, k) (j, l))) (z w)
      simp only [c0, (h _ _ _ _ _).1, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      exact this
    have e (i j k l) : coeff 0 (Z (i, k) (j, l)) = if i = j then if k = l then s i i else 0 else 0 := by
      have := congrFun (congrFun (s1 i j) k) l
      rw [of_apply, scalar_apply, diagonal_apply] at this
      rw [this]
      split_ifs with u v <;> first | rfl | (subst v; rfl) | exact s2 i j ‹_›
    have nx (j) : s (j + 1) (j + 1) = s j j := by
      by_contra ne
      obtain ⟨w, hw⟩ := hs j ((s j j - s (j + 1) (j + 1))⁻¹ • of fun k l => coeff 1 (Z (j + 1, k) (j, l)))
      refine hw (Matrix.ext fun k l => ?_)
      have := congrArg (fun P => coeff 1 (P (j + 1, k) (j, l))) (z w)
      simp only [c1, e, (h _ _ _ _ _).1, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        (h w _ _ k l).2 rfl] at this
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, Matrix.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.2 (Ne.symm ne)), Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [of_apply]
      linear_combination -this
    have al (m : ℕ) : s m m = s 0 0 := by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.cast_succ, nx, ih]
    refine ⟨s 0 0, Matrix.ext fun ⟨i, k⟩ ⟨j, l⟩ => ?_⟩
    rw [map_apply, e, scalar_apply, diagonal_apply, ← al i.val, ZMod.natCast_zmod_val, ← ite_and]
    simp only [Prod.mk.injEq]
  have all (m : ℕ) : ∀ Z : Matrix (ZMod n × J) (ZMod n × J) K⟦X⟧, (∀ w, Z * A w = A w * Z) → ∃ s : K, Z.map (coeff m) = scalar _ s := by
    induction m with
    | zero => exact step
    | succ m ih =>
      intro Z z
      obtain ⟨s, e⟩ := step Z z
      have d : Z = (X : K⟦X⟧) • Z.map (fun f => mk fun i => coeff (i + 1) f) + scalar _ (C s) := Matrix.ext fun x y => by
        have := congrFun (congrFun e x) y
        rw [map_apply, scalar_apply, diagonal_apply, coeff_zero_eq_constantCoeff] at this
        rw [Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul, scalar_apply, diagonal_apply, ← map_zero C, ← apply_ite C, ← this]
        exact eq_X_mul_shift_add_const _
      obtain ⟨t, k⟩ := ih (Z.map fun f => mk fun i => coeff (i + 1) f) fun w => by
        have := z w
        rw [d, add_mul, mul_add, (scalar_commute _ (fun _ => Commute.all _ _) _).eq, add_left_inj, smul_mul_assoc, mul_smul_comm] at this
        exact smul_right_injective _ X_ne_zero this
      exact ⟨t, .trans (Matrix.ext fun x y => by simp) k⟩
  intro Z z
  choose s e using fun m => all m Z z
  refine ⟨mk s, Matrix.ext fun x y => PowerSeries.ext fun m => ?_⟩
  have := congrFun (congrFun (e m) x) y
  rw [map_apply, scalar_apply, diagonal_apply] at this
  rw [this, scalar_apply, diagonal_apply]
  split_ifs <;> simp
theorem scalarCommutant_SW_holds : WrongSignWeight := by
  intro C U _ _ _ _ _ e f h N R k k0 nr st br re rh
  have fN (m : ℕ) : ∀ u ∈ N, R ((f ^ m) u) = 0 := by
    suffices ∀ u ∈ N, (f ^ m) u ∈ N from fun u a => nr (this u a)
    induction m with
    | zero => exact fun _ a => a
    | succ m ih => exact fun u a => by rw [pow_succ, Module.End.mul_apply]; exact ih _ (st f (by simp) ⟨u, a, rfl⟩)
  have b1 (m : ℕ) (u) : R ((f ^ m) (f (h u))) = R ((f ^ m) (h (f u))) + 2 * R ((f ^ m) (f u)) := by
    have := fN m _ (br (⁅h, f⁆ + 2 • f) (by simp) ⟨u, rfl⟩)
    simp only [Ring.lie_def, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, two_smul, map_add, map_sub] at this
    linear_combination -this
  have b2 (m : ℕ) (u) : R ((f ^ m) (f (e u))) = R ((f ^ m) (e (f u))) - R ((f ^ m) (h u)) := by
    have := fN m _ (br (⁅e, f⁆ - h) (by simp) ⟨u, rfl⟩)
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, map_sub] at this
    linear_combination -this
  have w (m : ℕ) : ∀ u, R ((f ^ m) (h u)) = (k + 2 * m) * R ((f ^ m) u) := by
    induction m with
    | zero => intro u; simpa using LinearMap.congr_fun rh u
    | succ m ih => intro u; simp only [pow_succ, Module.End.mul_apply, b1, ih]; push_cast; ring
  have d (m : ℕ) : ∀ u, R ((f ^ (m + 1)) (e u)) = -((m + 1) * (k + m)) * R ((f ^ m) u) := by
    induction m with
    | zero => intro u; have r : R (e (f u)) = 0 := LinearMap.congr_fun re (f u); rw [pow_succ, Module.End.mul_apply, b2, w]; simp [r]
    | succ m ih => intro u; rw [pow_succ f (m + 1), Module.End.mul_apply, b2, ih, w, pow_succ, Module.End.mul_apply]; push_cast; ring
  by_contra n
  have nz (m : ℕ) : R ∘ₗ (f ^ m) ≠ 0 := by
    induction m with
    | zero => simpa [Module.End.one_eq_id] using n
    | succ m ih =>
      refine fun a => ih (LinearMap.ext fun u => ?_)
      have := (d m u).symm.trans (LinearMap.congr_fun a (e u))
      exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 (by exact_mod_cast (by positivity : (m + 1) * (k + m) ≠ 0)))
  exact Module.Finite.not_linearIndependent_of_infinite _ (Module.End.eigenvectors_linearIndependent' (h.dualMap : Module.End C (Module.Dual C U)) (fun m : ℕ => (k + 2 * m : C)) (fun a b c => by simpa using c)
    (fun m => R ∘ₗ (f ^ m)) fun m => ⟨Module.End.mem_eigenspace_iff.2 (LinearMap.ext (w m)), nz m⟩)
end ProPGrothendieck.SurfaceGroupOuterActions.K
