import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.PowerSeries.GradingCommutator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.PowerSeries.PolynomialApproximation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.PowerSeries.Divisibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.Splitting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck Filter Matrix PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (mkL mk_cl)
open scoped Classical
private theorem lf {I K F : Type} [DecidableEq I] [Field K] [Field F] [Algebra K F] (o : I) (t : FreeAlgebra K I) : FreeAlgebra.lift K (fun k => !![if k = o then 1 else 0, if k = o then 0 else (1 : F); 0, 0]) t 0 1 =
    algebraMap K F (FreeAlgebra.lift K (fun j => if j = o then !![1, 0; 0, 0] else !![0, (1 : K); 0, 0]) t 0 1) := by
  rw [show FreeAlgebra.lift K _ = (Algebra.ofId K F).mapMatrix.comp (FreeAlgebra.lift K fun j => if j = o then !![1, 0; 0, 0] else !![0, (1 : K); 0, 0]) from FreeAlgebra.hom_ext (funext fun i => ?_)]
  · rfl
  simp only [Function.comp, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
  split_ifs <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
theorem le_N0 : LeadingTermCalculus → LineCharactersExist → LA → N0 := by
  intro sk _ la p _ Y M fin
  have an := unipotent_an_holds
  obtain ⟨N, hN⟩ := fin.bddAbove
  obtain ⟨⟨e, g1⟩, g3, -, -, -, gx⟩ := sk p Y M
  obtain ⟨-, -, k2, k3, -⟩ := unipotent_k0_holds p Y
  choose L l1 l2 using fun w => exists_linear_isBoundedBiderivation an (k2 w)
  obtain ⟨E, e1, e2⟩ := exists_linear_isBoundedBiderivation an (k3 e)
  have ob : M.e (.inr 0) ≠ M.e (.inl 0) ∧ ∀ i ≠ M.e (.inl 0), i = M.e (.inr 0) := ⟨by simp, M.e.surjective.forall.2 (by simp)⟩
  obtain ⟨ch, c, h, m, n, gw, z, v⟩ := exists_powerSeries_character_and_cocycle unipotent_rp_holds (M.e (.inl 0))
  have c0 := constantCoeff_character_eq_one₃ h m
  have n' := mem_powerSeriesFunctionSubmodule_iff.1 n
  have pc : ∀ k, IsKilledByIteratedDifferences ⊤ (k + 2) fun q => coeff k (c q) := fun k => Pl_coeff_twisted_cocycle z (fun x _ => c0 x) k (continuous_of_Ac (n' k))
  obtain ⟨l, hl⟩ : ∃ l : Y.F, l = fun q => coeff 1 (ch q) := ⟨_, rfl⟩
  have h1 : HasGeometricDecay l := hl ▸ mem_powerSeriesFunctionSubmodule_iff.1 m 1
  have h2 : ∀ x y, l (x * y) = l x + l y := by simp [hl, coeff_one_mul, c0]
  have h3 : ∀ k, l (Y.z k) = if k = M.e (.inl 0) then 1 else 0 := fun k => by simp only [hl, h]; split_ifs <;> simp [coeff_one]
  have h4 : IsKilledByIteratedDifferences ⊤ 2 l := degreeBelow_two_of_cocycle (θ := 1) (by simpa using h2) (fun _ _ => rfl) (continuous_of_Ac h1)
  have he : ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → E f = f := fun f a b => (e1 f (mem_evS_of_unipotent an isOpen_univ a)).symm.trans (g1 f a b)
  have bE : ∀ w f, HasGeometricDecay f → ev w (eu e f) - eu e (ev w f) = L w (E f) - E (L w f) := fun w f a => by rw [e1 f a, l1 w f a, l1 w _ (hasGeometricDecay_of_isBoundedBiderivation e2 a), e1 _ (hasGeometricDecay_of_isBoundedBiderivation (l2 w) a)]
  have r : ∀ d : Y.Q → ℂ_[p]⟦X⟧, (∀ x y, d (x * y) = d x + ch x * d y) → d M.x = X * d (Y.z (M.e (.inr 0))) := fun d a => by
    rw [OnePunctureMarking.x, M.lop.1, cocycle_relator_eq_sum _ _ ch a fun i => by simp [h]]
    simp [h]
  have ex : mkL E c M.x = X * C (coeff 1 (mkL E c M.x)) := ext fun k => by
    rw [coeff_mul_C, coeff_X]
    split_ifs with y
    · rw [y, one_mul]
    have a : ∀ s : ℤ_[p], ch (M.u (.ofAdd s)) = 1 ∧ coeff k (c (M.u (.ofAdd s))) = 0 := fun s => by
      have b : Continuous fun s : ℤ_[p] => M.u (.ofAdd s) := M.con.1
      refine PadicInt.denseRange_natCast.induction_on s ((mk_cl (h := fun _ => 1) (fun I => (continuous_of_Ac (m I)).comp b) fun _ => continuous_const).inter (isClosed_eq ((continuous_of_Ac (n' k)).comp b) continuous_const)) fun j => ?_
      induction j with
      | zero => simp [show c 1 = 0 by simpa using z 1 1]
      | succ j i =>
        have := r (fun y => ch y - 1) (character_sub_one_cocycle fun I => continuous_of_Ac (m I)).2
        simp only [h, if_neg ob.1, sub_self, mul_zero, sub_eq_zero] at this
        simp [i, z, this, r c z, v, coeff_X, y]
    simp [coeff_coefficientwise_apply, ← e1 _ (n' k), eu, Finsupp.sum, ActionLogarithm₂, M.lop.2, a, tendsto_const_nhds.limUnder_eq, -map_pow]
  have el := he l h4 (by simpa using h2 1 1)
  obtain ⟨u, u1, u2, cm⟩ := grading_commutator_at_first_generator an e2 h m h1 h2 h3 el ob n z v r ex (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_coefficientwise_apply, he _ (pc 0) (by simp [show c 1 = 0 by simpa using z 1 1])]; simp [v])
  obtain ⟨α, hα⟩ : ∃ α : WordCombination Y → ℂ_[p]⟦X⟧, ∀ w, α w = mkL (L w) c (Y.z (M.e (.inl 0))) := ⟨_, fun _ => rfl⟩
  have ac : ∀ w k, coeff k (α w) = ev w (fun q => coeff k (c q)) (Y.z (M.e (.inl 0))) := fun w k => by rw [hα, coeff_coefficientwise_apply, l1 w _ (n' k)]
  have sy : ∀ w j δ, HasOrderWithLeadingTerm w j δ → IsHomogeneousLeadingTerm₂ j δ → X ^ (j + 1) ∣ α w - X ^ j * C (algebraMap ℚ_[p] ℂ_[p]
      (FreeAlgebra.lift ℚ_[p] (fun j => if j = M.e (.inl 0) then !![1, 0; 0, 0] else !![0, (1 : ℚ_[p]); 0, 0]) (δ (M.e (.inl 0))) 0 1)) := fun w j δ a b => X_pow_dvd_iff.2 fun k y => by
    rw [map_sub, ac, ev_coeff_generator_eq_triangular_lift z c0 (fun k => continuous_of_Ac (n' k)) (α := fun k => if k = M.e (.inl 0) then 1 else 0) (ξ := fun k => if k = M.e (.inl 0) then 0 else 1) (fun k => by rw [h]; split_ifs <;> simp)
      (fun k => by rw [v]; split_ifs <;> simp) a b _ k y, lf, sub_self]
  have d0 := g3 _ (single_add_single_mem_sp 0 0).1.1 (fun i => if i = M.e (.inl 0) then M.ι (.inr 0) else 0) (by simp [OnePunctureMarking.C])
  obtain ⟨w, s⟩ := d0.1
  have y : L w l = 0 := cocycle_eq_zero_of_generators_eq_zero₃ (χ := 1) (isClosed_eq (continuous_of_Ac (hasGeometricDecay_of_isBoundedBiderivation (l2 w) h1)) continuous_const) (fun a b => by
    simpa [biderivation_const_eq_zero an (l2 w)] using biderivation_apply_mul_of_expansion an (l2 w) (κ := Unit) .univ h1 (fun _ => ⟨hasGeometricDecay_const an 1, h1⟩) (by simpa using h2) a b) rfl fun i => by
      rw [← l1 _ _ h1, s _ h4, ← Finsupp.linearCombination_apply]
      beta_reduce
      split_ifs <;> simp [h3, MonoidAlgebra.one_def, show l 1 = 0 by simpa using h2 1 1]
  obtain ⟨P, hP⟩ := exists_eq_aeval_of_forall_X_pow_dvd_sub u1 (γ := u ^ 2 * α w) (N := N + 1) fun K => by
    obtain ⟨x, x1, x2⟩ := unipotent_gb_holds p Y e g1 w (K + 2)
    have x0 := x1 _ (unipotent_mono h4 le_rfl le_add_self)
    have x3 : ∀ j, j ≠ 0 → L (x j) l = 0 := fun j n0 => by
      have := x0.2 j
      rw [bE _ _ h1, el, he _ ((l2 _).2.2.2.1 ⊤ 2 l isOpen_univ h4) ((l2 _).2.2.1 l h1).2.1, sub_self, l1 _ _ h1] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (by simpa using n0)
    replace x3 : ∀ j, L (x j) l = 0 := fun j => (eq_or_ne j 0).elim (fun n0 => by
      have := x0.1
      simp only [l1 _ _ h1] at this
      rw [n0, ← Finset.sum_eq_single 0 (fun n _ => x3 n) fun y => (y (Finset.mem_univ _)).elim, ← this, y]) (x3 j)
    have x5 := fun k (a : k < K) => x1 _ (unipotent_mono (pc k) le_rfl (by omega))
    have x4 : ∀ j : Fin (K + 2), ∃ t : ℂ_[p], (N < j → t = 0) ∧ (j < K → X ^ (j + 1 : ℕ) ∣ α (x j) - X ^ j.1 * C t) := fun j => by
      obtain a | a := lt_or_ge j.1 K
      · obtain ⟨δ, d1, d2⟩ := x2 j (by omega)
        exact ⟨_, fun b => by rw [by_contra fun q => b.not_ge (hN ⟨δ, d2, q⟩), map_zero], fun _ => sy _ _ δ d1 d2⟩
      exact ⟨0, fun _ => rfl, fun b => absurd b a.not_gt⟩
    choose t t1 t2 using x4
    refine ⟨∑ j, .monomial j.1 (t j), sum_mem fun j _ => ?_, ?_⟩
    · obtain a | a := lt_or_ge N j.1
      · simp [t1 j a]
      exact Polynomial.mem_degreeLT.2 ((Polynomial.degree_monomial_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_of_le a))
    have a : X ^ K ∣ α w - ∑ j, α (x j) := X_pow_dvd_iff.2 fun k a => by simp only [map_sub, map_sum, ac, (x5 k a).1, Finset.sum_apply, sub_self]
    have b := Finset.dvd_sum (s := .univ) fun j _ => X_pow_dvd_sub_of_differential_equation u1 u2 (by
      rw [hα, cm _ (l2 _) (x3 j) (ext fun k => by rw [coeff_coefficientwise_apply, ← l1 _ _ (n' k), gx _ _ (n' k), map_zero]), ← hα, mul_left_comm, ← mul_sub]
      refine (X_pow_dvd_iff.2 fun k a => ?_).mul_left _
      rw [map_sub, coeff_C_mul, ac, sub_eq_zero]
      exact congrFun ((bE _ _ (n' k)).symm.trans ((x5 k a).2 j)) _) (t2 j)
    convert (a.mul_left (u ^ 2)).add b using 1
    simp [mul_sub, Finset.mul_sum]
  obtain ⟨A, -, mA, -⟩ := B.ek.1 p Unit
  have tb := bound_of_one_add_X_mul_derivative (c := 1) zero_le_one u2 (by simp) fun n => by rw [coeff_one]; split_ifs <;> simp; positivity
  have := la p (X * u) (X * u * α w) (.X ^ 2) P (by simp) u2 ((mA _).1 (mul_mem ((mA _).2 (gw_of_norm_coeff_le_quadratic fun n => (tb n).trans (le_add_of_nonneg_right zero_le_one))) ((mA _).2 (hα w ▸ gw _ (l2 w) _))))
    (by simp) (by rw [← hP]; simp; ring)
  rw [← constantCoeff_aeval_X_mul (u := u), ← hP] at this
  simpa [X_dvd_iff, show constantCoeff (α w) = 0 by simpa [u1] using this] using sy w 0 _ s d0
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
