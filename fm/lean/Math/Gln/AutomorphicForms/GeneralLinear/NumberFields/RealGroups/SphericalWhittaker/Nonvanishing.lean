import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.Lemmas

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂

theorem abs_det_of_orthogonal {n : ℕ} {o : GL (Fin n) ℝ} (h : IsUnitaryGL o) : |o.val.det| = 1 := by
  have := congrArg Matrix.det h
  rw [det_mul, det_conjTranspose, star_trivial, det_one] at this
  exact abs_eq_abs.2 (mul_self_eq_one_iff.1 this) |>.trans abs_one

theorem s_sph (h4 : St_down) : St_sph := by
  intro μ n L e s hμ
  induction n with
  | zero =>
    intro hs _ h0
    obtain ⟨f, -, -, hf⟩ := test_vector hμ 0 L
    have : f = f 1 • fun x => s (x * 1) := funext fun x => by
      rw [Subsingleton.elim x 1]; simp [hs.2 1 (Subsingleton.elim _ _)]
    exact hf (by rw [this, map_smul, show lam μ 1 L _ = 0 from congrFun h0 1, smul_zero])
  | succ m ih =>
    intro hs ap h0
    have tr : ∀ {M} {f : GL (Fin (m + 1)) ℝ → ℂ}, f ∈ NormalisedPrincipalSeries M → ∀ g, (fun x => f (x * g)) ∈ NormalisedPrincipalSeries M := fun hf => (s_JacquetFunctionals_St_k1d ℝ _ _ _ _ hf hf).2.2.2.2
    have u0 : ur (0 : Fin m → ℝ) = 1 := mul_eq_left.1 (((s_JacquetFunctionals_firstRowUnipotentEntries ℝ m).2.1 0 0).trans (by rw [add_zero]))
    have dn : ∀ h : GL (Fin m) ℝ, h.val.det ≠ 0 := fun h => (Matrix.isUnits_det_units h).ne_zero
    have hs' : Sph L e (res (fun x => s (x * (sg (m + 1))⁻¹)) 0) := ⟨(s_JacquetFunctionals_St_res ℝ m L 0).1 _ (tr hs.1 _), fun o ho => by
      have d : (up m.le_succ o).val.det = o.val.det := congrArg Units.val (MatrixBlockEmbedding.up_det m.le_succ o)
      simp [res, u0, hs.2 _ (RestrictionUnitaryPointBound.unitary_upperBlock o ho), d, mp, md, abs_det_of_orthogonal ho]⟩
    refine ih _ hs' (fun A j hj => ap A j (by omega)) (funext fun h => ?_)
    set F := fun (A : ℕ) x => (fun g => s g / JacquetFunctionals.nv g ^ A) (x * ((sg (m + 1))⁻¹ * up m.le_succ h)) with hF
    set G := fun A x => lam μ 1 L (res (F A) x) * ek (-(1 * sup 0 (ur x))) with hG
    have GA : ∀ A B x, G (A + B) x = ((nx (x ᵥ* h.val))⁻¹ : ℝ) ^ B * G A x := fun A B x => by
      simp only [hG]
      rw [← mul_assoc, ← smul_eq_mul _ (lam _ _ _ _), ← map_smul]
      congr 2; funext k
      simp only [res, hF, lastRow_conj_unipotent_mul_diag, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    obtain ⟨ι, _, w, k, p, hS⟩ := s_JacquetFunctionals_St_alg ℝ m (c0 (1 : ℝ)) (by simp [c0, cc])
    have X := (s_JacquetFunctionals_St_lamX ℝ μ m 1 ι w k p hμ one_ne_zero hS (isLam hμ _) (isLam hμ _)).2
    obtain ⟨N, C, a, hJ⟩ := jacquet_functional_decay ℝ μ m 1 _ (isLam hμ m) L 0 (DegreeMulRankAddOne ℝ m)
    obtain ⟨A₀, hA⟩ := exists_nat_ge ((L.getD m 0).2.re + a)
    have key : ∀ A ≥ A₀, Integrable (G A) (Measure.pi fun _ => μ) ∧ Continuous (G A) ∧ ∫ x, G A x ∂(Measure.pi fun _ => μ) = 0 := fun A hA' => by
      obtain ⟨M, m1, m2, m3, m4⟩ := lowered h4 hμ hs ap h0 A
      have nr : IsNearExponentList m L 0 M := fun i hi => by simp only [m1 i hi]; simp
      have re : (M.getD m 0).2.re ≤ -a := by
        have : (A₀ : ℝ) ≤ A := by exact_mod_cast hA'
        rw [m2]; simp only [sub_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im]; linarith [A.cast_nonneg (α := ℝ)]
      have mem : F A ∈ NormalisedPrincipalSeries M := tr m3.1 _
      simp only [hG, ← lam_congr hμ m1]
      exact ⟨(first_row_integral_convergence ℝ μ m 1 M _ hμ (ctk_II_lam hμ m M) ⟨N, C, hJ M nr re⟩).1 _ mem,
        (s_JacquetFunctionals_restrictionFunctionalDerivative ℝ m M _ (ctk_II_lam hμ m M) _ mem).1.mul (JacquetIntegralContinuity.continuous_addChar_superdiagonal_rowUnipotent 1),
        (X L 0 a ⟨N, C, hJ⟩ M nr 0 (by simp only [Nat.cast_zero, zero_div]; linarith) _ mem).symm.trans (congrFun m4 _)⟩
    have z := peak' hμ h (key A₀ le_rfl).1 (key A₀ le_rfl).2.1 fun A => by simp only [← GA]; exact (key _ (by omega)).2.2
    rw [← zero_add A₀, GA] at z
    replace z := (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_left (by simp [nx]))).resolve_right (Complex.exp_ne_zero _)
    have : (fun x => res (fun x => s (x * (sg (m + 1))⁻¹)) 0 (x * h)) = mp h.val.det (-1 / 2) • res (F 0) 0 := funext fun x => by
      simp [res, hF, u0, mul_assoc, (s_JacquetFunctionals_characterSmoothMultiplicative ℝ 0 _).2.2.1 _ _ (dn x) (dn h)]; ring
    rw [Wf, this, map_smul, z, smul_zero, Pi.zero_apply]

end GeneralLinearForms.Least
