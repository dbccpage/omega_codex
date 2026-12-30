import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ComplexPlaces

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitaryFixedVectorProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ComplexPlaces GeneralLinearForms.SphericalVectors

theorem dd2 : dd ℂ = 2 := Complex.finrank_real_complex

theorem exists_bound_complexGL {n : ℕ} (g : GL (Fin n) ℂ) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have h : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))
  exact ⟨by linarith [norm_nonneg (g.inv a b)], by linarith [norm_nonneg (g.val a b)]⟩

theorem uni_one {n : ℕ} : Uni (1 : GL (Fin n) ℂ) := by
  intro a b _
  simp [Matrix.one_apply]

theorem fac {u : ℂˣ} (hu : ‖u.val‖ = 1) (x : CharacterEntry) (s : ℂ) : ch x u * mp u.val s = u.val ^ x.1 := by
  have hc : cc u.val = u.val := by simp [cc, Complex.re_add_im]
  simp [ArchimedeanWhittaker.ch, mp, md, hu, hc]

theorem UK_dg_of_norm_eq_one {n : ℕ} (t : Fin n → ℂˣ) (ht : ∀ j, ‖(t j).val‖ = 1) : IsUnitaryGL (dg t) := by
  unfold IsUnitaryGL dg
  simp only [diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext j
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht j]
  simp

theorem pw (k : ℤ) (h : ∀ u : ℂˣ, ‖u.val‖ = 1 → u.val ^ k = 1) : k = 0 := by
  by_contra hk
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have h1 := h (Units.mk0 (exp ((Real.pi / k : ℝ) * I)) (exp_ne_zero _)) (by simp only [Units.val_mk0]; exact norm_exp_ofReal_mul_I _)
  rw [Units.val_mk0, ← exp_int_mul] at h1
  have : (k : ℂ) * ((Real.pi / k : ℝ) * I) = Real.pi * I := by push_cast; field_simp
  rw [this, exp_pi_mul_I] at h1
  norm_num at h1

theorem main : JacquetFunctionals.St_k2 → UnitaryFixedVectorCriterion := by
  intro hk n L f₀ hf hx
  have hK : ∀ o : GL (Fin n) ℂ, IsUnitaryGL o → f₀ o = f₀ 1 := fun o ho => by
    have := hx o ho (fun h => by rw [dd2] at h; omega) 1
    simpa using this
  refine ⟨fun h0 => ?_, fun h0 i => ?_⟩
  · funext g
    obtain ⟨C, hC⟩ := exists_bound_complexGL g
    obtain ⟨y, t, x, hy, hxu, rfl, -⟩ := (hk ℂ n).2.2 g C hC
    rw [hf.2 y t x hy, hK x hxu, h0]; simp
  · apply pw
    intro u hu
    have ht : ∀ j, ‖((Function.update (1 : Fin n → ℂˣ) i u) j).val‖ = 1 := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hu
      · simp [Function.update_of_ne hj]
    have e := hf.2 1 (Function.update (1 : Fin n → ℂˣ) i u) 1 uni_one
    rw [one_mul, mul_one, hK _ (UK_dg_of_norm_eq_one _ ht)] at e
    have e2 : (∏ j : Fin n, ch (L.getD j 0) ((Function.update (1 : Fin n → ℂˣ) i u) j) * mp ((Function.update (1 : Fin n → ℂˣ) i u) j).val (((n : ℂ) - 1) / 2 - j.val)) = u.val ^ (L.getD i 0).1 := by
      rw [Finset.prod_eq_single i]
      · rw [fac (ht i)]; simp
      · intro j _ hj
        rw [fac (ht j)]; simp [Function.update_of_ne hj]
      · simp
    rw [e2] at e
    exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact e)).symm

end GeneralLinearForms.Proofs₂.UnitaryFixedVectorProof
