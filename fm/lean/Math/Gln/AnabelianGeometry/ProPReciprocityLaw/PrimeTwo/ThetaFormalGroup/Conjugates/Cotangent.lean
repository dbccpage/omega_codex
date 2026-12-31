import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Conjugates
open Matrix MvPolynomial ProP.Family
open ProP.Count (Mat)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Mat g ℂ} {A : Subalgebra ℂ ((Fin (g + g) → ℂ) → ℂ)}
  {f h : (Fin (g + g) → ℂ) → ℂ} {κ : Type} [Fintype κ] {w : κ → (Fin (g + g) → ℂ) → ℂ}

variable (A) in
def stationary : Submodule ℂ ((Fin (g + g) → ℂ) → ℂ) :=
  .span ℂ (insert 1 {p | ∃ f ∈ A, ∃ h ∈ A, f 0 = 0 ∧ h 0 = 0 ∧ p = f * h})

theorem const_mem_stationary (c : ℂ) : (fun _ => c) ∈ stationary A := by
  convert (stationary A).smul_mem c (Submodule.subset_span (.inl rfl)) using 1
  ext
  simp

theorem mkQ_mul (hf : f ∈ A) (hh : h ∈ A) :
    (stationary A).mkQ (f * h) = f 0 • (stationary A).mkQ h + h 0 • (stationary A).mkQ f := by
  rw [← map_smul, ← map_smul, ← map_add]
  refine (Submodule.Quotient.eq _).2 ?_
  convert (stationary A).sub_mem (Submodule.subset_span (.inr ⟨_, sub_mem hf (A.algebraMap_mem (f 0)), _,
    sub_mem hh (A.algebraMap_mem (h 0)), sub_self _, sub_self _, rfl⟩)) (const_mem_stationary (f 0 * h 0)) using 1
  ext
  simp
  ring

theorem hasFDerivAt_of_stationary (hA : ∀ f ∈ A, DifferentiableAt ℂ f 0) (hf : f ∈ stationary A) :
    HasFDerivAt (𝕜 := ℂ) f 0 0 := by
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain rfl | ⟨f, hf, h, hh, f0, h0, rfl⟩ := hp
    exacts [hasFDerivAt_one _, by simpa [f0, h0] using (hA f hf).hasFDerivAt.mul (hA h hh).hasFDerivAt]
  | zero => exact hasFDerivAt_zero _
  | add _ _ _ _ a b => simpa using a.add b
  | smul c _ _ a => simpa using a.const_smul c

theorem mkQ_aeval {R : Type} [CommRing R] [Algebra R ℂ] (hw : ∀ i, w i ∈ A) (P : MvPolynomial κ R) :
    aeval w P ∈ A ∧ (stationary A).mkQ (aeval w P) = (stationary A).mkQ (∑ i, aeval w (pderiv i P) 0 • w i) := by
  classical
  simp only [map_sum, map_smul]
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact ⟨A.algebraMap_mem (algebraMap R ℂ c), by simpa using! const_mem_stationary (algebraMap R ℂ c)⟩
  | add P Q a b => simp only [map_add, add_mem a.1 b.1, a.2, b.2, Pi.add_apply, add_smul, Finset.sum_add_distrib, and_self]
  | mul_X P j a =>
    rw [map_mul, aeval_X, mkQ_mul a.1 (hw j), a.2]
    simp [mul_mem a.1 (hw j), pderiv_X, Pi.single_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul,
      apply_ite (aeval w), ite_apply]

theorem sum_pderiv_origin {R : Type} [CommRing R] [Algebra R ℂ] {P : MvPolynomial κ R} {n} (hP : P.IsHomogeneous n) :
    (∑ i, aeval w (pderiv i P) 0 • w i) 0 = n * aeval w P 0 := by
  simpa [mul_comm] using congrArg (aeval w · 0) hP.sum_X_mul_pderiv

omit [Fintype κ] in
theorem generator_mem (G : Generates ι Ω w) (i) : w i ∈ ofDegree Ω 1 ∧ SupLE ι 1 (w i) :=
  (G _).1 (Submodule.subset_span ⟨i, rfl⟩)

omit [Fintype κ] in
theorem ofDegree_le_span (H : HasCoordinates ι Ω) (G : Generates ι Ω w) :
    ofDegree Ω 1 ≤ Submodule.span ℂ (Set.range w) := fun f hf => by
  obtain ⟨n, a, t, e, he, sum⟩ := H.interpolation 1 3 (by decide)
  rw [← sum f hf]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.span_subset_span _ ℂ _ ((G _).2 (he i)))

theorem ofDegree_le (H : HasCoordinates ι Ω) (hA : ∀ s, SupLE ι 1 (thetaForm Ω s) → thetaForm Ω s ∈ A) :
    ofDegree Ω 1 ≤ A.toSubmodule :=
  let ⟨_, _, G⟩ := H.generators
  (ofDegree_le_span H G).trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => hA _ (generator_mem G i).2))

theorem mem_stationary (H : HasCoordinates ι Ω) (hA : ofDegree Ω 1 ≤ A.toSubmodule) (hf : f ∈ ofDegree Ω 1)
    (value : f 0 = 0) (deriv : fderiv ℂ f 0 = 0) : f ∈ stationary A := by
  obtain ⟨n, s, G⟩ := H.generators
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (ofDegree_le_span H G hf)
  obtain ⟨t, ht⟩ := ι.surjective.exists.1 (NormedField.exists_lt_norm ℂ_[2] ‖fun i => ι (c i)‖)
  have t0 : t⁻¹ ≠ 0 := by simpa using (norm_nonneg _).trans_lt ht
  have e : ∑ i, (t⁻¹ * c i) • thetaForm Ω (s i) = t⁻¹ • f := by simp only [← hc, Finset.smul_sum, mul_smul]
  obtain ⟨_, P, -, zero, grad⟩ := H.jacobian _ _ G (t⁻¹ * c ·)
    (fun i => by simpa using inv_mul_le_one_of_le₀ ((norm_le_pi_norm _ i).trans ht.le) (norm_nonneg _))
    (by simp only [e, Pi.smul_apply, value, smul_zero])
    (by rw [e, fderiv_const_smul (hf.1 0).differentiableAt, deriv, smul_zero])
  have := (mkQ_aeval (A := A) (fun i => hA (generator_mem G i).1) P).2
  simp only [zero, grad, e] at this
  exact (Submodule.smul_mem_iff _ t0).1 ((Submodule.Quotient.mk_eq_zero _).1 this.symm)

theorem double_mem (hf : f ∈ ofDegree Ω 1) : (fun x => f ((2 : ℂ) • x)) ∈ ofDegree Ω 4 := by
  have e : ((2 : ℕ) • (1 : Mat (g + g) ℤ)).map (Int.cast : ℤ → ℂ) = (2 : ℂ) • 1 := by
    simp only [two_smul, Matrix.map_add _ Int.cast_add, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have := pullback_mem (Ω' := Ω) (φ := (2 : ℕ) • 1) hf ⟨(2 : ℂ) • 1, by rw [e]; simp⟩
  simpa only [e, smul_mulVec, one_mulVec, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, Nat.reduceMul] using this

theorem sub_mem_stationary (H : HasCoordinates ι Ω) (hA : ofDegree Ω 1 ≤ A.toSubmodule)
    (smooth : ∀ f ∈ A, DifferentiableAt ℂ f 0) {k} (hf : f ∈ ofDegree Ω k) (int : SupLE ι 1 f) (mem : f ∈ A)
    (hh : h ∈ ofDegree Ω 1) (value : h 0 = k * f 0) (deriv : fderiv ℂ f 0 = fderiv ℂ h 0) :
    f - h ∈ stationary A := by
  obtain ⟨m, s, G⟩ := H.generators
  generalize (fun i => thetaForm Ω (s i)) = w at G
  obtain ⟨n, P, Q, hP, hQ, one, e⟩ := H.generation _ _ G k f hf int
  have taylor := mkQ_aeval (A := A) (R := Charts.integers ι) fun i => hA (generator_mem G i).1
  have deg (c : Fin m → ℂ) : ∑ i, c i • w i ∈ ofDegree Ω 1 :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (generator_mem G i).1
  obtain ⟨u, hu, u0, sub⟩ : ∃ u ∈ ofDegree Ω 1, u 0 = h 0 ∧ f - u ∈ stationary A := by
    refine ⟨∑ i, aeval w (pderiv i P) 0 • w i - f 0 • ∑ i, aeval w (pderiv i Q) 0 • w i,
      sub_mem (deg _) (Submodule.smul_mem _ _ (deg _)), ?_, ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply, sum_pderiv_origin hP, sum_pderiv_origin hQ, ← e, Pi.mul_apply, one, value,
        smul_eq_mul, Nat.cast_add]
      ring
    · rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_sub, map_smul, ← (taylor P).2,
        ← (taylor Q).2, ← e, mkQ_mul (taylor Q).1 mem, one, one_smul, add_sub_cancel_right]
  have du := (hasFDerivAt_of_stationary smooth sub).fderiv
  rw [fderiv_sub (smooth f mem) (smooth u (hA hu)), sub_eq_zero] at du
  simpa using add_mem sub (mem_stationary H hA (sub_mem hu hh) (sub_eq_zero.2 u0)
    (by rw [fderiv_sub (smooth u (hA hu)) (smooth h (hA hh)), ← du, deriv, sub_self]))

theorem double_sub_mem (H : HasCoordinates ι Ω) (hA : ofDegree Ω 1 ≤ A.toSubmodule)
    (smooth : ∀ f ∈ A, DifferentiableAt ℂ f 0) (M : Model ι Ω) (j) (mem : (fun x => M.form j ((2 : ℂ) • x)) ∈ A) :
    (fun x => M.form j ((2 : ℂ) • x)) - (2 ^ if j = none then 2 else 1 : ℂ) • M.form j ∈ stationary A := by
  refine sub_mem_stationary H hA smooth (double_mem (M.form_mem j))
    (fun x => by simpa only [two_smul, map_add, form] using M.parameters.integral j (x + x)) mem
    (Submodule.smul_mem _ _ (M.form_mem j)) (by cases j <;> norm_num [form_origin]) ?_
  rw [fderiv_comp_smul, fderiv_const_smul ((M.form_mem j).1 0).differentiableAt, smul_zero]
  cases j
  · have e := fderiv_comp_smul (f := M.form none) (x := 0) (-1 : ℂ)
    rw [show (fun x => M.form none ((-1 : ℂ) • x)) = M.form none from
      funext fun x => by rw [neg_one_smul]; exact M.parameters.even x, smul_zero] at e
    rw [if_pos rfl]
    linear_combination (norm := module) (-1 : ℂ) • e
  · simp

theorem exists_sub_sum_mem (H : HasCoordinates ι Ω) (hA : ofDegree Ω 1 ≤ A.toSubmodule) (M : Model ι Ω) {s}
    (int : SupLE ι 1 (thetaForm Ω s)) (value : thetaForm Ω s 0 = 0) :
    ∃ c : Fin g → ℂ, (∀ a, ‖ι (c a)‖ ≤ 1) ∧ thetaForm Ω (s - ∑ a, c a • M.r (some a)) ∈ stationary A :=
  (M.parameters.span s int value).imp fun c h => ⟨h.1, mem_stationary H hA (thetaForm_mem M.isPeriodMatrix _)
    (by simp [value, M.parameters.value]) h.2⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Conjugates
