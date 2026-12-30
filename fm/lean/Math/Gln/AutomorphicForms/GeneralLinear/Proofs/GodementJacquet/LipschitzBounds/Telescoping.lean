import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.NearIdentitySquareNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem entry_le (A : Matrix (Fin n) (Fin n) (EE k)) (a b : Fin n) : ‖A a b‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A a b‖₊ ≤ ∑ j, ‖A a j‖₊ := Finset.single_le_sum (f := fun j => ‖A a j‖₊) (fun _ _ => zero_le) (Finset.mem_univ b)
  have h2 : ∑ j, ‖A a j‖₊ ≤ (Finset.univ).sup fun i => ∑ j, ‖A i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ a)
  exact_mod_cast h1.trans h2

theorem gr_entry [IsTotallyReal k] (τ : k →+* ℂ) (y : G k n) (a b : Fin n) :
    |((gr τ y).val - 1) a b| ≤ ‖(glInfiniteComponent y).val - 1‖ := by
  have h : ((gr τ y).val - 1) a b = (((glInfiniteComponent y).val - 1) a b).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := by
    by_cases hab : a = b
    · subst hab; simp [gr, glInfiniteComponent, Matrix.sub_apply]
    · simp [gr, glInfiniteComponent, Matrix.sub_apply, hab]
  rw [h, ← Real.norm_eq_abs]
  exact ((norm_le_pi_norm _ _).trans (norm_fst_le _)).trans (entry_le _ a b)

theorem isBoundedAutomorphicScalarFixed_translate_sub {φ : G k n → ℂ} (h : IsBoundedAutomorphicScalarFixed φ) (y : G k n) : IsBoundedAutomorphicScalarFixed (fun g => φ (g * y) - φ g) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := h
  refine ⟨(h1.comp (continuous_mul_const y)).sub h1, ⟨B + B, fun g => (norm_sub_le _ _).trans (add_le_add (hB _) (hB _))⟩, ?_, ?_⟩
  · intro γ g hγ
    simp only [mul_assoc, h3 γ _ hγ]
  · intro x g
    simp only [mul_assoc, h4 x]

theorem isBoundedAutomorphicScalarFixed_mul_right {F : G k n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) (y : G k n) : IsBoundedAutomorphicScalarFixed (fun g => F (g * y)) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := h
  refine ⟨h1.comp (continuous_mul_const y), ⟨B, fun g => hB _⟩, ?_, ?_⟩
  · intro γ g hγ
    simp only [mul_assoc, h3 γ _ hγ]
  · intro x g
    simp only [mul_assoc, h4 x]

variable [AdeleTopologyProperties k]

theorem n2_nonneg (F : G k n → ℂ) : 0 ≤ n2 F := integral_nonneg fun _ => by positivity

theorem int_sq [IsFiniteMeasure (mu0 k n)] {F : G k n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) : Integrable (fun g => ‖F g‖ ^ 2) (mu0 k n) := by
  obtain ⟨h1, ⟨B, hB⟩, -, -⟩ := h
  refine Integrable.of_bound (h1.norm.pow 2).aestronglyMeasurable (B ^ 2) (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB g) 2

theorem n2_eq {F : G k n → ℂ} (h : Continuous F) : n2 F = (∫⁻ g, ENNReal.ofReal (‖F g‖ ^ 2) ∂mu0 k n).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity) (h.norm.pow 2).aestronglyMeasurable

theorem n2_tr (hs : SliceMeasureIntegration) (hn : 0 < n) {F : G k n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) (y : G k n) : n2 (fun g => F (g * y)) = n2 F := by
  rw [n2_eq h.1, n2_eq (isBoundedAutomorphicScalarFixed_mul_right h y).1]
  congr 1
  refine (((hs k n hn).2 (fun g => ENNReal.ofReal (‖F g‖ ^ 2)) (ENNReal.measurable_ofReal.comp (h.1.norm.pow 2).measurable) ?_).1 ?_).2 y
  · intro γ g hγ
    simp only [h.2.2.1 γ g hγ]
  · intro x g
    simp only [h.2.2.2 x g]

theorem n2_add [IsFiniteMeasure (mu0 k n)] {F F' : G k n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) (h' : IsBoundedAutomorphicScalarFixed F') :
    n2 (fun g => F g + F' g) ≤ 2 * n2 F + 2 * n2 F' := by
  unfold n2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((int_sq h).const_mul 2) ((int_sq h').const_mul 2)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) (((int_sq h).const_mul 2).add ((int_sq h').const_mul 2))
    (Eventually.of_forall fun g => ?_)
  have h1 := norm_add_le (F g) (F' g)
  have h2 : ‖F g + F' g‖ ^ 2 ≤ (‖F g‖ + ‖F' g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  show ‖F g + F' g‖ ^ 2 ≤ 2 * ‖F g‖ ^ 2 + 2 * ‖F' g‖ ^ 2
  nlinarith [sq_nonneg (‖F g‖ - ‖F' g‖)]

theorem norm_translate_prod_sub_le (hs : SliceMeasureIntegration) (hn : 0 < n) {φ : G k n → ℂ} (hφ : IsBoundedAutomorphicScalarFixed φ) (η : ℝ) (L : List (G k n))
    (hL : ∀ h ∈ L, n2 (fun g => φ (g * h) - φ g) ≤ η) :
    n2 (fun g => φ (g * L.prod) - φ g) ≤ (2 ^ (L.length + 1) - 2) * η := by
  haveI := (hs k n hn).1
  induction L with
  | nil => simp [n2]
  | cons h L ih =>
    have ih' := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have h0 := hL h List.mem_cons_self
    have e1 : (fun g => φ (g * (h :: L).prod) - φ g) =
        fun g => (fun x => φ (x * L.prod) - φ x) (g * h) + (φ (g * h) - φ g) := by
      funext g
      simp only [List.prod_cons, mul_assoc]
      ring
    rw [e1]
    have h1 := n2_add (isBoundedAutomorphicScalarFixed_mul_right (isBoundedAutomorphicScalarFixed_translate_sub hφ L.prod) h) (isBoundedAutomorphicScalarFixed_translate_sub hφ h)
    rw [n2_tr hs hn (isBoundedAutomorphicScalarFixed_translate_sub hφ L.prod) h] at h1
    refine h1.trans ?_
    rw [List.length_cons, pow_succ 2 (L.length + 1)]
    linarith

end GeneralLinearForms.GodementJacquet.NearIdentitySquareNorm
