import Gln.GaussianModel.MaassForms.Curve.Values

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory

variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]

variable (G) in
theorem exists_metric : ∃ _ : PseudoMetricSpace (Profile G), SecondCountableTopology (Profile G) ∧
    ∀ ψ φ : Profile G, dist ψ φ = (ψ - φ).mass + (φ - ψ).mass := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  refine ⟨.induced (fun ψ : Profile G => ψ.integrable.toL1) inferInstance, TopologicalSpace.secondCountableTopology_induced .., fun ψ φ => ?_⟩
  refine (dist_eq_norm ψ.integrable.toL1 φ.integrable.toL1).trans ?_
  rw [← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm, ← Divisor.mass_add, Divisor.mass_eq_integral]
  refine integral_congr_ae (.of_forall fun g => ?_)
  obtain l | l := le_total (ψ g) (φ g) <;> simp [l, abs_of_nonneg, abs_of_nonpos]

theorem continuous_about [PseudoMetricSpace (Profile G)] (e : ∀ ψ φ : Profile G, dist ψ φ = (ψ - φ).mass + (φ - ψ).mass) (T : Frame k G P) (y : P) :
    Continuous fun ψ : Profile G => T.K (ψ.about y) := by
  have h (ψ φ : Profile G) : exc (T.K (ψ.about y)) (T.K (φ.about y)) ≤ T.unit * (φ - ψ).mass := by
    grw [← T.K_anti (Divisor.about_mono (le_add_tsub (a := φ) (b := ψ)) y), excess_of_ge₂ (T.K_anti (Divisor.about_mono le_self_add y))]
    simp only [T.rk_K, ← mul_sub, mul_le_mul_iff_right₀ T.unit_pos, Divisor.mass_about, Divisor.mass_add]
    have := (φ - ψ).mass_nonneg; grind
  exact (LipschitzWith.of_dist_le' (K := T.unit) fun ψ φ => by rw [e, dist_eq_excess_add_excess]; linarith [h ψ φ, h φ ψ]).continuous

theorem continuous_rk_sup {α : Type} [TopologicalSpace α] {f : α → k.Sub Unit} (c : Continuous f) : Continuous fun p : α × α => rk (f p.1 ⊔ f p.2) := by fun_prop

variable (G) in
theorem exists_dense (y : P) : ∃ s : Set (Profile G), s.Countable ∧ ∀ {k k' : Lin} [Tensor k] [Tensor k'] {N : SubField k} (T : Frame k G P) (x : Maass.PPoint N k'),
    T.Over N y → (∀ ψ ∈ s, ∀ φ ∈ s, rk (T.K (ψ.about y) ⊔ T.K (φ.about y)) ≤ rk (x (T.K (ψ.about y)) ⊔ x (T.K (φ.about y)))) →
      ∀ ψ φ : Profile G, rk (T.K (ψ.about y) ⊔ T.K (φ.about y)) ≤ rk (x (T.K (ψ.about y)) ⊔ x (T.K (φ.about y))) := by
  obtain ⟨_, _, e⟩ := exists_metric G
  obtain ⟨s, c, d⟩ := TopologicalSpace.exists_countable_dense (Profile G)
  refine ⟨s, c, fun T x n h ψ φ => ?_⟩
  have a : Continuous fun ψ : Profile G => T.K (ψ.about y) := continuous_about e T y
  have closed := isClosed_le (continuous_rk_sup a) (continuous_rk_sup (f := fun ψ => x (T.K (ψ.about y))) (x.continuous (fun ψ => n ψ) a))
  have := closed.closure_subset_iff (s := s ×ˢ s)
  simp only [(d.prod d).closure_eq, Set.subset_def, Set.mem_ofPred_eq, Set.mem_univ, true_imp_iff, Prod.forall] at this
  exact this.2 (fun ψ φ m => h ψ m.1 φ m.2) ψ φ

end Grand.Line
