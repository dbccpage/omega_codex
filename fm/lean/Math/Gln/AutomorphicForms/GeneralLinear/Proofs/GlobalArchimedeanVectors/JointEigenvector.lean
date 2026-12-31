import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.CapelliTestFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {X : Type} [MeasurableSpace X] {m : Measure X} {β : X → ℂ} {j : X → G k n}

theorem exOp (hβ : Integrable β m) (hj : Measurable j) (V : Submodule ℂ (AdelicBoundedContinuous k n)) (hV : ∀ w ∈ V, cb hβ hj w ∈ V) : ∃ R : V →ₗ[ℂ] V, ∀ x, (R x).1 = cb hβ hj x.1 := by
  refine ⟨{ toFun := fun x => ⟨_, hV x.1 x.2⟩, map_add' := fun x y => Subtype.ext (BoundedContinuousFunction.ext fun g => ?_),
            map_smul' := fun c x => Subtype.ext (BoundedContinuousFunction.ext fun g => ?_) }, fun _ => rfl⟩
  · show ∫ t, β t * (x.1 (g * j t) + y.1 (g * j t)) ∂m = ∫ t, β t * x.1 (g * j t) ∂m + ∫ t, β t * y.1 (g * j t) ∂m
    simp only [mul_add]
    exact integral_add (itg hβ hj _ g) (itg hβ hj _ g)
  · show ∫ t, β t * (c * x.1 (g * j t)) ∂m = c * ∫ t, β t * x.1 (g * j t) ∂m
    rw [← integral_const_mul]; simp only [mul_left_comm c]

theorem norm_convolution_le (hβ : Integrable β m) (hj : Measurable j) (w : AdelicBoundedContinuous k n) : ‖cb hβ hj w‖ ≤ (∫ x, ‖β x‖ ∂m) * ‖w‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))).2 fun _ => bd hβ _ _ fun _ _ => w.norm_coe_le_norm _

theorem integral_norm_cb_le [SFinite m] (μ : Measure (G k n)) [IsFiniteMeasure μ] (hβ : Integrable β m) (hj : Measurable j) (w : AdelicBoundedContinuous k n)
    (h : ∀ y, ∫ g, ‖w (g * y)‖ ∂μ = ∫ g, ‖w g‖ ∂μ) : ∫ g, ‖cb hβ hj w g‖ ∂μ ≤ (∫ x, ‖β x‖ ∂m) * ∫ g, ‖w g‖ ∂μ := by
  have hf : Integrable (Function.uncurry fun g x => β x * w (g * j x)) (μ.prod m) :=
    (hβ.comp_snd μ).mul_bdd (c := ‖w‖) (w.continuous.measurable.comp (measurable_fst.mul (hj.comp measurable_snd))).aestronglyMeasurable (.of_forall fun z => w.norm_coe_le_norm _)
  calc _ ≤ ∫ g, ∫ x, ‖β x * w (g * j x)‖ ∂m ∂μ :=
        integral_mono ((cb hβ hj w).integrable μ).norm hf.integral_norm_prod_left fun g => norm_integral_le_integral_norm _
    _ = ∫ x, ∫ g, ‖β x * w (g * j x)‖ ∂μ ∂m := integral_integral_swap hf.norm
    _ = _ := by simp only [norm_mul, integral_const_mul, h, integral_mul_const]

theorem ip_cb_left_eq_ip_cb_right {L : Type} [Group L] [MeasurableSpace L] [MeasurableInv L] {m : Measure L} [SFinite m] [m.IsInvInvariant] [IsFiniteMeasure (mu0 k n)] {β : L → ℂ} {j : L →* G k n}
    (hβ : Integrable β m) (hj : Measurable j) (hs : ∀ x, β x⁻¹ = conj (β x)) (w w' : AdelicBoundedContinuous k n) (h : ∀ y, ip (fun g => w (g * y)) w' = ip w fun g => w' (g * y⁻¹)) :
    ip (cb hβ hj w) w' = ip w (cb hβ hj w') := by
  rw [ip_cb_left_eq_integral, innerProduct_convolution_right, ← integral_inv_eq_self]
  simp only [hs, h, map_inv, inv_inv]

theorem cb_cb_apply_eq_iterated_integral [SFinite m] {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {a : Y → ℂ} {i : Y → G k n} (hβ : Integrable β m) (hj : Measurable j)
    (ha : Integrable a μ) (hi : Measurable i) (F : AdelicBoundedContinuous k n) (g : G k n) : cb hβ hj (cb ha hi F) g = ∫ y, a y * ∫ x, β x * F (g * j x * i y) ∂m ∂μ := by
  have hf : Integrable (Function.uncurry fun x y => β x * a y * F (g * j x * i y)) (m.prod μ) :=
    (hβ.mul_prod ha).mul_bdd (c := ‖F‖) (F.continuous.measurable.comp (((hj.comp measurable_fst).const_mul g).mul (hi.comp measurable_snd))).aestronglyMeasurable
      (.of_forall fun z => F.norm_coe_le_norm _)
  have := integral_integral_swap hf
  simp only [cb_apply_eq_integral, ← integral_const_mul]
  simp only [← mul_assoc, mul_comm (a _)]
  simpa only [mul_right_comm (β _) (a _)] using this

theorem joint (jev : LocalZetaFunction.CommutingJointEigenvector) {V : Type} [AddCommGroup V] [Module ℂ V] (B : Module.End ℂ V) (c : ℂ) (T : ℂ → Module.End ℂ V) (hfd : FiniteDimensional ℂ (B.eigenspace c))
    (e : V) (he : e ∈ B.eigenspace c) (he0 : e ≠ 0) (hT : ∀ u, ∀ x ∈ B.eigenspace c, T u x ∈ B.eigenspace c) (hc : ∀ u u', ∀ x ∈ B.eigenspace c, T u (T u' x) = T u' (T u x)) :
    ∃ x ∈ B.eigenspace c, x ≠ 0 ∧ ∃ d : ℂ → ℂ, ∀ u, T u x = d u • x := by
  have : Nontrivial (B.eigenspace c) := ⟨⟨e, he⟩, 0, fun h => he0 (congrArg Subtype.val h)⟩
  obtain ⟨x, hx, d, hd⟩ := jev (B.eigenspace c) ℂ (fun u => (T u).restrict (hT u)) fun u u' => LinearMap.ext fun x => Subtype.ext (hc u u' x.1 x.2)
  exact ⟨x.1, x.2, fun h => hx (Subtype.ext h), d, fun u => congrArg Subtype.val (hd u)⟩

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec
