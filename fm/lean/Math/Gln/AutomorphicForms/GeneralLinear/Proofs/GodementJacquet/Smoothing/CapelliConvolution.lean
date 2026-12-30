import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Smoothing.SmoothConvolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.GrowthLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V)
open GeneralLinearForms.GodementJacquet.SmoothingBound (int_ind)
open GeneralLinearForms.GodementJacquet.PolynomialVectorDensity (uf continuousAt_unitFun extendByZero_mul_eq_unitFun_mul)

variable {n : ℕ}

theorem continuous_wd_mul_right (h1 : ConverseTheoremPreliminaries.St_r1) : ∀ (w : List (Fin n × Fin n)) (f : GL (Fin n) ℝ → ℂ), IsSmoothOnRealGroup f →
    Continuous fun p : GL (Fin n) ℝ × GL (Fin n) ℝ => wd w (fun h => f (h * p.1)) p.2 := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro f hf; exact (h1 n f hf).1.comp (continuous_snd.mul continuous_fst)
  | append_singleton w p ih =>
    intro f hf
    have hs : ∀ i : Fin n × Fin n, IsSmoothOnRealGroup (wd [i] f) := fun i => ((h1 n f hf).2.2.2.1 i).1
    have e0 : ∀ X : GL (Fin n) ℝ, wd [p] (fun h => f (h * X)) =
        ∑ i : Fin n × Fin n, (((X.inv i.1 p.1 * X.val p.2 i.2 : ℝ) : ℂ)) • (fun h => wd [i] f (h * X)) := by
      intro X
      funext x
      rw [((h1 n f hf).2.2.2.1 p).2.2 X x, Finset.sum_apply, Fintype.sum_prod_type]
      rfl
    have e : (fun p' : GL (Fin n) ℝ × GL (Fin n) ℝ => wd (w ++ [p]) (fun h => f (h * p'.1)) p'.2) =
        fun p' => ∑ i : Fin n × Fin n, (((p'.1.inv i.1 p.1 * p'.1.val p.2 i.2 : ℝ) : ℂ)) * wd w (fun h => wd [i] f (h * p'.1)) p'.2 := by
      funext p'
      rw [GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness.wd_append, e0, (GeneralLinearForms.Proofs₂.PolynomialBoundProducts.wd_sum h1 Finset.univ _ _ fun i => (h1 n _ (hs i)).2.1 p'.1).2 w,
        Finset.sum_apply]
      rfl
    rw [e]
    refine continuous_finsetSum _ fun i _ => ?_
    refine (continuous_ofReal.comp (Continuous.mul ?_ ?_)).mul (ih _ (hs i))
    · exact ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_elem i.1 p.1 :
        Continuous fun p' : GL (Fin n) ℝ × GL (Fin n) ℝ => (p'.1⁻¹).val i.1 p.1)
    · exact (Units.continuous_val.comp continuous_fst).matrix_elem p.2 i.2

section
variable (h1 : ConverseTheoremPreliminaries.St_r1) {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) {β : V n → ℂ} (hβ : Cpt β)
include h1 hf hβ

theorem F_eq (x : V n) : (fun h => ex0 (fun y => f (h * y)) x * β x) = β x • fun h => f (h * uf x) := by
  funext h
  rw [extendByZero_mul_eq_unitFun_mul (fun y => f (h * y)) β hβ x, mul_comm]; rfl

theorem smo_ex0_translate_mul (x : V n) : IsSmoothOnRealGroup fun h => ex0 (fun y => f (h * y)) x * β x := by
  rw [F_eq h1 hf hβ]
  exact GeneralLinearForms.GodementJacquet.ConvolutionRealPlace.smooth_smul_function h1 ((h1 n f hf).2.1 _) _

theorem F_wd (w : List (Fin n × Fin n)) (x : V n) (h : GL (Fin n) ℝ) : wd w (fun h => ex0 (fun y => f (h * y)) x * β x) h =
    ex0 (fun X => wd w (fun h => f (h * X)) h) x * β x := by
  rw [F_eq h1 hf hβ, GeneralLinearForms.GodementJacquet.ConvolutionRealPlace.wd_smul h1 ((h1 n f hf).2.1 _), extendByZero_mul_eq_unitFun_mul _ β hβ x, mul_comm]; rfl

theorem F_cont (w : List (Fin n × Fin n)) :
    Continuous fun q : GL (Fin n) ℝ × V n => wd w (fun h => ex0 (fun y => f (h * y)) q.2 * β q.2) q.1 := by
  simp only [F_wd h1 hf hβ]
  exact cont_joint (fun h X => wd w (fun h => f (h * X)) h) ((continuous_wd_mul_right h1 w f hf).comp continuous_swap) hβ

theorem F_bd (w : List (Fin n × Fin n)) (C : ℝ) : ∃ b : V n → ℝ, Integrable b (muM (volume : Measure ℝ) n n) ∧
    ∀ x g, HasEntriesBoundedBy C g → ‖wd w (fun h => ex0 (fun y => f (h * y)) x * β x) g‖ ≤ b x := by
  obtain ⟨M, hM⟩ := ((isCompact_setOf_bn (n := n) C).prod hβ.2.1).exists_bound_of_continuousOn (F_cont h1 hf hβ w).continuousOn
  obtain ⟨R, hR⟩ := hβ.2.1.isBounded.subset_closedBall (0 : V n)
  refine ⟨_, int_ind (max M 0) R, fun x g hg => ?_⟩
  by_cases hx : x ∈ tsupport β
  · rw [Set.indicator_of_mem (hR hx), mul_one]
    exact (hM (g, x) ⟨hg, hx⟩).trans (le_max_left _ _)
  · rw [F_wd h1 hf hβ, image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
    exact mul_nonneg (le_max_right _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)

theorem wordDeriv_convolution_eq_integral (hdui : DifferentiationUnderIntegralGL) : IsSmoothOnRealGroup (fun h => ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n) ∧
    ∀ w h, wd w (fun h => ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n) h =
      ∫ x, wd w (fun h => ex0 (fun y => f (h * y)) x * β x) h ∂muM volume n n :=
  hdui n (V n) (muM (volume : Measure ℝ) n n) (fun x h => ex0 (fun y => f (h * y)) x * β x) (smo_ex0_translate_mul h1 hf hβ)
    (fun w _ => ((F_cont h1 hf hβ w).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (F_bd h1 hf hβ)

theorem F_int (w : List (Fin n × Fin n)) (h : GL (Fin n) ℝ) :
    Integrable (fun x => wd w (fun h => ex0 (fun y => f (h * y)) x * β x) h) (muM (volume : Measure ℝ) n n) := by
  obtain ⟨C, -, hC⟩ := GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness.exists_bn_of_isCompact (isCompact_singleton (x := h))
  obtain ⟨b, hb, hb'⟩ := F_bd h1 hf hβ w C
  exact hb.mono' ((F_cont h1 hf hβ w).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x => hb' x h (hC h rfl))

theorem cap_convolution (hdui : DifferentiationUnderIntegralGL) (hc : CapelliCommutesRightTranslation) (hi : CapelliAsIteratedDerivatives) (u l : ℂ) (he : ∀ x, capelli (MonoidHom.id _) u f x = l * f x)
    (h : GL (Fin n) ℝ) : capelli (MonoidHom.id _) u (fun h => ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n) h =
      l * ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n := by
  obtain ⟨s, c, hs⟩ := hi n u
  have key := wordDeriv_convolution_eq_integral h1 hf hβ hdui
  rw [hs _ key.1 h]
  simp only [key.2]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun w _ => (F_int h1 hf hβ w h).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ∑ w ∈ s, c w * wd w (fun h => ex0 (fun y => f (h * y)) x * β x) h = l * (ex0 (fun y => f (h * y)) x * β x)
  rw [← hs _ (smo_ex0_translate_mul h1 hf hβ x) h]
  have e2 : capelli (MonoidHom.id _) u (β x • fun h => f (h * uf x)) h = β x * capelli (MonoidHom.id _) u (fun h => f (h * uf x)) h := by
    rw [hs _ (GeneralLinearForms.GodementJacquet.ConvolutionRealPlace.smooth_smul_function h1 ((h1 n f hf).2.1 _) _) h, hs _ ((h1 n f hf).2.1 _) h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [GeneralLinearForms.GodementJacquet.ConvolutionRealPlace.wd_smul h1 ((h1 n f hf).2.1 _)]
    show c w * (β x * _) = _
    ring
  rw [F_eq h1 hf hβ, e2, hc n f u h (uf x) hf, he, extendByZero_mul_eq_unitFun_mul (fun y => f (h * y)) β hβ x]
  ring
end

end GeneralLinearForms.GodementJacquet.ConvolutionSmoothness
