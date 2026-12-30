import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.ClassSubspace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg Space
open GeneralLinearForms.ClassicalMaassForms (tw)
namespace Span

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def F (e v : G k n → ℂ) (g : G k n) : ℂ := ∫ x, e x * v (x * g) ∂mu0 k n

theorem F_cont {e : G k n → ℂ} (he : Integrable e (mu0 k n)) (v : AdelicBoundedContinuous k n) : Continuous (F e v) :=
  haveI : FirstCountableTopology (G k n) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  continuous_of_dominated (fun g => he.1.mul (v.continuous.comp (continuous_mul_const g)).aestronglyMeasurable)
    (fun g => .of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _)) (he.norm.mul_const ‖v‖)
    (.of_forall fun x => continuous_const.mul (v.continuous.comp (continuous_const_mul _)))

theorem F_T [IsFiniteMeasure (mu0 k n)] {e : G k n → ℂ} (he : Integrable e (mu0 k n)) {M α} (K : KernelsHeckeCharacters.Ker M α) (v : AdelicBoundedContinuous k n) : F e (T K v) = cv α (F e v) := by
  funext g
  have hf : Integrable (Function.uncurry fun x y : G k n => e x * (α y : ℂ) * v (x * (g * y))) ((mu0 k n).prod Measure.haar) :=
    (he.mul_prod (kernel_integrable K)).mul_bdd (c := ‖v‖) (v.continuous.measurable.comp (measurable_fst.mul (measurable_snd.const_mul g))).aestronglyMeasurable
      (.of_forall fun z => v.norm_coe_le_norm _)
  have := integral_integral_swap hf
  simp only [F, T_eq, ConverseTheoremPreliminaries.cv, ← integral_const_mul]
  simpa only [mul_assoc, mul_left_comm (e _)] using this

theorem orth (H : St_space) (f : Form k) (hZ : IsPositiveScalarInvariant f.φ) (ψ φ : AdelicBoundedContinuous k f.n) (hψ : InCuspidalClass f ψ) (hφ : V f φ) {e : G k f.n → ℂ} (he : Integrable e (mu0 k f.n))
    (Λ : AdelicBoundedContinuous k f.n →L[ℂ] ℂ) (hΛ : ∀ v, Λ v = F e v 1) (h0 : F e ψ = 0) : Λ φ = 0 := by
  have b := s_converseTheoremPreliminaries_St_base
  have := (slice_measure_integration k _ f.pos).1
  obtain ⟨η, h1, h2⟩ := cen f
  have CZ : ∀ w, V f w → IsCuspidalFunction₂ w ∧ IsPositiveScalarInvariant w := fun w hw => by
    rcases hw with rfl | hw
    · exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ => by simp [avg]⟩, fun _ _ => rfl⟩
    · obtain ⟨g, hg⟩ := Function.ne_iff.1 f.cusp.ne
      refine ⟨(b.cusp k f.n w).1 hw.1, fun x y => ?_⟩
      rw [h2 w hw, mul_right_cancel₀ hg (((h1 _ g).symm.trans (hZ x g)).trans (one_mul _).symm), one_mul]
  by_contra n0
  obtain ⟨U, hU, hU'⟩ := s_KernelsHeckeCharacters_St_nz k f.n (F e φ) 1 (F_cont he φ) (by rwa [← hΛ])
  obtain ⟨M, α, hM, K, hα⟩ := s_KernelsHeckeCharacters_St_ker k f.n U hU
  obtain ⟨W, hc, hW⟩ := sub f hM
  have TV : ∀ v : AdelicBoundedContinuous k f.n, V f v → T K v ∈ W := fun v hv => (hW _).2 (((H k f).2 M hM).2 α v K hv)
  obtain ⟨p, hp, hp'⟩ := global_archimedean_vectors_aux_two k f.n M α W Λ f.pos K hc fun w hw =>
    ⟨(CZ w ((hW w).1 hw).1).1, (CZ w ((hW w).1 hw).1).2, _, TV w ((hW w).1 hw).1, T_eq K w⟩
  have pV := ((hW p).1 hp).1
  have R : ∀ v : AdelicBoundedContinuous k f.n, V f v → ip v (T K p) = cv α (cv α (cv α (F e v))) 1 := fun v hv => by
    rw [← F_T he K, ← F_T he K, ← F_T he K, ← hΛ, ← hp' _ (TV v hv) _ rfl]
    exact (GeneralLinearForms.Proofs₂.ArchimedeanVectorRealisation.sym s_KernelsHeckeCharacters_St_sa2 f.pos K v p (CZ v hv).1.1 (CZ v hv).2 (CZ p pV).1.1 (CZ p pV).2).symm
  rcases ((hW _).1 (TV p pV)).1 with e0 | c
  · exact hU' M α K hα (by rw [← R φ hφ, e0]; simp [ip])
  · obtain ⟨x, hx⟩ := s_ClassAdmissibility_St_no k f ψ _ hψ c
    have z : cv α (0 : G k f.n → ℂ) = 0 := by funext g; simp [ConverseTheoremPreliminaries.cv]
    have e1 : F e (RightTranslationOperator₂ x ψ) = 0 := funext fun g => Eq.trans (by simp only [F, ← mul_assoc]; rfl) (congrFun h0 (g * x))
    refine hx ((R (RightTranslationOperator₂ x ψ) (.inr (s_ClassAdmissibility_St_clX k f ψ x hψ))).trans ?_)
    rw [e1, z, z, z]; rfl

theorem core (H : St_space) (f : Form k) (hZ : IsPositiveScalarInvariant f.φ) (ψ w : G k f.n → ℂ) (hψ : InCuspidalClass f ψ) (hw : V f w) (δ : ℝ) (hδ : 0 < δ) :
    ∃ v ∈ Submodule.span ℂ (Set.range fun x : G k f.n => fun g => ψ (g * x)), nm (w - v) < δ := by
  have := (slice_measure_integration k _ f.pos).1
  obtain ⟨ψ, rfl⟩ := exists_boundedContinuous_of_cuspForm hψ.1
  obtain ⟨w, -, rfl, -⟩ := toB hw
  let L : AdelicBoundedContinuous k f.n →L[ℂ] Lp ℂ 2 (mu0 k f.n) := BoundedContinuousFunction.toLp 2 (mu0 k f.n) ℂ
  let P : Submodule ℂ (Lp ℂ 2 (mu0 k f.n)) := (Submodule.span ℂ (Set.range fun x => RightTranslationOperator₂ x ψ)).map L.toLinearMap
  have m : L w ∈ P.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro u hu
    have iu : Integrable (fun x => conj (u x)) (mu0 k f.n) := Complex.conjCLE.toContinuousLinearMap.integrable_comp ((Lp.memLp u).integrable one_le_two)
    have e : ∀ v : AdelicBoundedContinuous k f.n, inner ℂ u (L v) = F (fun x => conj (u x)) v 1 := fun v => by
      rw [L2.inner_def]
      refine integral_congr_ae ((BoundedContinuousFunction.coeFn_toLp 2 (mu0 k f.n) ℂ v).mono fun x hx => ?_)
      beta_reduce
      rw [show L v x = v x from hx, mul_one, RCLike.inner_apply, mul_comm]
    refine orth H f hZ ψ w hψ hw iu ((innerSL ℂ u).comp L) e (funext fun x => ?_)
    refine Eq.trans ?_ ((e (RightTranslationOperator₂ x ψ)).symm.trans ((Submodule.mem_orthogonal' _ _).1 hu _ ⟨_, Submodule.subset_span ⟨x, rfl⟩, rfl⟩))
    simp only [F, mul_one]; rfl
  obtain ⟨_, ⟨v, hv, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 m δ hδ
  refine ⟨v, ?_, ?_⟩
  · clear hd
    induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨x, rfl⟩ := h; exact Submodule.subset_span ⟨x, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul c _ _ a => exact Submodule.smul_mem _ c a
  · have e := GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness.nsq (mu0 k f.n) (w - v)
    refine lt_of_eq_of_lt ?_ hd
    rw [dist_eq_norm, show L w - L.toLinearMap v = L (w - v) from (map_sub L w v).symm, ← Real.sqrt_sq (norm_nonneg _)]
    exact congrArg _ e.symm

end Span

theorem s_dense : St_dense := by
  rintro H k _ _ _ ⟨n, pos, φ, hφ⟩ ψ w hψ hw δ hδ
  obtain ⟨u, hu⟩ := s_ClassicalMaassForms_twistFixedByPositiveScalars k ⟨n, pos, φ, hφ⟩
  have E := s_ClassicalMaassForms_St_Etw k n
  have hφ' := (E u φ).2.2.2.1 hφ
  obtain ⟨v, hv, hd⟩ := Span.core H ⟨n, pos, tw u φ, hφ'⟩ hu (tw u ψ) (tw u w) (cl_tw s_ClassicalMaassForms_St_Etw u pos φ hφ hφ' ψ hψ)
    (hw.imp (fun e => by rw [e]; exact funext fun g => zero_mul _) (cl_tw s_ClassicalMaassForms_St_Etw u pos φ hφ hφ' w)) δ hδ
  refine ⟨tw (-u) v, ?_, ?_⟩
  · clear hd
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      convert Submodule.smul_mem _ (exp (u * lnd x * I)) (Submodule.subset_span (Set.mem_range_self (f := fun x g => ψ (g * x)) x)) using 1
      funext g
      simp only [ClassicalMaassForms.tw, Pi.smul_apply, smul_eq_mul, GeneralLinearForms.Proofs₂.MaassDeterminantTwist.logNormDet_mul₃ (s_converseTheoremPreliminaries_St_base.ln k)]
      rw [mul_assoc, ← Complex.exp_add, mul_comm]
      congr 2
      push_cast
      ring
    | zero => convert Submodule.zero_mem _ using 1; exact funext fun g => zero_mul _
    | add _ _ _ _ a b => convert add_mem a b using 1; exact funext fun g => add_mul _ _ _
    | smul c _ _ a => convert Submodule.smul_mem _ c a using 1; exact funext fun g => mul_assoc _ _ _
  · refine lt_of_eq_of_lt ?_ hd
    have e : w - tw (-u) v = tw (-u) (tw u w - v) := by
      conv_lhs => rw [← (E u w).2.2.1]
      exact funext fun g => (sub_mul _ _ _).symm
    unfold nm
    simp only [e, (E (-u) _).2.1]

end GeneralLinearForms.Link.A
