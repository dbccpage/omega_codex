import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.DiagonalAndTransvections

open MeasureTheory Matrix Set
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalFieldLinearChange

variable {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

theorem vec_map {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure K) [SigmaFinite μ] [μ.IsAddRightInvariant]
    (hs : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) (M : Matrix ι ι K) (hM : det M ≠ 0) :
    (Measure.pi fun _ : ι => μ).map (M *ᵥ ·) = ENNReal.ofReal ‖det M‖⁻¹ • Measure.pi fun _ => μ := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    exact diag_map' μ hs hD
  · intro t
    rw [(measurePreserving_transvection_mulVec₂ μ t).map_eq, TransvectionStruct.det, norm_one, inv_one, ENNReal.ofReal_one, one_smul]
  · intro A B hA hB IHA IHB
    have e : (fun x => (A * B) *ᵥ x) = (fun x => A *ᵥ x) ∘ (fun x => B *ᵥ x) := by
      funext x; simp [mulVec_mulVec]
    rw [e, ← Measure.map_map (cont_mulVec A).measurable (cont_mulVec B).measurable, IHB, Measure.map_smul _ (cont_mulVec A).measurable.aemeasurable, IHA,
      smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _)), det_mul, norm_mul, mul_inv, mul_comm]

theorem rows_map {ι α : Type} [Fintype ι] [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] (f : α → α)
    (hf : Measurable f) (c : ℝ≥0) (h : ν.map f = c • ν) :
    (Measure.pi fun _ : ι => ν).map (fun x i => f (x i)) = c ^ Fintype.card ι • Measure.pi fun _ : ι => ν := by
  have hF : Measurable (fun (x : ι → α) i => f (x i)) := measurable_pi_lambda fun i => hf.comp (measurable_pi_apply i)
  have h1 : (Measure.pi fun _ : ι => ν).map (fun x i => f (x i)) = Measure.pi fun _ : ι => c • ν := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hF (MeasurableSet.univ_pi hs)]
    have e : ((fun (x : ι → α) i => f (x i)) ⁻¹' Set.pi univ s) = Set.pi univ fun i => f ⁻¹' s i := by
      ext x; simp
    rw [e, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.map_apply hf (hs i), h]
  rw [h1]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ENNReal.coe_pow]

theorem tr_mp {α β : Type} [Fintype α] [Fintype β] (ν : Measure K) [SigmaFinite ν] :
    MeasurePreserving (fun (x : α → β → K) b a => x a b) (Measure.pi fun _ : α => Measure.pi fun _ : β => ν)
      (Measure.pi fun _ : β => Measure.pi fun _ : α => ν) := by
  have hT : Measurable (fun (x : α → β → K) b a => x a b) := by fun_prop
  refine ⟨hT, ?_⟩
  refine (Measure.pi_eq_generateFrom (C := fun _ => Set.pi univ '' Set.pi univ fun _ => {s : Set K | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn) fun s hs => ?_).symm
  choose t ht hst using hs
  have hm : ∀ b a, MeasurableSet (t b a) := fun b a => ht b a (mem_univ a)
  have e : ((fun (x : α → β → K) b a => x a b) ⁻¹' Set.pi univ s) = Set.pi univ fun a => Set.pi univ fun b => t b a := by
    ext x; simp [← hst]; exact forall_comm
  rw [Measure.map_apply hT (MeasurableSet.univ_pi fun b => by rw [← hst b]; exact MeasurableSet.univ_pi (hm b)), e,
    Measure.pi_pi]
  simp_rw [Measure.pi_pi, ← hst, Measure.pi_pi]
  exact Finset.prod_comm

theorem measurePreserving_uncurry_pi {α β : Type} [Fintype α] [Fintype β] (ν : Measure K) [SigmaFinite ν] :
    MeasurePreserving (fun (x : α → β → K) (p : α × β) => x p.1 p.2) (Measure.pi fun _ : α => Measure.pi fun _ : β => ν)
      (Measure.pi fun _ : α × β => ν) := by
  have hU : Measurable (fun (x : α → β → K) (p : α × β) => x p.1 p.2) := by fun_prop
  refine ⟨hU, (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : ((fun (x : α → β → K) (p : α × β) => x p.1 p.2) ⁻¹' Set.pi univ s) =
      Set.pi univ fun a => Set.pi univ fun b => s (a, b) := by
    ext x; simp [Prod.forall]
  rw [Measure.map_apply hU (MeasurableSet.univ_pi hs), e, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : α × β => ν (s p))).symm

end GeneralLinearForms.GodementJacquet.LocalFieldLinearChange
