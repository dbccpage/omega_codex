import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.LinearChangeOfVariables

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.HaarLinearChangeOfVariables
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.GodementJacquet.LocalFieldLinearChange

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem md0 (x : 𝕜) : 0 ≤ md x := by unfold md; positivity
theorem modulus_pos_of_ne {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.mpr h) _
theorem mdm (x y : 𝕜) : md (x * y) = md x * md y := by simp [md, mul_pow]
theorem md1 : md (1 : 𝕜) = 1 := by simp [md]
theorem modulus_prod {ι : Type} (s : Finset ι) (D : ι → 𝕜) : md (∏ i ∈ s, D i) = ∏ i ∈ s, md (D i) := by
  unfold md; rw [norm_prod, Finset.prod_pow]

theorem diag_map {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure 𝕜) [SigmaFinite μ]
    (hs : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) {D : ι → 𝕜} (h : det (diagonal D) ≠ 0) :
    ENNReal.ofReal (md (det (diagonal D))) • (Measure.pi fun _ : ι => μ).map (diagonal D *ᵥ ·) = Measure.pi fun _ => μ := by
  have hD : ∀ i, D i ≠ 0 := by
    intro i
    simp only [det_diagonal, Ne] at h
    exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  refine (Measure.pi_eq fun s hs' => ?_).symm
  rw [Measure.smul_apply, Measure.map_apply (cont_mulVec _).measurable (MeasurableSet.univ_pi hs')]
  have e1 : ((diagonal D *ᵥ ·) ⁻¹' Set.pi univ s) = Set.pi univ fun i => (D i * ·) ⁻¹' s i := by
    ext f
    simp [mulVec_diagonal]
  have B : ∀ i, ENNReal.ofReal (md (D i)) * μ ((D i * ·) ⁻¹' s i) = μ (s i) := by
    intro i
    rw [← Measure.map_apply (measurable_const_mul _) (hs' i), hs _ (hD i), Measure.smul_apply, smul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (md0 _), mul_inv_cancel₀ (modulus_pos_of_ne (hD i)).ne',
      ENNReal.ofReal_one, one_mul]
  rw [e1, Measure.pi_pi, smul_eq_mul, det_diagonal, modulus_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => md0 (D i), ← Finset.prod_mul_distrib]
  simp only [B]

theorem diag_map' {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure 𝕜) [SigmaFinite μ]
    (hs : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) {D : ι → 𝕜} (h : det (diagonal D) ≠ 0) :
    (Measure.pi fun _ : ι => μ).map (diagonal D *ᵥ ·) = ENNReal.ofReal (md (det (diagonal D)))⁻¹ • Measure.pi fun _ => μ := by
  conv_rhs => rw [← diag_map μ hs h]
  have hp : 0 < md (det (diagonal D)) := modulus_pos_of_ne h
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]

theorem vec_map {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure 𝕜) [SigmaFinite μ] [μ.IsAddRightInvariant]
    (hs : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) (M : Matrix ι ι 𝕜) (hM : det M ≠ 0) :
    (Measure.pi fun _ : ι => μ).map (M *ᵥ ·) = ENNReal.ofReal (md (det M))⁻¹ • Measure.pi fun _ => μ := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    exact diag_map' μ hs hD
  · intro t
    rw [(measurePreserving_transvection_mulVec₂ μ t).map_eq, TransvectionStruct.det, md1, inv_one, ENNReal.ofReal_one, one_smul]
  · intro A B hA hB IHA IHB
    have e : (fun x => (A * B) *ᵥ x) = (fun x => A *ᵥ x) ∘ (fun x => B *ᵥ x) := by
      funext x; simp [mulVec_mulVec]
    rw [e, ← Measure.map_map (cont_mulVec A).measurable (cont_mulVec B).measurable, IHB, Measure.map_smul _ (cont_mulVec A).measurable.aemeasurable, IHA,
      smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 (md0 _)), det_mul, mdm, mul_inv, mul_comm]

theorem main : ArchimedeanWhittakerIntegrals.St_sc → ArchimedeanRankinSelberg.St_lin := by
  intro hsc 𝕜 _ _ _ μ hμ n l
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hvec : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : Matrix ι ι 𝕜), g.det ≠ 0 →
      (Measure.pi fun _ : ι => μ).map (g *ᵥ ·) = ENNReal.ofReal (md g.det)⁻¹ • Measure.pi fun _ => μ :=
    fun ι _ _ g hg => vec_map μ (hsc 𝕜 μ hμ) g hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sing_null μ n
  · exact tr_mp μ
  · intro g
    have hg : g.val.det ≠ 0 := g.isUnit.map Matrix.detMonoidHom |>.ne_zero
    have e : (fun x : Fin n → Fin l → 𝕜 => of.symm (g.val * of x)) =
        (fun (z : Fin l → Fin n → 𝕜) a b => z b a) ∘ ((fun y b => g.val *ᵥ y b) ∘ (fun (x : Fin n → Fin l → 𝕜) b a => x a b)) := by
      funext x a b
      simp [Matrix.mul_apply, mulVec, dotProduct]
    have hR : Measurable (fun (y : Fin l → Fin n → 𝕜) b => g.val *ᵥ y b) :=
      measurable_pi_lambda fun b => (cont_mulVec _).measurable.comp (measurable_pi_apply b)
    rw [e, ← Measure.map_map (tr_mp μ).measurable (hR.comp (tr_mp μ).measurable),
      ← Measure.map_map hR (tr_mp μ).measurable]
    show Measure.map _ (Measure.map _ (Measure.map _ (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin l => μ))) = _
    rw [(tr_mp μ).map_eq, rows_map' _ _ (cont_mulVec _).measurable _ (inv_nonneg.2 (md0 _)) (hvec _ _ hg),
      Measure.map_smul _ (tr_mp μ).measurable.aemeasurable, (tr_mp μ).map_eq, Fintype.card_fin]
    rfl
  · intro g
    have hg : g.val.transpose.det ≠ 0 := by
      rw [det_transpose]; exact g.isUnit.map Matrix.detMonoidHom |>.ne_zero
    have e : (fun x : Fin n → Fin l → 𝕜 => of.symm (of x * g.val)) = (fun x a => g.val.transpose *ᵥ x a) := by
      funext x a b
      simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    rw [e]
    show Measure.map _ (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin l => μ) = _
    rw [rows_map' _ _ (cont_mulVec _).measurable _ (inv_nonneg.2 (md0 _)) (hvec _ _ hg), det_transpose,
      Fintype.card_fin]
    rfl

end GeneralLinearForms.Proofs₂.HaarLinearChangeOfVariables
