import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.CuspFunctionPeriodicity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassicalCuspIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {n i : ℕ}

theorem cv {ι β : Type} [Fintype ι] [Fintype β] (b₀ : β) (hb : ∀ b, b = b₀) (h : (ι → ℝ) → ℂ) (N : ℝ) :
    ∫ t in Set.Icc (0 : ι → β → ℝ) fun _ _ => N, h (fun p => t p b₀) = ∫ x in Set.Icc (0 : ι → ℝ) fun _ => N, h x := by
  let _ : Unique β := ⟨⟨b₀⟩, hb⟩
  let E : (ι → β → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrRight fun _ : ι => MeasurableEquiv.funUnique β ℝ
  have mp : MeasurePreserving E volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.funUnique β ℝ) (volume : Measure (β → ℝ)) volume := by
      convert volume_preserving_funUnique β ℝ
    exact volume_preserving_pi (f := fun _ : ι => ⇑(MeasurableEquiv.funUnique β ℝ)) fun _ => h1
  rw [← mp.setIntegral_preimage_emb E.measurableEmbedding]
  have hs : E ⁻¹' (Set.Icc (0 : ι → ℝ) fun _ => N) = Set.Icc (0 : ι → β → ℝ) fun _ _ => N := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun p b => by rw [hb b]; exact h1 p, fun p b => by rw [hb b]; exact h2 p⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun p => h1 p b₀, fun p => h2 p b₀⟩
  rw [hs]
  rfl

theorem realComponent_integral_matrix (hq : ClassicalMaassForms.St_q0) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (σ : SpecialLinearGroup (Fin n) ℤ) : gr τ (specialLinearIntToAdelic σ) = integralToRealGL σ := by
  rw [(hq n τ e).2.2.2.2.2.1]
  apply Units.ext; ext a b
  simp [SpecialLinearGroup.mapGL]

theorem det_pos (g : GL (Fin n) ℝ) (x : Blk n i → ℝ) : 0 < (g * uni x * g⁻¹).val.det := by
  have e : g * uni x * g⁻¹ = (g * uni ((2 : ℝ)⁻¹ • x) * g⁻¹) * (g * uni ((2 : ℝ)⁻¹ • x) * g⁻¹) := by
    have : x = (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • x := by
      ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    conv_lhs => rw [this, BlockUnipotentElements.uni_add]
    group
  rw [e, Units.val_mul, det_mul]
  have h0 : (g * uni ((2 : ℝ)⁻¹ • x) * g⁻¹).val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  exact mul_self_pos.2 h0

theorem val_at (hq : ClassicalMaassForms.St_q0) (hy : St_y1) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (R : Set (Fin n)) (N : ℕ)
    (φ : GL (Fin n) ℝ → ℂ) (Φ : G ℚ n → ℂ) (hX : IsAdelicExtensionByZero τ R N φ Φ) (σ : SpecialLinearGroup (Fin n) ℤ) (y : G ℚ n) (hY : MemAdelicCongruenceGroup τ R N y)
    (x : Blk n i → ℝ) : Φ (specialLinearIntToAdelic σ * infinitePlaceEmbedding _ e (uni x) * (specialLinearIntToAdelic σ)⁻¹ * y) = φ (integralToRealGL σ * uni x * ((integralToRealGL σ)⁻¹ * gr τ y)) := by
  obtain ⟨-, hm, -, hj, -⟩ := hy n τ e R N
  rw [(hq n τ e).2.2.2.2.2.2, realComponent_integral_matrix hq τ e, hX.2.1 _ (hm _ _ (hj _ (det_pos _ _)) hY), map_mul, ((hq n τ e).1 _).1, mul_assoc]

theorem fin [AdeleTopologyProperties ℚ] (hI : TwistsAndSmoothing.RealBoxMeanFormula) (N : ℕ) (hN : N ≠ 0) (φ : GL (Fin n) ℝ → ℂ) (hcu : CuR N φ) (hi : 0 < i) (hi' : i < n)
    (b₀ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) (hb : ∀ b, b = b₀) (σ : SpecialLinearGroup (Fin n) ℤ) (g : GL (Fin n) ℝ)
    (F : (Blk n i → Ad ℚ) → ℂ) (hc : Continuous F) (hp : Per F)
    (hv : ∀ x z : Blk n i → Ad ℚ, (∀ j, pinf (z j) = 0 ∧ IsIntegralAdele₂ (z j)) → F (x + N • z) = F x)
    (ht : ∀ t : Blk n i → Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) → ℝ, F (fun p => infiniteInclusion (TwistsAndSmoothing.pt (t p))) = φ (integralToRealGL σ * uni (fun p => t p b₀) * g)) :
    avg F = 0 := by
  have h := hI ℚ (Blk n i) F N hN hc hp hv
  simp only [ht] at h
  rw [cv b₀ hb (fun x => φ (integralToRealGL σ * uni x * g)) N, hcu σ i hi hi' g] at h
  rcases mul_eq_zero.1 h.symm with h | h
  · exact absurd h (pow_ne_zero _ (Nat.cast_ne_zero.2 hN))
  · exact h

theorem avg_neg [AdeleTopologyProperties ℚ] {ι : Type} [Fintype ι] (hA : AdelicAverageProperties ℚ ι) (F : (ι → Ad ℚ) → ℂ) (hc : Continuous F) (hp : Per F) :
    avg (fun x => F (-x)) = avg F := by
  have h := hA.lin F (-1) hc hp
  have e : ∀ x : ι → Ad ℚ, ((-1 : GL ι ℚ).val.map (algebraMap ℚ (Ad ℚ))) *ᵥ x = -x := fun x => by
    rw [Units.val_neg, Units.val_one, Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _), neg_mulVec, one_mulVec]
  simp only [e] at h
  exact h

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.RealPlaceAdelicEmbedding → TwistsAndSmoothing.RealBoxMeanFormula → TwistsAndSmoothing.IntegerLevelIdeleExists → ClassicalMaassForms.St_q0 → RationalIntegralBasisUnipotent → St_y1 → St_loc → AdelisationConstantTermOfCuspidal := by
  intro hb hg hI hL hq hp hy hl _ n τ R N φ Φ hN hX hc hcu i hi hi' σ y hY
  obtain ⟨e, -⟩ := hg ℚ τ
  obtain ⟨s, b₀, hs, hb0, hu⟩ := hp τ e
  obtain ⟨⟨M, -, hM⟩, -⟩ := hL ℚ N hN
  have hB := hb.bas ℚ
  have hC := hb.cmp ℚ n
  have c1 := continuous_conjugatedUnipotentTranslate (i := i) Φ hc σ y
  have c2 := periodic_conjugatedUnipotentTranslate (i := i) Φ hX.1 σ y
  have c3 := fun x z => conjugatedUnipotentTranslate_add_smul (i := i) hB hC hy hl τ e R N φ Φ hX M hM σ y hY x z
  show avg (ConjugatedUnipotentTranslate Φ σ y) = 0
  rcases hs with rfl | rfl
  · refine fin hI N hN φ hcu hi hi' b₀ hb0 σ ((integralToRealGL σ)⁻¹ * gr τ y) _ c1 c2 c3 fun t => ?_
    show Φ _ = _
    rw [hu n i t, val_at hq hy τ e R N φ Φ hX σ y hY]
    simp only [one_mul]
  · rw [← avg_neg (hb.avg ℚ (Blk n i)) _ c1 c2]
    refine fin hI N hN φ hcu hi hi' b₀ hb0 σ ((integralToRealGL σ)⁻¹ * gr τ y) _ (c1.comp continuous_neg) ?_ ?_ fun t => ?_
    · intro ξ x
      have := c2 (-ξ) (-x)
      show ConjugatedUnipotentTranslate Φ σ y (-(ra ξ + x)) = ConjugatedUnipotentTranslate Φ σ y (-x)
      rw [← this]; congr 1
      ext p; simp [ra, add_comm]
    · intro x z hz
      have := c3 (-x) (-z) fun j => ⟨by simp [(hz j).1], fun v => by simpa using (hz j).2 v⟩
      show ConjugatedUnipotentTranslate Φ σ y (-(x + N • z)) = ConjugatedUnipotentTranslate Φ σ y (-x)
      rw [← this, smul_neg, neg_add]
    · have e1 : (-fun p => infiniteInclusion (TwistsAndSmoothing.pt (t p))) = fun p => (infiniteInclusion (TwistsAndSmoothing.pt ((-t) p)) : Ad ℚ) := by
        ext p : 1
        simp [TwistsAndSmoothing.pt, map_neg]
      show Φ (specialLinearIntToAdelic σ * uni (-fun p => infiniteInclusion (TwistsAndSmoothing.pt (t p))) * (specialLinearIntToAdelic σ)⁻¹ * y) = _
      rw [e1, hu n i (-t), val_at hq hy τ e R N φ Φ hX σ y hY]
      simp

end GeneralLinearForms.Proofs₂.ClassicalCuspIntegral
