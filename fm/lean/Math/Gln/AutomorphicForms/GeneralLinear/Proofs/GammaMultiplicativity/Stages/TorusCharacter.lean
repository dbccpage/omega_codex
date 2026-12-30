import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.ValuationMorphism

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaTorusCharacterStage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem listCharacter_mul_rpow_eq_one (B : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k} (hL : IsUniformiserAndLevel v ϖ t) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (j : ℕ) (r : ℝ)
    (x : (v.adicCompletion k)ˣ) (hx : ‖x.val - 1‖ ≤ ‖t‖) : chL L j x * ((‖x.val‖ ^ r : ℝ) : ℂ) = 1 := by
  have h1 : ‖x.val‖ = 1 := n1 B (hx.trans_lt hL.2.2)
  have h2 : (L.getD j (1, 1)).1.1 x = 1 := (L.getD j (1, 1)).1.2.2 x hx
  simp only [List.getD_eq_getElem?_getD] at h2
  simp [chL, chX, chU, cx, h1, h2]

theorem sph (hlc : AdicCompletionProperMeasure) (B : AdeleComponentProperties k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] : (μ {x : v.adicCompletion k | ‖x‖ = 1}).toReal ≠ 0 := by
  have := (hlc k v).1
  refine ENNReal.toReal_ne_zero.2 ⟨?_, ?_⟩
  · have h1 : Metric.ball (1 : v.adicCompletion k) 1 ⊆ {x : v.adicCompletion k | ‖x‖ = 1} := fun x hx => n1 B (by simpa [dist_eq_norm] using hx)
    exact ((Metric.measure_ball_pos μ _ one_pos).trans_le (measure_mono h1)).ne'
  · have h1 : {x : v.adicCompletion k | ‖x‖ = 1} ⊆ Metric.closedBall 0 1 := fun x hx => by simpa using le_of_eq hx
    exact ((measure_mono h1).trans_lt measure_closedBall_lt_top).ne

theorem core (hlc : AdicCompletionProperMeasure) (B : AdeleComponentProperties k) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}
    (hL : IsUniformiserAndLevel v ϖ t) (i : ℕ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (hF : F ≠ 0) (hs : ∀ τ, ∃ s : ℂ, ∀ g, F (ai n i τ * g) = s * F g)
    (h1 : ∀ τ : (v.adicCompletion k)ˣ, ‖τ.val - 1‖ ≤ ‖t‖ → ∀ g, F (ai n i τ * g) = F g) :
    ∃ ξ : CharactersOfLevelTrivialAt v ϖ t, ¬ ∀ g, ∃ k₀, ∀ j ≥ k₀, torusCharacterCoeff v μ ξ i F g j = 0 := by
  obtain ⟨g₀, hg⟩ : ∃ g₀, F g₀ ≠ 0 := by
    by_contra h; push Not at h; exact hF (funext h)
  choose s hs using hs
  have s1 : s 1 = 1 := by
    have := hs 1 g₀
    rw [singleEntryDiagonal_one_eq_one, one_mul] at this
    exact (mul_right_cancel₀ hg (by rw [one_mul]; exact this)).symm
  have sm : ∀ a b, s (a * b) = s a * s b := fun a b => by
    have := hs (a * b) g₀
    rw [GeneralLinearForms.Proofs₂.L_k37.singleEntryDiagonal_mul hm, mul_assoc, hs, hs, ← mul_assoc] at this
    exact (mul_right_cancel₀ hg this).symm
  let χ₀ : (v.adicCompletion k)ˣ →* ℂ := ⟨⟨s, s1⟩, sm⟩
  have hχ : ∀ x, ((χ₀.toHomUnits x : ℂˣ) : ℂ) = s x := fun x => rfl
  obtain ⟨ξ, hξ⟩ := label B hL χ₀.toHomUnits fun x hx => by
    apply Units.ext
    rw [hχ, Units.val_one]
    have := hs x g₀
    rw [h1 x hx] at this
    exact (mul_right_cancel₀ hg (by rw [one_mul]; exact this)).symm
  refine ⟨ξ, fun h => ?_⟩
  obtain ⟨k₀, hk⟩ := h g₀
  have hv := hk k₀ le_rfl
  have hρ : s ϖ ≠ 0 := by rw [← hχ]; exact Units.ne_zero _
  have key : torusCharacterCoeff v μ ξ i F g₀ k₀ = s ϖ ^ k₀ * F g₀ := by
    unfold torusCharacterCoeff
    have hS : MeasurableSet {x : v.adicCompletion k | ‖x‖ = 1} := (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [setIntegral_congr_fun (g := fun _ => s ϖ ^ k₀ * F g₀) hS, setIntegral_const]
    · rw [Measure.real, Complex.real_smul, mul_comm, mul_div_assoc, div_self (by exact_mod_cast sph hlc B μ), mul_one]
    · intro x hx
      have hx0 : x ≠ 0 := GeneralLinearForms.Proofs₂.L_k37.ne0 hx
      have hu := hξ (Units.mk0 x hx0) hx
      have e1 : cx v ξ.1⁻¹ (Units.mk0 x hx0) * s (Units.mk0 x hx0) = 1 := by
        rw [← hχ, ← hu]
        simp [cx]
      have e2 : s (ϖ ^ k₀) = s ϖ ^ k₀ := map_pow χ₀ ϖ k₀
      simp only [e0, dif_neg hx0]
      rw [hs, sm, e2]
      linear_combination (s ϖ ^ k₀ * F g₀) * e1
  rw [key] at hv
  exact (mul_ne_zero (pow_ne_zero _ hρ) hg) hv

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → IwahoriForms.LocalCharactersFiniteUnitary → PenultimateStageCentralCharacter := by
  intro hlc hb _ hm _ k _ _ _ _ v μ _ ϖ t f φ c₀ i h L F c hL hcl hz P
  have B := hb k
  obtain ⟨hφ, -⟩ := hcl
  have hc : ∀ (x : (v.adicCompletion k)ˣ) (c : ℂ), (∀ y, φ (y * finitePlaceEmbedding v (blockScalarDiagonal f.n x)) = c * φ y) → ∀ g, F (blockScalarDiagonal f.n x * g) = c * F g := fun x c hx g => by
    rw [GeneralLinearForms.Proofs₂.ScalarMatricesCentral.scalarMatrix_mul_comm₉]; exact eigen_translate_of_relations P.rel _ c hx g
  refine core hlc B hm μ hL i F P.ne (fun τ => ?_) fun τ hτ g => ?_
  · obtain ⟨c, hx⟩ := cuspForm_central_eigen (v := v) hφ τ
    refine ⟨c * (∏ j : Fin f.n, chL L j ((fun j : Fin f.n => if j.val < i then τ⁻¹ else 1) j) * ((‖((fun j : Fin f.n => if j.val < i then τ⁻¹ else 1) j).val‖ ^ (((f.n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)), fun g => ?_⟩
    rw [ai_eq_dia_mul_diagonal h, mul_assoc, hc τ c hx, P.ty.tor _ g (fun j hj => by simp [not_lt.2 hj]), mul_assoc]
  · rw [ai_eq_dia_mul_diagonal h, mul_assoc, hc τ 1 (fun y => by rw [hz τ hτ, one_mul]), one_mul, P.ty.tor _ g (fun j hj => by simp [not_lt.2 hj]), Finset.prod_eq_one, one_mul]
    intro j _
    refine listCharacter_mul_rpow_eq_one B hL L j _ _ ?_
    split_ifs
    · have h1 : ‖τ.val‖ = 1 := n1 B (hτ.trans_lt hL.2.2)
      have : (τ⁻¹ : (v.adicCompletion k)ˣ).val - 1 = -(τ⁻¹ : (v.adicCompletion k)ˣ).val * (τ.val - 1) := by
        rw [mul_sub, neg_mul, Units.inv_mul]; ring
      rw [this, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, h1]; simpa using hτ
    · simp

end GeneralLinearForms.Proofs₂.GammaTorusCharacterStage
