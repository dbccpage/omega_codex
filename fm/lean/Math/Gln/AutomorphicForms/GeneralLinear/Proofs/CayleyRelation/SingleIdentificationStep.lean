import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleySingleIdentificationStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem sS_ne_zero_of_isUnit (hs : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) {x : EE k} (hx : IsUnit x) : sS σ x ≠ 0 := by
  obtain ⟨u, rfl⟩ := hx
  intro h0
  have h1 := (hs k σ).2.1 u.val u.inv
  rw [u.val_inv, (hs k σ).1, h0, zero_mul] at h1
  exact one_ne_zero h1

theorem sP_ne_zero_of_isUnit (hs : DeterminantOperators.EmbeddingRingMapSection) (t : (k →+* ℂ) → ℕ) {x : EE k} (hx : IsUnit x) : sP t x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun σ _ => pow_ne_zero _ (sS_ne_zero_of_isUnit hs σ hx)

theorem sP_add_single_one (t : (k →+* ℂ) → ℕ) (σ : k →+* ℂ) (x : EE k) : sP (t + Pi.single σ 1) x = sP t x * sS σ x := by
  simp only [sP, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single σ]
  · simp
  · intro τ _ hτ; simp [Pi.single_eq_of_ne hτ]
  · intro h; exact absurd (Finset.mem_univ σ) h

theorem det_unit (y : G k n) : IsUnit (glInfiniteComponent y).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (glInfiniteComponent y).isUnit

theorem continuous_embeddingProduct (hs : DeterminantOperators.EmbeddingRingMapSection) (t : (k →+* ℂ) → ℕ) : Continuous (sP t : EE k → ℂ) :=
  continuous_finset_prod _ fun σ _ => ((hs k σ).2.2.2.1).pow _

variable [AdeleTopologyProperties k]

def gf (M : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℂ) (Φ : G k n → ℂ) (w : ℂ) (t : (k →+* ℂ) → ℕ) : G k n → ℂ :=
  (LocalZetaFunction.AdelicPrincipalCongruenceSet n M).indicator fun y => b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * Φ y * exp (w * lnd y) / sP t (glInfiniteComponent y).val.det

theorem vec_cont (hc : AdelicAnalysis.St_cmp) : Continuous fun y : G k n => MatrixZetaIntegrals.vec (glInfiniteComponent y).val := by
  have h1 : Continuous fun y : G k n => (glInfiniteComponent y).val := Units.continuous_val.comp (hc k n).cont.1
  refine continuous_pi fun i => ?_
  exact (continuous_apply _).comp ((continuous_apply _).comp h1)

theorem continuous_gf (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (hs : DeterminantOperators.EmbeddingRingMapSection) (hd : CayleyRelation.FinitePartSetClopenCompact) (M : (Ad k)ˣ) {b : (Fin (n * n) → EE k) → ℂ} (hb : Continuous b) {Φ : G k n → ℂ} (hΦ : Continuous Φ) (w : ℂ)
    (t : (k →+* ℂ) → ℕ) : Continuous (gf M b Φ w t) := by
  have hcl := (hd k n M ∅).1
  have h1 : Continuous fun y : G k n => (glInfiniteComponent y).val := Units.continuous_val.comp (hc k n).cont.1
  have hlnd : Continuous fun y : G k n => lnd y := (hl k).cont.comp GeneralLinearGroup.continuous_det
  have hf : Continuous fun y : G k n => b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * Φ y * exp (w * lnd y) / sP t (glInfiniteComponent y).val.det := by
    refine Continuous.div ?_ ((continuous_embeddingProduct hs t).comp h1.matrix_det) fun y => sP_ne_zero_of_isUnit hs t (det_unit y)
    exact ((hb.comp (vec_cont hc)).mul hΦ).mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlnd)))
  refine continuous_indicator (fun a ha => ?_) hf.continuousOn
  rw [hcl.frontier_eq] at ha; exact absurd ha (Set.notMem_empty a)

theorem hasCompactSupport_gf (hd : CayleyRelation.FinitePartSetClopenCompact) (M : (Ad k)ˣ) {b : (Fin (n * n) → EE k) → ℂ} (hb : IsArchimedeanTestFunction₂ b) (Φ : G k n → ℂ) (w : ℂ) (t : (k →+* ℂ) → ℕ) : HasCompactSupport (gf M b Φ w t) := by
  refine HasCompactSupport.intro ((hd k n M (tsupport b)).2 hb.2.1 hb.2.2) fun y hy => ?_
  by_cases h : y ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M
  · have : MatrixZetaIntegrals.vec (glInfiniteComponent y).val ∉ tsupport b := fun h2 => hy ⟨h, h2⟩
    rw [gf, Set.indicator_of_mem h, image_eq_zero_of_notMem_tsupport this]; simp
  · rw [gf, Set.indicator_of_notMem h]

theorem A1_eq (hd : CayleyRelation.FinitePartSetClopenCompact) (M : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℂ) (Φ : G k n → ℂ) (w : ℂ) (t : (k →+* ℂ) → ℕ) : A1 M b Φ w t = ∫ y, gf M b Φ w t y ∂Measure.haar := by
  rw [A1, gf, integral_indicator (hd k n M ∅).1.isOpen.measurableSet]

theorem core (hc : AdelicAnalysis.St_cmp) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (hs : DeterminantOperators.EmbeddingRingMapSection) (hd : CayleyRelation.FinitePartSetClopenCompact) (hun : ReductionTheory.ReductionTheoryDef5) (hhg : ArchimedeanWhittakerIntegrals.St_hg) (hDs : DeterminantOperators.DeterminantOperatorSmoothCommute) (hcos : CayleyRelation.St_cos)
    (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (σ : k →+* ℂ) (j : GL (Fin n) 𝕜 →* G k n) (hjc : Continuous j)
    (hπ : ∃ π : G k n → GL (Fin n) 𝕜, Continuous π ∧ ∀ y x, π (y * j x) = π y * x)
    (hgj : ∀ (y : G k n) (h : GL (Fin n) 𝕜), MatrixZetaIntegrals.vec (glInfiniteComponent (y * j h)).val = aS σ (glInfiniteComponent y).val h.val ∧ ∀ u, gv u (y * j h) = gv u y)
    (hloc : ∀ (Y : GL (Fin n) (EE k)) (b : (Fin (n * n) → EE k) → ℂ), IsArchimedeanTestFunction₂ b → TFl (fun x : Mx n 𝕜 => b (aS σ Y.val x)) ∧
      ∀ h : GL (Fin n) 𝕜, MatrixDetOperator (fun x : Mx n 𝕜 => b (aS σ Y.val x)) h.val = sS σ Y.val.det * Dsg σ b (aS σ Y.val h.val))
    (hchr : ∀ (w : ℂ) (t : (k →+* ℂ) → ℕ), ∃ x₀ : CharacterEntry, rA 𝕜 x₀ = w - t σ - ((n : ℂ) + 1) / 2 ∧ ∀ (y : G k n) (h : GL (Fin n) 𝕜),
      sS σ (glInfiniteComponent (y * j h)).val.det = sS σ (glInfiniteComponent y).val.det * cc (dt h).val ∧ ch (x₀ + e1 𝕜) (dt h) = ch x₀ (dt h) * cc (dt h).val ∧
      exp (w * lnd (y * j h)) / sP t (glInfiniteComponent (y * j h)).val.det = exp (w * lnd y) / sP t (glInfiniteComponent y).val.det * (ch (x₀ + e1 𝕜) (dt h) * (md (dt h).val ^ (((n : ℝ) - 1) / 2) : ℝ)))
    (M : (Ad k)ˣ) (Φ : G k n → ℂ) (l : Multiset ℂ) (t : (k →+* ℂ) → ℕ) (b : (Fin (n * n) → EE k) → ℂ) (w : ℂ) (hΦ : Continuous Φ) (hW : WAt j Φ l) (hb : IsArchimedeanTestFunction₂ b) :
    A1 M (Dsg σ b) Φ w t = (-1) ^ n * (l.map fun z => z + w - t σ - ((n : ℂ) + 1) / 2).prod * A1 M b Φ w (t + Pi.single σ 1) := by
  obtain ⟨π, hπc, hπm⟩ := hπ
  obtain ⟨ν, hνH, hνR, hνI, hIG⟩ := hhg 𝕜 μ hμ n
  obtain ⟨x₀, hrA, hx₀⟩ := hchr w t
  have hD := hDs k n σ b hb.1
  have hbD : IsArchimedeanTestFunction₂ (Dsg σ b) := ⟨hD.1, hb.2.1.of_isClosed_subset (isClosed_tsupport _) hD.2.1, hD.2.1.trans hb.2.2⟩
  set c : ℂ := (-1) ^ n * (l.map fun z => z + w - t σ - ((n : ℂ) + 1) / 2).prod with hcdef
  set t' := t + Pi.single σ 1 with ht'
  have c1 := continuous_gf hc hl hs hd M hbD.1.continuous hΦ w t
  have c2 := continuous_gf hc hl hs hd M hb.1.continuous hΦ w t'
  have s1 := hasCompactSupport_gf hd M hbD Φ w t
  have s2 := hasCompactSupport_gf hd M hb Φ w t'
  have m2 : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕜))
  have m4 : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have lcG : LocallyCompactSpace (GL (Fin n) 𝕜) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have hint : ∀ (F : G k n → ℂ), Continuous F → HasCompactSupport F → ∀ y, Integrable (fun x => F (y * j x)) ν := by
    intro F hF hFs y
    refine (hF.comp (continuous_const.mul hjc)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (K := (fun x => (π y)⁻¹ * x) '' (π '' tsupport F)) ((hFs.image hπc).image (continuous_const.mul continuous_id)) fun x hx => ?_
    by_contra h0
    refine hx ⟨π (y * j x), ⟨y * j x, subset_tsupport _ h0, rfl⟩, ?_⟩
    simp [hπm]
  have hzero : ∀ y, ∫ x, (gf M (Dsg σ b) Φ w t (y * j x) - c * gf M b Φ w t' (y * j x)) ∂ν = 0 := by
    intro y
    rw [integral_sub (hint _ c1 s1 y) ((hint _ c2 s2 y).const_mul c), integral_const_mul]
    by_cases hy : y ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M
    · have hmem : ∀ h, y * j h ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M := fun h u => by rw [(hgj y h).2 u]; exact hy u
      obtain ⟨hTl, hDm⟩ := hloc (glInfiniteComponent y) b hb
      have hs0 : sS σ (glInfiniteComponent y).val.det ≠ 0 := sS_ne_zero_of_isUnit hs σ (det_unit y)
      have hP0 : sP t (glInfiniteComponent y).val.det ≠ 0 := sP_ne_zero_of_isUnit hs t (det_unit y)
      have f1 : ∀ h, gf M (Dsg σ b) Φ w t (y * j h) = exp (w * lnd y) / sP t (glInfiniteComponent y).val.det / sS σ (glInfiniteComponent y).val.det *
          (MatrixDetOperator (fun x : Mx n 𝕜 => b (aS σ (glInfiniteComponent y).val x)) h.val * Φ (y * j h) * ch (x₀ + e1 𝕜) (dt h) * (md (dt h).val ^ (((n : ℝ) - 1) / 2) : ℝ)) := by
        intro h
        rw [gf, Set.indicator_of_mem (hmem h), mul_div_assoc, (hx₀ y h).2.2, (hgj y h).1, hDm h]
        field_simp
      have f2 : ∀ h, gf M b Φ w t' (y * j h) = exp (w * lnd y) / sP t (glInfiniteComponent y).val.det / sS σ (glInfiniteComponent y).val.det *
          (b (aS σ (glInfiniteComponent y).val h.val) * Φ (y * j h) * ch x₀ (dt h) * (md (dt h).val ^ (((n : ℝ) - 1) / 2) : ℝ)) := by
        intro h
        have hcc : cc (dt h).val ≠ 0 := by
          intro h0
          have := (hx₀ y h).1
          rw [h0, mul_zero] at this
          exact sS_ne_zero_of_isUnit hs σ (det_unit _) this
        rw [gf, Set.indicator_of_mem (hmem h), ht', sP_add_single_one, ← div_div, mul_div_assoc, (hx₀ y h).2.2, (hx₀ y h).1, (hx₀ y h).2.1, (hgj y h).1]
        field_simp
      simp_rw [f1, f2]
      rw [integral_const_mul, integral_const_mul, ← (hIG _).2, ← (hIG _).2]
      have hw := hW μ hμ (fun x : Mx n 𝕜 => b (aS σ (glInfiniteComponent y).val x)) x₀ y hTl
      have hcc : c = (-1) ^ n * (l.map (rA 𝕜 x₀ + ·)).prod := by
        rw [hcdef, hrA]; congr 2; apply Multiset.map_congr rfl; intro z _; ring
      unfold GodementJacquetIntegralLeft at hw
      beta_reduce at hw
      rw [hw, hcc]; ring
    · have hmem : ∀ h, y * j h ∉ LocalZetaFunction.AdelicPrincipalCongruenceSet n M := fun h hh => hy fun u => by rw [← (hgj y h).2 u]; exact hh u
      simp [gf, Set.indicator_of_notMem (hmem _)]
  have hfin := hcos (G k n) (GL (Fin n) 𝕜) Measure.haar ν j π (fun y => gf M (Dsg σ b) Φ w t y - c * gf M b Φ w t' y) inferInstance (hun k n).1 hνH hνI hjc hπc hπm
    (c1.sub (continuous_const.mul c2)) (s1.sub s2.mul_left) hzero
  rw [integral_sub (c1.integrable_of_hasCompactSupport s1) ((c2.integrable_of_hasCompactSupport s2).const_mul c), integral_const_mul, ← A1_eq hd, ← A1_eq hd] at hfin
  exact sub_eq_zero.1 hfin

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.ReductionTheoryDef5 → ArchimedeanWhittakerIntegrals.St_hg → DeterminantOperators.EmbeddingRingMapSection → DeterminantOperators.ArchimedeanInclusionContinuous → DeterminantOperators.DeterminantOperatorSmoothCommute → CayleyRelation.St_cos → CayleyRelation.CompletionRealOrComplex → CayleyRelation.St_prj → CayleyRelation.TranslatedPointCoordinates → CayleyRelation.St_loc → CayleyRelation.St_chr → CayleyRelation.FinitePartSetClopenCompact → CayleyRelation.CayleyOperatorOneStep := by
  intro _ hc hl hun hhg hs hjC hDs hcos hexE hprj hgj hloc hchr hd k _ _ _ n σ
  refine ⟨fun e => ?_, fun e he1 he2 => ?_⟩
  · exact core hc hl hs hd hun hhg hDs hcos ℝ volume inferInstance σ _ ((hjC k n σ).1 e) ((hprj k n σ).1 e) ((hgj k n σ).1 e)
      (fun Y b hb => (hloc k n σ Y b hb).1 ((hexE k σ).1 ⟨e⟩)) ((hchr k n σ).1 e)
  · exact core hc hl hs hd hun hhg hDs hcos ℂ volume inferInstance σ _ ((hjC k n σ).2 e he1 he2) ((hprj k n σ).2 e he1 he2) ((hgj k n σ).2 e he1 he2)
      (fun Y b hb => (hloc k n σ Y b hb).2 ((hexE k σ).2.1 ⟨e⟩)) ((hchr k n σ).2 e he1 he2)

end GeneralLinearForms.Proofs₂.CayleySingleIdentificationStep
