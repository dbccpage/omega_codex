import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.SymplecticProductFormula
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.Lc

def LocOne : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ (n : ℕ) (sp : Prop) (μ : Measure (grp n sp)),
  IsProbabilityMeasure μ → μ.IsMulLeftInvariant → ∀ (ζ : Circle) (r : PlaceSide sp → Multiset ℂ),
  (∀ s, (r s).card ≤ n) → (∀ s, ∀ β ∈ r s, ‖β‖ < 1) → ∫ g, LocalFactorOnLocalGroup n sp (ζ : ℂ) (cR r) g ∂μ = 1

theorem summable_norm_cR {n : ℕ} {sp : Prop} (r : PlaceSide sp → Multiset ℂ) (hcard : ∀ s, (r s).card ≤ n)
    (hsmall : ∀ s, ∀ β ∈ r s, ‖β‖ < 1) : Summable fun sk : PlaceSide sp × ℕ+ => ‖cR r sk.1 sk.2‖ := by
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun s => ?_, Summable.of_finite⟩
  obtain ⟨y, hy, hpow⟩ := pad n (r s) (hcard s)
  have hyn : ∀ i, ‖y i‖ < 1 := fun i => by
    rcases hy i with h | h
    · exact hsmall s _ h
    · rw [h, norm_zero]; exact one_pos
  have hb : Summable fun k : ℕ+ => ∑ i, ‖y i‖ ^ (k : ℕ) :=
    summable_sum fun i _ => (summable_geometric_of_lt_one (norm_nonneg _) (hyn i)).comp_injective PNat.coe_injective
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hb
  unfold cR
  rw [hpow k k.pos, norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs : (1 : ℝ) ≤ Real.sqrt (k : ℕ) := by rw [Real.one_le_sqrt]; exact_mod_cast k.pos
  refine (div_le_self (norm_nonneg _) hs).trans ?_
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [norm_pow]

theorem const_mul_localTerm_mem_tracePolynomials {n : ℕ} {sp : Prop} (ζ : ℂ) (s : PlaceSide sp) (k : ℕ+) (c : ℂ) :
    (fun g => c * LocalSideVariable n sp ζ s k g) ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := by
  have hT : (fun g : grp n sp => (g.val.val ^ (k : ℕ)).trace) ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp :=
    Algebra.subset_adjoin ⟨k, Or.inl rfl⟩
  have hS : (fun g : grp n sp => star (g.val.val ^ (k : ℕ)).trace) ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp :=
    Algebra.subset_adjoin ⟨k, Or.inr rfl⟩
  set o : ℂ := if ¬sp ∧ Odd (k : ℕ) then 1 else 0
  set d : ℂ := (Real.sqrt (k : ℕ) : ℂ)
  have hsm : ∀ (a : ℂ) (f : grp n sp → ℂ), f ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp → (fun g => a * f g) ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp :=
    fun a f hf => Subalgebra.smul_mem _ hf a
  have hconst : ∀ a : ℂ, (fun _ : grp n sp => a) ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := fun a => Subalgebra.algebraMap_mem _ a
  by_cases hsp : sp
  · by_cases hs1 : s.1 = true
    · have e : (fun g => c * LocalSideVariable n sp ζ s k g) =
          (fun g => (c / d * conj ζ ^ (k : ℕ)) * star (g.val.val ^ (k : ℕ)).trace) + fun _ => -(c / d * o) := by
        funext g
        unfold LocalSideVariable
        simp only [if_pos hsp, hs1, if_true, Pi.add_apply, smul_pow, Matrix.trace_smul, smul_eq_mul, map_mul,
          map_pow]
        rw [← starRingEnd_apply]
        ring
      rw [e]; exact Subalgebra.add_mem _ (hsm _ _ hS) (hconst _)
    · have e : (fun g => c * LocalSideVariable n sp ζ s k g) =
          (fun g => (c / d * ζ ^ (k : ℕ)) * (g.val.val ^ (k : ℕ)).trace) + fun _ => -(c / d * o) := by
        funext g
        unfold LocalSideVariable
        simp only [if_pos hsp, hs1, Bool.false_eq_true, if_false, Pi.add_apply, smul_pow, Matrix.trace_smul,
          smul_eq_mul]
        ring
      rw [e]; exact Subalgebra.add_mem _ (hsm _ _ hT) (hconst _)
  · have e : (fun g => c * LocalSideVariable n sp ζ s k g) =
        (fun g => (c / d) * (g.val.val ^ (k : ℕ)).trace) + fun _ => -(c / d * o) := by
      funext g
      unfold LocalSideVariable
      simp only [if_neg hsp, Pi.add_apply]
      ring
    rw [e]; exact Subalgebra.add_mem _ (hsm _ _ hT) (hconst _)

theorem localFactorOnLocalGroup_approximable_and_bounded {n : ℕ} {sp : Prop} (ζ : ℂ) (hζ : ‖ζ‖ = 1) (r : PlaceSide sp → Multiset ℂ)
    (hsumm : Summable fun sk : PlaceSide sp × ℕ+ => ‖cR r sk.1 sk.2‖) :
    Appr (LocalFactorOnLocalGroup n sp ζ (cR r)) ∧ ∃ M : ℝ, ∀ g, ‖LocalFactorOnLocalGroup n sp ζ (cR r) g‖ ≤ M := by
  set b : PlaceSide sp × ℕ+ → ℝ := fun sk => ‖cR r sk.1 sk.2‖ * (2 * n + 2) with hb
  have hbs : Summable b := hsumm.mul_right _
  set u : PlaceSide sp × ℕ+ → grp n sp → ℂ := fun sk g => cR r sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g with hu
  have hum : ∀ sk, u sk ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := fun sk => const_mul_localTerm_mem_tracePolynomials ζ sk.1 sk.2 _
  have hub : ∀ sk g, ‖u sk g‖ ≤ b sk := fun sk g => by
    simp only [hu, hb, norm_mul]
    exact mul_le_mul_of_nonneg_left (ArtinGaloisProofs.LocalTraceVariables.norm_PLX_le n sp ζ hζ _ _ g) (norm_nonneg _)
  have hE := appr_tsum u hum b hbs hub
  set Q : ℂ := ∑' sk : PlaceSide sp × ℕ+, cR r sk.1 sk.2 * cR r (ConjugateSide sk.1) sk.2 with hQ
  have hEb : ∀ g, ‖∑' sk, u sk g‖ ≤ ∑' sk, b sk := fun g => tsum_of_norm_bounded hbs.hasSum fun sk => hub sk g
  have hM : ∀ g, ‖(fun g => ∑' sk, u sk g) g - Q / 2‖ ≤ ∑' sk, b sk + ‖Q / 2‖ := fun g =>
    (norm_sub_le _ _).trans (add_le_add (hEb g) le_rfl)
  have hA := appr_exp (appr_sub_const hE (Q / 2)) _ hM
  have e : LocalFactorOnLocalGroup n sp ζ (cR r) = fun g => exp ((fun g => ∑' sk, u sk g) g - Q / 2) := by
    funext g; unfold LocalFactorOnLocalGroup; rfl
  refine ⟨e ▸ hA, Real.exp (∑' sk, b sk + ‖Q / 2‖), fun g => ?_⟩
  rw [e]
  exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hM g))

theorem pad_small {n : ℕ} (m : Multiset ℂ) (hm : ∀ β ∈ m, ‖β‖ < 1) (y : Fin n → ℂ) (hy : ∀ i, y i ∈ m ∨ y i = 0) :
    ∀ i, ‖y i‖ < 1 := fun i => by
  rcases hy i with h | h
  · exact hm _ h
  · rw [h, norm_zero]; exact one_pos

theorem locOne_holds : LocOne := by
  intro hSU hSp n sp μ hprob hinv ζ r hcard hsmall
  have hζ : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have hsumm := summable_norm_cR r hcard hsmall
  obtain ⟨hA, M, hMb⟩ := localFactorOnLocalGroup_approximable_and_bounded (n := n) (ζ : ℂ) hζ r hsumm
  have hc := ArtinGaloisProofs.LocalTraceVariables.continuous_localFactorOnLocalGroup n sp (ζ : ℂ) hζ (cR r) hsumm
  by_cases hsp : sp
  · obtain ⟨y0, hy0, h0⟩ := pad n (r sF) (hcard sF)
    obtain ⟨y1, hy1, h1⟩ := pad n (r ⟨true, fun _ => hsp⟩) (hcard _)
    have hy0n := pad_small _ (hsmall sF) y0 hy0
    have hy1n := pad_small _ (hsmall _) y1 hy1
    have hP : ∀ P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, ∫ g, P g ∂μ = ((2 * n + 1).factorial : ℂ)⁻¹ *
        ∫ θ, P (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) *
          (((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ) ∂nu (2 * n) := by
      intro P hPm
      rw [hSU n sp hsp μ hprob hinv P hPm, torusMean_eq]
    rw [weyl_ext μ _ _ (continuous_mk_diagonal_snocInvProd hsp) _ (continuous_normSq_alternant_snocInvProd n) _ norm_normSq_alternant_snocInvProd_le hP _ hc hA M hMb]
    simp only [unitary_torus_product_formula hsp (ζ : ℂ) hζ r y0 y1 h0 h1 hy0n hy1n]
    have hu : ∀ i, ‖(ζ : ℂ) * y0 i‖ < 1 := fun i => by rw [norm_mul, hζ, one_mul]; exact hy0n i
    have hu' : ∀ i, ‖conj (ζ : ℂ) * y1 i‖ < 1 := fun i => by rw [norm_mul, Complex.norm_conj, hζ, one_mul]; exact hy1n i
    rw [torusSU n _ _ hu hu']
    exact inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero _))
  · obtain ⟨y, hy, h0⟩ := pad n (r sF) (hcard sF)
    have hyn := pad_small _ (hsmall sF) y hy
    have hP : ∀ P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, ∫ g, P g ∂μ = (((2 ^ n * n.factorial : ℕ)) : ℂ)⁻¹ *
        ∫ θ, P (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))) *
          (((‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2 : ℝ)) : ℂ) ∂nu n := by
      intro P hPm
      rw [hSp n sp hsp μ hprob hinv P hPm, torusMean_eq]
    have hwc : Continuous fun θ : Fin n → ℝ => (((‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2 : ℝ)) : ℂ) :=
      continuous_ofReal.comp ((continuous_norm.comp (continuous_alternantC_zero n)).pow 2)
    have hwb : ∀ θ : Fin n → ℝ, ‖(((‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2 : ℝ)) : ℂ)‖ ≤ ((n.factorial : ℝ) * 2 ^ n) ^ 2 := by
      intro θ
      simp only [norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_alternantC_zero_le θ) 2
    rw [weyl_ext μ _ _ (continuous_mk_diagonal_symplecticTorus hsp) _ hwc _ hwb hP _ hc hA M hMb]
    simp only [symplectic_torus_product_formula hsp (ζ : ℂ) r y h0 hyn]
    rw [torusSp n y hyn]
    exact inv_mul_cancel₀ (by exact_mod_cast (by positivity : 2 ^ n * n.factorial ≠ 0))

end ArtinGaloisProofs.MatchedMeanOne
