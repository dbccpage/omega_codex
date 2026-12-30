import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.IntertwiningConstant.IntertwinerValue

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem addChar_map_add₂ (a b : 𝕜) : ek (a + b) = ek a * ek b := by
  simp only [ek, map_add, ← Complex.exp_add]; congr 1; push_cast; ring
theorem addChar_zero₄ : ek (0 : 𝕜) = 1 := by simp [ek]
theorem norm_addChar_apply (x : 𝕜) : ‖ek x‖ = 1 := by unfold ek; rw [Complex.norm_exp]; simp
theorem continuous_addChar_rclike : Continuous (ek : 𝕜 → ℂ) :=
  continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp RCLike.continuous_re))
theorem addChar_sum₂ {ι : Type} (s : Finset ι) (v : ι → 𝕜) : ek (∑ i ∈ s, v i) = ∏ i ∈ s, ek (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [addChar_zero₄]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, addChar_map_add₂, ih]

def CoordinateAddChar₂ (c : 𝕜) (i : IncreasingIndexPair n) (z : 𝕜) : ℂ := if i.1.1.val + 1 = i.1.2.val then ek (-(c * z)) else 1
theorem continuous_coordinateAddChar (c : 𝕜) (i : IncreasingIndexPair n) : Continuous (CoordinateAddChar₂ c i) := by
  unfold CoordinateAddChar₂; split_ifs
  · exact continuous_addChar_rclike.comp (continuous_const.mul continuous_id).neg
  · exact continuous_const
theorem ek_neg_superdiagonal_sum_eq_prod_Ek (c : 𝕜) (x : IncreasingIndexPair n → 𝕜) :
    ek (-(c * ∑ i : IncreasingIndexPair n, if i.1.1.val + 1 = i.1.2.val then x i else 0)) = ∏ i, CoordinateAddChar₂ c i (x i) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, addChar_sum₂]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold CoordinateAddChar₂; split_ifs <;> simp [addChar_zero₄]

theorem pe (i0 : IncreasingIndexPair n) (h : IncreasingIndexPair n → ℂ) : ∏ i, h i = h i0 * ∏ i ∈ Finset.univ.erase i0, h i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem ctk (ellc : SimpleRootFunctionalBounded) (μ : Measure 𝕜) (c : 𝕜) (p q : Fin n) (ρ : ℝ → ℝ) (hμ : IsSelfDualMeasure μ) (hpq : p.val + 1 = q.val) (hρ : IsNormalizedRadialCutoff μ ρ)
    (L : List CharacterEntry) (χ : CharacterEntry) (ℓ) (hl : IsSimpleRootFunctional μ p q ρ χ ℓ) : Ctk (NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L) ℓ := by
  obtain ⟨N, C, h⟩ := ellc 𝕜 μ n c p q ρ hμ hpq hρ L (max |(χ.1 : ℝ)| ‖χ.2‖)
  refine ⟨N, C, fun f hf B hB => ?_⟩
  rw [hl f hf.1]
  exact h L (fun i _ => ⟨rfl, by simp⟩) χ (le_max_left _ _) (le_max_right _ _) f hf B hB

theorem integrable_bump_mul_continuous (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (β E : 𝕜 → ℂ) (hβ : IsSmoothCompactlySupported β) (hE : Continuous E) : Integrable (fun z => β z * E z) μ :=
  (hβ.1.continuous.mul hE).integrable_of_hasCompactSupport hβ.2.mul_right

theorem fin (a K I0 P : ℂ) (h0 : I0 ≠ 0) (hP : P ≠ 0) (h : K * I0 * P = a * (I0 * P)) : a = K := by
  have : (a - K) * (I0 * P) = 0 := by rw [sub_mul, ← h]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero h0 hP)

end GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
