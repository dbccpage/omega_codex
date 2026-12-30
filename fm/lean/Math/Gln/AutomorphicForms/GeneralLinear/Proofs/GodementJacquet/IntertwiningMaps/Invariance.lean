import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.KernelIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.LocalLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionCommutation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem dec_v (Cm : AdelicGLComponentProperties k n) (v : Pl k) (y : G k n) :
    ∃ y' : G k n, y = y' * finitePlaceEmbedding v (gv v y) ∧ ∀ h, y' * finitePlaceEmbedding v h = finitePlaceEmbedding v h * y' := by
  obtain ⟨y', hy'⟩ : ∃ y' : G k n, y' = y * (finitePlaceEmbedding v (gv v y))⁻¹ := ⟨_, rfl⟩
  refine ⟨y', by rw [hy', inv_mul_cancel_right], fun h => ?_⟩
  have hv : gv v y' = 1 := by rw [hy', map_mul, map_inv, (Cm.jF v _).2.1, mul_inv_cancel]
  refine Cm.ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, (Cm.jF v h).1, mul_one, one_mul]
  · rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw; rw [hv, mul_one, one_mul]
    · rw [(Cm.jF v h).2.2 w hw, mul_one, one_mul]

theorem apply_mul_jFin_mul_of_mem_KO (Cm : AdelicGLComponentProperties k n) (v : Pl k) (F : G k n → ℂ) (hF : ∀ x ∈ KO v n, ∀ g, F (g * finitePlaceEmbedding v x) = F g)
    (κ : G k n) (hκ : gv v κ ∈ KO v n) (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) (g : G k n) :
    F (g * finitePlaceEmbedding v x * κ) = F (g * κ) := by
  obtain ⟨κ', e, hc⟩ := dec_v Cm v κ
  rw [e, ← mul_assoc, hF _ hκ, ← mul_assoc, hF _ hκ, mul_assoc, ← hc, ← mul_assoc, hF _ hx]

theorem satake_right_translate (Cm : AdelicGLComponentProperties k n) (hh : SphericalHeckeGeneratorsCommute) (v : Pl k) (a : Multiset ℂ) (F : G k n → ℂ) (hF : Sat v F a)
    (κ : G k n) (hκ : gv v κ ∈ KO v n) : Sat v (fun g => F (g * κ)) a := by
  refine ⟨hF.1, fun x hx g => apply_mul_jFin_mul_of_mem_KO Cm v F hF.2.1 κ hκ x hx g, fun ϖ hϖ i hi g => ?_⟩
  have hpt := GeneralLinearForms.Proofs₂.KernelConvolutionRules.hecke_pt Cm v (blockScalarDiagonal i ϖ) F (hh k n v ϖ i F hϖ hi hF.2.1).1 hF.2.1 κ hκ g
  rw [← hF.2.2 ϖ hϖ i hi (g * κ), hpt]
  rfl

theorem hecke_add₂ (hcos : St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ n) (F F' : G k n → ℂ) (g : G k n) :
    hecke v (blockScalarDiagonal i ϖ) (F + F') g = hecke v (blockScalarDiagonal i ϖ) F g + hecke v (blockScalarDiagonal i ϖ) F' g := by
  rw [GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.hecke_sum hcos v i ϖ hϖ hi, GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.hecke_sum hcos v i ϖ hϖ hi,
    GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.hecke_sum hcos v i ϖ hϖ hi, ← Finset.sum_add_distrib]
  rfl

theorem hecke_smul₃ (hcos : St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ n) (c : ℂ) (F : G k n → ℂ) (g : G k n) :
    hecke v (blockScalarDiagonal i ϖ) (c • F) g = c * hecke v (blockScalarDiagonal i ϖ) F g := by
  rw [GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.hecke_sum hcos v i ϖ hϖ hi, GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.hecke_sum hcos v i ϖ hϖ hi, Finset.mul_sum]
  rfl

theorem sat_add (hcos : St_cos) (v : Pl k) (a : Multiset ℂ) (F F' : G k n → ℂ) (hF : Sat v F a) (hF' : Sat v F' a) :
    Sat v (F + F') a := by
  refine ⟨hF.1, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show F (g * finitePlaceEmbedding v x) + F' (g * finitePlaceEmbedding v x) = F g + F' g
    rw [hF.2.1 x hx, hF'.2.1 x hx]
  · rw [hecke_add₂ hcos v i ϖ hϖ hi, hF.2.2 ϖ hϖ i hi, hF'.2.2 ϖ hϖ i hi, Pi.add_apply]; ring

theorem sat_smul (hcos : St_cos) (v : Pl k) (a : Multiset ℂ) (c : ℂ) (F : G k n → ℂ) (hF : Sat v F a) : Sat v (c • F) a := by
  refine ⟨hF.1, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show c * F (g * finitePlaceEmbedding v x) = c * F g
    rw [hF.2.1 x hx]
  · rw [hecke_smul₃ hcos v i ϖ hϖ hi, hF.2.2 ϖ hϖ i hi, Pi.smul_apply, smul_eq_mul]; ring

theorem sat_zero (hcos : St_cos) (v : Pl k) (a : Multiset ℂ) (ha : a.card = n) : Sat v (0 : G k n → ℂ) a := by
  refine ⟨ha, fun x hx g => rfl, fun ϖ hϖ i hi g => ?_⟩
  have := hecke_smul₃ hcos v i ϖ hϖ hi 0 (0 : G k n → ℂ) g
  rw [zero_smul, zero_mul] at this
  rw [this, Pi.zero_apply, mul_zero]

theorem moderateGrowthOfOrder_right_translate (H : AdelicHeightRules k n) (r : ℕ) (Φ : G k n → ℂ) (h : HasModerateGrowthOfOrder r Φ) (κ : G k n) : HasModerateGrowthOfOrder r (fun g => Φ (g * κ)) := by
  obtain ⟨hc, C, hC⟩ := h
  refine ⟨hc.comp (continuous_mul_const κ), C * hh κ ^ r, fun g => ?_⟩
  have hC0 : 0 ≤ C := by
    have h1 := hC 1
    have h2 : 0 < hh (1 : G k n) ^ r := pow_pos (lt_of_lt_of_le zero_lt_one ((H.one 1).1)) r
    by_contra hneg
    push Not at hneg
    have : C * hh (1 : G k n) ^ r < 0 := mul_neg_of_neg_of_pos hneg h2
    linarith [norm_nonneg (Φ 1)]
  have hg := (H.one g).1
  have hk := (H.one κ).1
  calc ‖Φ (g * κ)‖ ≤ C * hh (g * κ) ^ r := hC _
    _ ≤ C * (hh g * hh κ) ^ r := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact pow_le_pow_left₀ (le_trans zero_le_one (H.one _).1) ((H.one g).2.2.2 κ) r
    _ = C * hh κ ^ r * hh g ^ r := by rw [mul_pow]; ring

theorem moderateGrowthOfOrder_mono (H : AdelicHeightRules k n) {r r' : ℕ} (hr : r ≤ r') (Φ : G k n → ℂ) (h : HasModerateGrowthOfOrder r Φ) : HasModerateGrowthOfOrder r' Φ := by
  obtain ⟨hc, C, hC⟩ := h
  refine ⟨hc, max C 0, fun g => ?_⟩
  have h1 := (H.one g).1
  calc ‖Φ g‖ ≤ C * hh g ^ r := hC g
    _ ≤ max C 0 * hh g ^ r := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * hh g ^ r' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hr) (le_max_right _ _)

theorem moderateGrowthOfOrder_add (r : ℕ) (Φ Φ' : G k n → ℂ) (h : HasModerateGrowthOfOrder r Φ) (h' : HasModerateGrowthOfOrder r Φ') : HasModerateGrowthOfOrder r (Φ + Φ') := by
  obtain ⟨hc, C, hC⟩ := h
  obtain ⟨hc', C', hC'⟩ := h'
  refine ⟨hc.add hc', C + C', fun g => ?_⟩
  calc ‖(Φ + Φ') g‖ ≤ ‖Φ g‖ + ‖Φ' g‖ := norm_add_le _ _
    _ ≤ C * hh g ^ r + C' * hh g ^ r := add_le_add (hC g) (hC' g)
    _ = (C + C') * hh g ^ r := by ring

theorem moderateGrowthOfOrder_smul (r : ℕ) (c : ℂ) (Φ : G k n → ℂ) (h : HasModerateGrowthOfOrder r Φ) : HasModerateGrowthOfOrder r (c • Φ) := by
  obtain ⟨hc, C, hC⟩ := h
  refine ⟨continuous_const.smul hc, ‖c‖ * C, fun g => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg c)

theorem moderateGrowthOfOrder_zero : HasModerateGrowthOfOrder 0 (0 : G k n → ℂ) := ⟨continuous_const, 0, fun g => by simp⟩

theorem invQ_right_translate (p : ℕ) (Φ : G k n → ℂ) (h : IsInvariantRationalUnipotentFromRow p Φ) (κ : G k n) : IsInvariantRationalUnipotentFromRow p (fun g => Φ (g * κ)) :=
  fun γ g hγ => by simp only; rw [mul_assoc, h γ _ hγ]

theorem rationalInvariant_add (p : ℕ) (Φ Φ' : G k n → ℂ) (h : IsInvariantRationalUnipotentFromRow p Φ) (h' : IsInvariantRationalUnipotentFromRow p Φ') : IsInvariantRationalUnipotentFromRow p (Φ + Φ') :=
  fun γ g hγ => by simp only [Pi.add_apply]; rw [h γ g hγ, h' γ g hγ]

theorem rationalInvariant_smul (p : ℕ) (c : ℂ) (Φ : G k n → ℂ) (h : IsInvariantRationalUnipotentFromRow p Φ) : IsInvariantRationalUnipotentFromRow p (c • Φ) :=
  fun γ g hγ => by simp only [Pi.smul_apply]; rw [h γ g hγ]

theorem rationalInvariant_zero (p : ℕ) : IsInvariantRationalUnipotentFromRow p (0 : G k n → ℂ) := fun _ _ _ => rfl

end GeneralLinearForms.GodementJacquet.ConvolutionCommutation
