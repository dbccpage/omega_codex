import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.OnePlace.Part02
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.Factorization
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RayVectorPreparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

theorem main : SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → ForcedZeros.WhittakerCoefficientBasePoint → ForcedZeros.St_smoothR → ForcedZeros.ExistsPreparedVectorOfRay := by
  intro hU hb hc hchar hcusp _ hco _ hsp hbaseV hsm k _ _ _ v c f α hc0 hR
  obtain ⟨hα, φ₀, ⟨hcf, hsame, M, hMd, hLev⟩, hray, y₀, hy₀, hne⟩ := hR
  have hfin : {u | ¬ ∃ a, Sat u f.φ a ∧ Sat u φ₀ a}.Finite := hsame
  refine ⟨hfin.toFinset, fun S hS a D t hv hPa hD hB => ?_⟩
  have hC := hc k f.n
  obtain ⟨C, hCb⟩ := hcf.bdd
  let Φ : AdelicBoundedContinuous k f.n := BoundedContinuousFunction.ofNormedAddCommGroup φ₀ hcf.cont C hCb
  have hΦ : (Φ : G k f.n → ℂ) = φ₀ := rfl
  obtain ⟨η, hη, descentField1, hηS⟩ := (hchar k).1 ⟨f.n, f.pos, φ₀, hcf⟩
  have hSat : ∀ u ∉ S, Sat u φ₀ (a u) := fun u hu => by
    have h1 : ∃ a', Sat u f.φ a' ∧ Sat u φ₀ a' := by
      by_contra h; exact hu (hS (hfin.mem_toFinset.2 h))
    obtain ⟨a', h2, h3⟩ := h1
    rw [hU k f u (a u) a' (hPa u hu) h2]; exact h3
  have hIn : In η (S : Set (Pl k)) a Φ := ⟨(hcusp k f.n φ₀).1 hcf, descentField1, hSat⟩
  have hprod : ∀ u ∉ (S : Set (Pl k)), (a u).prod ≠ 0 := fun u hu h => by
    have := (hηS u (a u) (hSat u hu)).2
    rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨g, hg1, hg2, hg3⟩ := hbaseV k f.n c D (S : Set (Pl k)) η a t Φ y₀ hc0 hD hIn hprod hB hne
  have hgv : gv v g = 1 := by rw [hg2 v hv, hy₀]
  have hcard : ∀ u ∉ (S : Set (Pl k)), (a u).card = f.n := fun u hu => (hSat u hu).1
  obtain ⟨_, hst⟩ := hsp k f.n η (S : Set (Pl k)) Set.univ a M hcard
  have hIn2 : In η (S : Set (Pl k)) a (RightTranslationOperator₂ g Φ) := (hst Φ).1 g hg1 hIn
  have hco2 : ∀ x, co c 0 (RightTranslationOperator₂ g Φ) x = co c 0 φ₀ (x * g) := fun x => by
    rw [← (hco k f.n c).rt 0 φ₀ g x]; rfl
  obtain ⟨M', hM'1, hM'2, hM'3⟩ := ForcedZeroOnePlaceSecond.exists_idele_trivial_at_place (hb k) v M
  set Mv : (Ad k)ˣ := M * M'⁻¹ with hMv
  have hinv : ∀ u, pv u (M'⁻¹).val * pv u M'.val = 1 := fun u => by rw [← map_mul, Units.inv_mul, map_one]
  have hMvv : pv v Mv.val = pv v M.val := by
    have := hinv v; rw [hM'2, mul_one] at this
    rw [hMv, Units.val_mul, map_mul, this, mul_one]
  have hMvu : ∀ u, u ≠ v → pv u Mv.val = 1 := fun u hu => by
    have := hinv u; rw [hM'3 u hu] at this
    rw [hMv, Units.val_mul, map_mul, mul_comm]; exact this
  have hMvMd : IsModulus₂ {v} Mv := by
    refine ⟨?_, fun u => ?_, fun u hu => by rw [hMvu u hu, norm_one]⟩
    · have h1 : pinf (M'⁻¹).val * pinf M'.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      rw [hM'1, hMd.1, mul_one] at h1
      rw [hMv, Units.val_mul, map_mul, hMd.1, h1, mul_one]
    · by_cases hu : u = v
      · subst hu; rw [hMvv]; exact hMd.2.1 u
      · rw [hMvu u hu, norm_one]
  have hcomm : ∀ y : G k f.n, glInfiniteComponent y = 1 → IsTrivialOff {v} y → y * g = g * y := fun y h1 h2 => by
    apply hC.ext
    · rw [map_mul, map_mul, h1, one_mul, mul_one]
    · intro u
      by_cases hu : u = v
      · subst hu; rw [map_mul, map_mul, hgv, one_mul, mul_one]
      · rw [map_mul, map_mul, h2 u hu, one_mul, mul_one]
  have hIsRightInvariantTwoCochainOn : Lev {v} Mv (RightTranslationOperator₂ g Φ) := fun y x hy => by
    show φ₀ (x * y * g) = φ₀ (x * g)
    have h1 : glInfiniteComponent y = 1 := by
      have := hy.1; rw [norm_le_zero_iff, sub_eq_zero] at this; exact Units.ext this
    rw [mul_assoc, hcomm y h1 hy.2.1, ← mul_assoc]
    exact hLev y _ (L_c69.near_univ hy fun u hu => by
      rw [Set.mem_singleton_iff] at hu; subst hu; rw [hMvv])
  have hray2 : ∀ y, gv v y = 1 → IsWhittakerRayAt v c (RightTranslationOperator₂ g Φ) α y := fun y hy τ j hτ => by
    rw [hco2, hco2, mul_assoc, GlobalIntegralFactorization.comm_v hc v _ g hgv, ← mul_assoc]
    exact hray (y * g) (by rw [map_mul, hy, hgv, mul_one]) τ j hτ
  obtain ⟨M₁, φ', h1, h2, h3, h4, h5, h6, h7⟩ := hsm k f.n c η S v a (RightTranslationOperator₂ g Φ) (dg t) Mv α hIn2 hIsRightInvariantTwoCochainOn hray2 (by rw [hco2]; exact hg3)
  exact ⟨η, M₁, Mv, φ', hη, h1, hMvMd, h2, h5, ⟨h3, h4⟩, h6, hprod, h7⟩

end GeneralLinearForms.Proofs₂.RayVectorPreparation
