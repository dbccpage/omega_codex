import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.Convolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.KirillovFiniteCongruence
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.UnramifiedValues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCutLocalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.Proofs₂.ConverseTestMeasure
open GeneralLinearForms.EigenvectorFromZeros (uh)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem lev_act (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {M : (Ad k)ˣ} (i : IsIntegralAdele₂ M.val) {μ : G k n →₀ ℂ} (hμ : ∀ z ∈ μ.support, ∀ v, gv v z ∈ KO v n)
    {F : G k n → ℂ} (hF : Lev S M F) : Lev S M (act μ F) := by
  intro y g hy
  unfold act Finsupp.sum
  refine Finset.sum_congr rfl fun z hz => ?_
  show μ z * F (g * y * z) = μ z * F (g * z)
  have hn : Near S 0 M (z⁻¹ * y * z) := GeneralLinearForms.Proofs₂.KirillovFinitePlaces.near_conj₂ C i hy (t := fun _ => 1) fun v =>
    ⟨fun a b => ((C.ko v _).1 (hμ z hz v) a b).1, fun a b => ((C.ko v _).1 (by rw [map_inv]; exact inv_mem (hμ z hz v)) a b).1, by simp⟩
  rw [← hF _ (g * z) hn]
  congr 2
  group

theorem isModulus_pow_of_isModulus {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (j : ℕ) : IsModulus₂ S (M ^ j) :=
  ⟨by rw [Units.val_pow_eq_pow_val, map_pow, h.1, one_pow],
   fun v => by rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.2.1 v),
   fun v hv => by rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, h.2.2 v hv, one_pow]⟩

theorem pow_le {M : (Ad k)ˣ} (h : IsIntegralAdele₂ M.val) {j : ℕ} (hj : j ≠ 0) (v : Pl k) : ‖pv v (M ^ j).val‖ ≤ ‖pv v M.val‖ := by
  rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
  exact pow_le_of_le_one (norm_nonneg _) (h v) hj

theorem level_condition_of_norm_le {S : Finset (Pl k)} {M N : (Ad k)ˣ} (h : IsModulusBelowDifferent S M) (hN : IsModulus₂ S N) (le : ∀ v, ‖pv v N.val‖ ≤ ‖pv v M.val‖) : IsModulusBelowDifferent S N :=
  ⟨h.1, hN, fun D hD v hv => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le v) (norm_nonneg _)) (h.2.2 D hD v hv)⟩

theorem logNorm_pow₃ (hl : IdeleLogNormProperties k) (z : (Ad k)ˣ) (j : ℕ) : ln (z ^ j) = j * ln z := by
  induction j with
  | zero => have := hl.mul (1 : (Ad k)ˣ) 1; rw [mul_one] at this; simp; linarith
  | succ j ih => rw [pow_succ, hl.mul, ih]; push_cast; ring

theorem cS_on (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {h : G k n} (hh : IsTrivialOffPlaces S h) : EisensteinSums.cS S h = h := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [(cS_spec hc S _).1, hh.1]
  · rw [(cS_spec hc S _).2]
    split_ifs with hv
    · rfl
    · exact (hh.2 v (by simpa using hv)).symm

end GeneralLinearForms.Proofs₂.LevelCutLocalIntegral
