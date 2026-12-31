import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.DiscreteValuationQuotient
import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.ExpandDivisibility

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

theorem one_le_level_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : 1 ≤ X.κ := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hk1

theorem maximalIdeal_eq_span_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : IsLocalRing.maximalIdeal X.Wk = Ideal.span {X.pk} := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hmax

theorem pow_level_eq_zero_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : X.pk ^ X.κ = 0 := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hnil

theorem finite_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : Finite X.k := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hfin

theorem charP_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : CharP X.k X.p := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hchar

theorem prime_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : X.p.Prime := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hpr

theorem exists_eq_smul_of_pow_smul_eq_zero (hX : X.IsFrobeniusLevelData) : ∀ (i : ℕ) (a : X.A), X.pk ^ i • a = 0 → ∃ c : X.A, a = X.pk ^ (X.κ - i) • c := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hF1

theorem isUnit_y (hX : X.IsFrobeniusLevelData) : IsUnit X.Dt.y := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hyu

theorem frobenius_algebraMap_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : ∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hsiW

theorem frobeniusLift_y (hX : X.IsFrobeniusLevelData) : X.Dt.si X.Dt.y = X.Dt.y ^ X.q := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hsiy

theorem frobeniusLift_sub_pow_mem (hX : X.IsFrobeniusLevelData) : ∀ a, X.Dt.si a - a ^ X.q ∈ X.pA := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hsifr

theorem reduction_algebraMap_eq_residue (hX : X.IsFrobeniusLevelData) : ∀ c : X.Wk, X.red (algebraMap X.Wk X.A c) = algebraMap X.k X.K (IsLocalRing.residue X.Wk c) := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hredW

theorem ker_reduction_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : RingHom.ker X.red = X.pA := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hker

theorem finiteDimensional_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : FiniteDimensional X.K0 X.K := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hfd

theorem isGalois_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : IsGalois X.K0 X.K := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hgal

theorem isFunField_of_ax (hX : X.IsFrobeniusLevelData) : B.IsFunField X.k X.K := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hff

theorem monic_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : X.D0.Monic := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hmon

theorem isUnit_coeff_zero_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : IsUnit (X.D0.coeff 0) := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hD0u

theorem range_reduction_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : Set.range X.red = {z | ∃ o ∈ integralClosure (Algebra.adjoin X.k {X.red X.Dt.y}) X.K, ∃ m : ℕ, z = (o : X.K) / X.yD ^ m} := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hrange

theorem act_fixes_coordinate_and_commutes (hX : X.IsFrobeniusLevelData) : ∀ de : X.LevelGaloisGroup, X.act de X.Dt.y = X.Dt.y ∧ (∀ a, X.act de (X.Dt.si a) = X.Dt.si (X.act de a)) ∧ ∀ a, X.red (X.act de a) = de (X.red a) := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hact

theorem h_index_coe_eq_y_pow (hX : X.IsFrobeniusLevelData) : (X.h X.ist : X.A) = X.Dt.y ^ (X.p ^ X.b) := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hhist

end FrobeniusLevelData
end Hzk
end G
end PadicSections
