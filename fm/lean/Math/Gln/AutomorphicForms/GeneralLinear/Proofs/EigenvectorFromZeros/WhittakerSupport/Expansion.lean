import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Approximation.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.BandIntegrability
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.RankinSelbergZeros

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.ApproximationUniqueness
open GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint (logDet_map_mul logDet_rational_eq_zero)

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → WhittakerRays.St_expand → WhittakerSummandGaugeDominated → WhittakerSumExpansion := by
  intro kit coC expand obj611 k _ _ _ _ J c S a l F Θ aw hW
  have mat := kit.mat (Ad k) (J + 1 + 1)
  have qu : ∀ h : G k (J + 1), IsUnipotentFromRow (J + 1) (uh h) := fun h => ((mat.up (J + 1) (J + 1).le_succ h).2.1 (J + 1) le_rfl).2 fun a _ ha => absurd a.isLt (by omega)
  have inv : IsInvariantRationalUnipotentFromRow (J + 1) F := fun γ g _ => hW.inv γ g fun a _ h => absurd a.isLt (by omega)
  have s1 : ∀ g ∈ CentreMirabolicLocus S, ∀ h, F (uh h * g) = sumOverUnipotentCosets (RestrictedWhittakerTranslate c F g) h := fun g hg h => by
    have hg' := mul_mem_YP_of_qs (qu h) hg
    rw [expand k (J + 1) c (CentreMirabolicLocus S) F hW.un.1 (fun y g hy hg => mul_mem_YP_of_qs hy hg) hW.cont inv hW.z00 _ hg' (obj611 k J c S a l F Θ aw hW _ hg').1]
    unfold sumOverUnipotentCosets RestrictedWhittakerTranslate
    refine tsum_congr fun γ => ?_
    rw [mul_one, map_mul, mul_assoc]
  refine ⟨s1, fun g hg => ?_⟩
  obtain ⟨b, hb⟩ := (obj611 k J c S a l F Θ aw hW g hg).2.2
  refine ⟨b, fun h x hh => ?_⟩
  have qc : IsUnipotentFromRow (J + 1) (col (J + 1) x : G k (J + 1 + 1)) := (mat.qz (J + 1) (J + 1).le_succ _).2 ⟨col (J + 1) x, 1, (mat.col (J + 1) x x).1, by rw [map_one, mul_one]⟩
  rw [s1 _ (mul_mem_YP_of_qs qc hg) h]
  unfold sumOverUnipotentCosets
  rw [tsum_congr fun γ => ?_, tsum_zero]
  unfold RestrictedWhittakerTranslate
  rw [← mul_assoc, (mat.cj (J + 1) (J + 1).le_succ _ x).1, mul_assoc,
    ((coC k (J + 1 + 1) c F (J + 1 + 1) hW.cont hW.inv 0 (Nat.zero_le _)).2.2.1 _ _ (((mat.z0 _).2.2.1).1 (mat.col (J + 1) _ x).1.1))]
  have := hb (rat γ.out * h) (by rw [logDet_map_mul (kit.ln k), logDet_rational_eq_zero (kit.ln k), zero_add]; exact hh)
  unfold RestrictedWhittakerTranslate at this
  rw [this, mul_zero]

end GeneralLinearForms.Proofs₂.WhittakerSupportExpansion
