import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.ExactLifts
import Gln.Functoriality.Statements.Statements.AdmissibleFields.TemperedInfinitePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
namespace TensorCuspidalSupport
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open AdmissibleField.In
theorem cuspidalSupport_tensor (x : Pt) (φ ψ : Par x) : sup (tenP φ ψ) = tenP (sup φ) (sup ψ) :=
  Z_inj LocalCoefficients.wlf.weil x (by funext t g; simp only [z_tenP LocalCoefficients.wlf.weil, Z_sup LocalCoefficients.wlf.weil])
end TensorCuspidalSupport
open TensorCuspidalSupport WeakLiftExact
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open AdmissibleField.In
theorem tensorExactOfMonodromyZero_holds (H : Prerequisites₂) (T : WeakTensorProductsExist) (E : Exact) (D : TensorDominanceAdmissible) (J : SupportEqOfDominance) : TensorExactOfMonodromyZero := by
  intro K _ a π₁ π₂
  obtain ⟨B, rk, w⟩ := T K a {ofUnitaryCusp π₁} {ofUnitaryCusp π₂} (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₁) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₂)
  obtain ⟨S, r, us, e⟩ := exists_isobaric_rec_eq_family H B
  obtain ⟨s, t⟩ := E.2 K a _ _ B (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₁) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₂) w
  have m := fun v => D K a _ _ B v (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₁) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp π₂) w
  have tp : ∀ π : UC K, TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π → CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp π} := fun π c =>
    ((PolarisedDeformation.mm2.sph_ae' _).and c).mono fun v h =>
      ((H.smf H.Z).2 K (ofUnitaryCusp π) v π.2.2).2.2.2 (h.1 _ (Multiset.mem_singleton_self _)) |>.1 h.2
  rw [fam_one, fam_one, ← e] at t
  rw [fam_one, fam_one, ← e] at s
  simp only [fam_one, ← e] at m
  refine ⟨S, ?_, s, fun v h₁ h₂ => ?_, fun c => ?_⟩
  · rw [r, rk, TotallyRealFunctoriality.rank_one', TotallyRealFunctoriality.rank_one']
  · have q : sup ((isobaricLocalParameters S).fin v) = tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v) := by
      rw [s v, cuspidalSupport_tensor, h₁, h₂]
    have n := m v
    rw [← q] at n
    exact (J _ _ n).symm.trans q
  · obtain ⟨u, i⟩ := t (c.imp (tp π₁) (tp π₂))
    exact ⟨us u, i⟩
end AdmissibleField
