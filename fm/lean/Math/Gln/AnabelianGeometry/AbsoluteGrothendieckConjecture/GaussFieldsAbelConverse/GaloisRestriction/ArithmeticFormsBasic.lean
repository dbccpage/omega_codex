import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  {S : gaussFieldSetting p CC}

theorem continuous_io (A : GaussFieldArithmeticForm S) : Continuous A.io :=
  (AddMonoidHomClass.isometry_of_norm A.io A.io_norm).continuous

theorem mem_fixSet_of_mem_completedMaxUnramified (A : GaussFieldArithmeticForm S) {z : ℂ_[p]} (hz : z ∈ completedMaxUnramified p) : z ∈ fixSet A.U :=
  fun u _ => completedMaxUnramified_fix u z hz

theorem re_fix_H0 (A : GaussFieldArithmeticForm S) {z : ℂ_[p]} (hz : z ∈ fixSet A.U) : A.io z ∈ A.H0 := by
  rw [← SetLike.mem_coe, A.H0_eq]
  exact subset_closure (Subfield.subset_closure (Or.inl ⟨z, hz, rfl⟩))

theorem re_y_H0 (A : GaussFieldArithmeticForm S) (j : Fin S.g) : S.y j ∈ A.H0 := by
  rw [← SetLike.mem_coe, A.H0_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

theorem re_H0_le (A : GaussFieldArithmeticForm S) : A.H0 ≤ A.H := by
  rw [A.H_eq]; exact fun a ha => Subfield.subset_closure (Or.inl ha)

theorem re_x_H (A : GaussFieldArithmeticForm S) : S.x ∈ A.H := by
  rw [A.H_eq]; exact Subfield.subset_closure (Or.inr rfl)

theorem re_H0_closed (A : GaussFieldArithmeticForm S) : IsClosed (A.H0 : Set CC) := by
  rw [A.H0_eq]; exact isClosed_closure

theorem norm_zc₂ (a : ℤ_[p]) : ‖zc p a‖ = ‖a‖ := by
  rw [show zc p a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) from rfl, padicComplex_norm_algebraMap,
    PadicInt.padic_norm_e_of_padicInt]

theorem zp_eq_io_zc (A : GaussFieldArithmeticForm S) (a : ℤ_[p]) : S.zp a = A.io (zc p a) := by
  have hc : Continuous (zc p) := (AddMonoidHomClass.isometry_of_norm (zc p) norm_zc₂).continuous
  have h := PadicInt.denseRange_natCast.equalizer S.zp_cont ((continuous_io A).comp hc)
    (funext fun n => by simp)
  exact congrFun h a

theorem re_H_adjoin (A : GaussFieldArithmeticForm S) :
    (A.H : Set CC) = (IntermediateField.adjoin A.H0 {S.x} : Set CC) := by
  rw [A.H_eq]
  change (Subfield.closure ((A.H0 : Set CC) ∪ {S.x}) : Set CC) =
    ((IntermediateField.adjoin A.H0 {S.x}).toSubfield : Set CC)
  rw [IntermediateField.adjoin_toSubfield]
  congr 3
  ext a
  constructor
  · intro ha; exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨b, rfl⟩; exact b.2

theorem re_H_closed [CompleteSpace CC] (A : GaussFieldArithmeticForm S) : IsClosed (A.H : Set CC) := by
  let _ : NontriviallyNormedField A.H0 :=
    { (inferInstance : NormedField A.H0) with
      non_trivial := ⟨(p : A.H0)⁻¹, by
        change 1 < ‖(((p : A.H0)⁻¹ : A.H0) : CC)‖
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hc : ((p : A.H0) : CC) = p := by simp
        rw [Subfield.coe_inv, hc, norm_inv, S.norm_p, inv_inv]
        exact hp1⟩ }
  have : CompleteSpace A.H0 := (re_H0_closed A).completeSpace_coe
  have : FiniteDimensional A.H0 (IntermediateField.adjoin A.H0 {S.x}) :=
    IntermediateField.adjoin.finiteDimensional (isAlgebraicOverSubfield_iff_isIntegral.1 A.x_alg)
  have := Submodule.closed_of_finiteDimensional (𝕜 := A.H0) (E := CC)
    (IntermediateField.adjoin A.H0 {S.x}).toSubalgebra.toSubmodule
  rw [re_H_adjoin]
  exact this

end AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

end
