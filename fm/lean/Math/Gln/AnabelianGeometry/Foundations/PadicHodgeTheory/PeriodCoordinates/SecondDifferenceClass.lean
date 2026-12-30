import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.CoefficientTwist
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ApproximateEquivariance
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section V2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r f : ℕ} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem class_eq_second_difference (hN1 : N1) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : Pic Ω F) (hx : x ∈ M.SameDiscClasses)
    (u : S.K) (hu : IsUnit u) (hxu : X.io ⟨x, hx⟩ = S.C.toCe.cl u)
    (hT : Pic.push (τ σ) (Pic.push (τ σ.symm) x - x) - (Pic.push (τ σ.symm) x - x) ∈ M.SameDiscClasses) :
    X.io ⟨_, hT⟩ = S.C.toCe.cl u - S.C.toCe.cl (CoeffTwist S.C.toLr σ u) -
      S.C.toCe.cl (CoeffTwist S.C.toLr σ.symm u) + S.C.toCe.cl u := by
  have hι : S.C.ι = (IntegerSubring₃ k).subtype := S.V.md.1
  have hσ' := galois_fixing_symm σ hσ
  have htwu : ∀ (τ' : Au l), IsIsometryFixingField k τ' → ∀ w : S.K, IsUnit w → IsUnit (CoeffTwist S.C.toLr τ' w) := fun τ' h' w hw => by
    obtain ⟨w', hw'⟩ := hw.exists_right_inv
    exact isUnit_iff_exists_inv.2 ⟨CoeffTwist S.C.toLr τ' w', by
      rw [← coeffTwist_mul S.C.toLr τ' h'.1, hw', coeffTwist_one S.C.toLr τ' h'.1]⟩
  obtain ⟨u1, -, hU1, he1, hp1, hq1⟩ := exists_unit_io_push_eq_cl_coeffTwist hN1 X σ.symm hσ' x hx
  have c1 := cl_coeffTwist_eq_of_cl_eq hN1 hι σ.symm hσ' u1 u hU1 hu (he1.symm.trans hxu)
  obtain ⟨u2, -, hU2, he2, hp2, hq2⟩ := exists_unit_io_push_eq_cl_coeffTwist hN1 X σ hσ _ hp1
  have c2 := cl_coeffTwist_eq_of_cl_eq hN1 hι σ hσ u2 _ hU2 (htwu _ hσ' u hu) (he2.symm.trans (hq1.trans c1))
  rw [twist_twist_symm S σ hσ] at c2
  obtain ⟨u3, -, hU3, he3, hp3, hq3⟩ := exists_unit_io_push_eq_cl_coeffTwist hN1 X σ hσ x hx
  have c3 := cl_coeffTwist_eq_of_cl_eq hN1 hι σ hσ u3 u hU3 hu (he3.symm.trans hxu)
  have hsub : (⟨_, hT⟩ : M.SameDiscClasses) = (⟨_, hp2⟩ - ⟨_, hp3⟩) - (⟨_, hp1⟩ - ⟨x, hx⟩) :=
    Subtype.ext (by simp only [AddSubgroup.coe_sub, map_sub])
  rw [hsub, map_sub, map_sub, map_sub, hq2, c2, hq3, c3, hq1, c1, hxu]
  abel
end V2
end PadicSections.G.LocalCurveModels
