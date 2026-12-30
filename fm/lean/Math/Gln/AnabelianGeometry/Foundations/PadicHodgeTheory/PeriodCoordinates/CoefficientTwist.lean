import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.Monomials
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.TwistAdditive
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section R
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  (S : Sv P r)

def CoefficientTwistRingHom (σ : Au l) (hσ : IsIsometryFixingField k σ) : S.K →+* S.K where
  toFun := CoeffTwist S.C.toLr σ
  map_one' := coeffTwist_one S.C.toLr σ hσ.1
  map_mul' := coeffTwist_mul S.C.toLr σ hσ.1
  map_zero' := by
    have h := coeffTwist_sub S.C.toLr σ hσ.1 0 0
    rwa [sub_self, sub_self] at h
  map_add' := coeffTwist_add S.C σ hσ

theorem coefficientTwistRingHom_apply (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : S.K) : CoefficientTwistRingHom S σ hσ x = CoeffTwist S.C.toLr σ x := rfl

theorem galois_fixing_symm (σ : Au l) (hσ : IsIsometryFixingField k σ) : IsIsometryFixingField k σ.symm :=
  ⟨fun z => by rw [← hσ.1 (σ.symm z), RingEquiv.apply_symm_apply], fun a ha => by
    rw [RingEquiv.symm_apply_eq]; exact (hσ.2 a ha).symm⟩

theorem twist_twist_symm (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : S.K) :
    CoeffTwist S.C.toLr σ (CoeffTwist S.C.toLr σ.symm x) = x := by
  apply eq_of_laurentCoeff_eq S.C.toLr
  funext j i
  rw [co_coeffTwist S.C.toLr σ hσ.1, co_coeffTwist S.C.toLr σ.symm (galois_fixing_symm σ hσ).1]
  exact RingEquiv.apply_symm_apply σ _

theorem projection_discMonomial (q : PolarIndex r) (hq : q ∈ S.D.Γ) : S.C.h (DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ))) = DiscMonomial₂ S q.1 (-(q.2 + 1 : ℤ)) := by
  refine (S.C.ft _).2.2.2.2 ⟨fun j i hi => ?_, fun p hp => ?_⟩
  · rw [coeff_discMonomial_apply, if_neg]
    rintro ⟨-, rfl⟩
    omega
  · unfold po
    rw [coeff_discMonomial_apply, if_neg]
    rintro ⟨h1, h2⟩
    apply hp
    have : p.2 = q.2 := by omega
    have hpq : p = q := Prod.ext h1 this
    rw [hpq]; exact hq
end R
end PadicSections.G.LocalCurveModels
