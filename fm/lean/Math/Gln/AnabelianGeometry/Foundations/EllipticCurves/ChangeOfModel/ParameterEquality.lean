import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.PowerMapFixedElements
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FontaineTheta.RootOfUnityNorms
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.ReadingInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section CHLa
variable {l : ℕ} [Fact l.Prime] {k k' : FinitePadicSubfield l} {ρ ρ' : ℝ} {f f' : ℕ} {R R' : Type} [NormedCommRing R] [NormedCommRing R']
  {P : HeightTwoPeriodRing k ρ f R} {P' : HeightTwoPeriodRing k' ρ' f' R'} {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem supersingularLift_la_eq (E : El P b a ε) (E' : El P' b a ε) : (E.la : ℂ_[l]) = (E'.la : ℂ_[l]) := by
  obtain ⟨-, -, h1, -, ⟨c, hcj, hcr⟩, -, -⟩ := E.ok
  obtain ⟨-, -, h1', -, ⟨c', hcj', hcr'⟩, -, -⟩ := E'.ok
  have : IsUltrametricDist ℂ_[l] := inferInstance
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have hT : IsPowerPeriodic l (E.la : ℂ_[l]) := ⟨2, by norm_num, by exact_mod_cast congrArg Subtype.val h1⟩
  have hT' : IsPowerPeriodic l (E'.la : ℂ_[l]) := ⟨2, by norm_num, by exact_mod_cast congrArg Subtype.val h1'⟩
  apply eq_of_isPowerPeriodic_of_norm_sub_lt_one hl (LtL_P2_A.norm_prime_padicComplex_lt_one₇ l) hT hT'
  rw [← hcj, ← hcj', ← map_sub]
  by_contra hge
  push Not at hge
  have hle : ‖b.j ((c : Ω) - c')‖ ≤ 1 := by
    rw [map_sub]
    have h1 := (b.ok.2.2.1 c).1 c.2
    have h2 := (b.ok.2.2.1 c').1 c'.2
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_neg]))
  have heq : ‖b.j ((c : Ω) - c')‖ = 1 := le_antisymm hle hge
  have hne : ((c : Ω) - c') ≠ 0 := by
    intro h; rw [h, map_zero, norm_zero] at heq; exact zero_ne_one heq
  have hinv : ((c : Ω) - c')⁻¹ ∈ b.O := by
    rw [b.ok.2.2.1, map_inv₀, norm_inv, heq, inv_one]
  have hd : (c - c' : b.O) = ⟨(c : Ω) - c', b.O.sub_mem c.2 c'.2⟩ := rfl
  have hu : IsUnit (c - c' : b.O) := by
    refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ ?_
    apply Subtype.ext
    show ((c : Ω) - c') * ((c : Ω) - c')⁻¹ = 1
    exact mul_inv_cancel₀ hne
  have hr := hu.map b.r
  rw [map_sub, hcr, hcr', sub_self] at hr
  exact not_isUnit_zero hr
end CHLa
end PadicSections.G.LocalCurveModels
