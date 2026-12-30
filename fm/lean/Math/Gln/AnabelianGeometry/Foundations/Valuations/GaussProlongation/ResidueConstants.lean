import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.ModelStatement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) {t : F} (U : ValuationSubring F) (hU : LiesOverGaussPoint₂ b t U)

include hU in
theorem algebraMap_integer_mem_prolongation (c : b.O) : algebraMap Ω F c ∈ U := (hU.1 c).2 c.2

def UnitBallToResidueField : b.O →+* IsLocalRing.ResidueField U :=
  (IsLocalRing.residue U).comp (((algebraMap Ω F).comp b.O.subtype).codRestrict U (algebraMap_integer_mem_prolongation b U hU))

theorem ker_le_ker_unitBallToResidueField : RingHom.ker b.r ≤ RingHom.ker (UnitBallToResidueField b U hU) := by
  intro c hc
  rw [RingHom.mem_ker] at hc ⊢
  simp only [UnitBallToResidueField, RingHom.comp_apply]
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hv := (U.valuation_eq_one_iff _).1 hu
  change U.valuation (algebraMap Ω F (c : Ω)) = 1 at hv
  have hc0 : (c : Ω) ≠ 0 := by
    intro h; rw [h, map_zero, map_zero] at hv; exact zero_ne_one hv
  have hinvU : algebraMap Ω F (c : Ω)⁻¹ ∈ U := by
    rw [← U.valuation_le_one_iff, map_inv₀, map_inv₀, hv, inv_one]
  have hinvO : (c : Ω)⁻¹ ∈ b.O := (hU.1 _).1 hinvU
  have h1 : b.r c * b.r ⟨_, hinvO⟩ = 1 := by
    rw [← map_mul, ← map_one b.r]; congr 1; ext; simp [hc0]
  rw [hc, zero_mul] at h1; exact zero_ne_one h1

def ConstantResidueEmbedding : κ →+* IsLocalRing.ResidueField U :=
  (b.r.liftOfSurjective b.ok.2.1) ⟨UnitBallToResidueField b U hU, ker_le_ker_unitBallToResidueField b U hU⟩

theorem constantResidueEmbedding_apply (c : b.O) (h) :
    ConstantResidueEmbedding b U hU (b.r c) = IsLocalRing.residue U ⟨algebraMap Ω F c, h⟩ := by
  rw [ConstantResidueEmbedding, RingHom.liftOfSurjective_comp_apply]; rfl
end
end PadicSections.G.LocalCurveModels
