import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.ValuationRings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem exists_finite_representatives_mod_pow (hFin : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite) [IsAlgClosed Ω] [CharZero Ω] (hF : IsFunField Ω F)
    {p : ℕ} (hp : 0 < p) :
    ∃ R : Finset F, (∀ f0 ∈ R, HasDivisibleDivisor₂ Ω p f0) ∧
      ∀ f, HasDivisibleDivisor₂ Ω p f → ∃ f0 ∈ R, ∃ x : F, x ≠ 0 ∧ f = f0 * x ^ p := by
  have hD : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hcard := PadicSections.G.card_divisibleDivisorUnits_quot_eq_picTorsion (k := Ω) (F := F) PadicSections.V.CBaseT_base hD hF hp
  have hfinP : Finite (Pic0Tors Ω F p) :=
    hFin Ω F (Or.inl inferInstance) hF p hp (Nat.cast_ne_zero.2 hp.ne')
  have hne : Nat.card (Pic0Tors Ω F p) ≠ 0 := Nat.card_pos.ne'
  rw [← hcard] at hne
  have hfin := Nat.finite_of_card_ne_zero hne
  set G := PadicSections.G.divisibleDivisorUnits Ω F p
  set H := (PadicSections.G.twPow F p).subgroupOf G
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun x : G ⧸ H => (((Quotient.out x : G) : Fˣ) : F)), ?_, ?_⟩
  · intro f0 hf0
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf0
    obtain ⟨E, hE⟩ := (Quotient.out x : G).2
    exact ⟨E, Units.ne_zero _, hE⟩
  · rintro f ⟨E, hf0, hE⟩
    let u : G := ⟨Units.mk0 f hf0, E, hE⟩
    set x : G ⧸ H := QuotientGroup.mk u
    refine ⟨(((Quotient.out x : G) : Fˣ) : F), Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
    have hmem : (Quotient.out x)⁻¹ * u ∈ H := by
      rw [← QuotientGroup.eq]; exact QuotientGroup.out_eq' x
    obtain ⟨y, hy⟩ := (Subgroup.mem_subgroupOf.1 hmem)
    refine ⟨(y : F), Units.ne_zero y, ?_⟩
    have h1 : ((y : Fˣ) : F) ^ p = (((Quotient.out x : G) : Fˣ) : F)⁻¹ * f := by
      have := congrArg (fun z : Fˣ => (z : F)) hy
      simpa [u] using this
    rw [h1]; field_simp

end
end PadicSections.G.LocalCurveModels
