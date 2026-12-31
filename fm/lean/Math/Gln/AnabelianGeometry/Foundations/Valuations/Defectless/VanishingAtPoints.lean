import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.Statement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.NonzeroDeterminant
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem evalAtGenerators_sum_C_mul (M : GaussModel b F) (x : F) {ι : Type} (s : Finset ι) (d : ι → Ω)
    (Y : ι → Polynomial (Polynomial Ω)) :
    EvalAtGenerators M x (∑ k ∈ s, C (C (d k)) * Y k) = ∑ k ∈ s, algebraMap Ω F (d k) * EvalAtGenerators M x (Y k) := by
  simp [EvalAtGenerators, Polynomial.eval₂_finsetSum]

theorem evalAtPoint_sum_C_mul (c ξ : Ω) {ι : Type} (s : Finset ι) (d : ι → Ω) (Y : ι → Polynomial (Polynomial Ω)) :
    EvalAtPoint (∑ k ∈ s, C (C (d k)) * Y k) c ξ = ∑ k ∈ s, d k * EvalAtPoint (Y k) c ξ := by
  simp [EvalAtPoint, Polynomial.map_sum, Polynomial.eval_finsetSum]

theorem evalAtPoint_mul (c ξ : Ω) (Y Z : Polynomial (Polynomial Ω)) :
    EvalAtPoint (Y * Z) c ξ = EvalAtPoint Y c ξ * EvalAtPoint Z c ξ := by
  simp [EvalAtPoint]

theorem evalAtPoint_C_C (c ξ a : Ω) : EvalAtPoint (C (C a)) c ξ = a := by
  simp [EvalAtPoint]

theorem gaussModel_nonempty_places (h0 : M0) (M : GaussModel b F) : Nonempty (Fin M.n) := by
  obtain ⟨-, -, hM⟩ := (h0 l Ω F).2 κ b
  obtain ⟨M', hM't, hn⟩ := hM M.t M.ff.1 M.ff.2.1
  have hG : LiesOverGaussPoint₂ b M'.t (M'.V ⟨0, hn⟩) := (M'.ff.2.2.2 _).2 ⟨_, rfl⟩
  rw [hM't] at hG
  obtain ⟨i, -⟩ := (M.ff.2.2.2 _).1 hG
  exact ⟨i⟩

theorem inv_prime_not_mem_valuationRing (h0 : M0) (b : ConstantFieldWithResidueMap l Ω κ) (F : Type) [Field F] [Algebra Ω F] :
    ((l : Ω))⁻¹ ∉ b.O := by
  obtain ⟨hch, -, -⟩ := (h0 l Ω F).2 κ b
  intro hl
  have hl0 : (l : Ω) ≠ 0 := by
    intro h
    have h2 := congrArg b.j h
    rw [map_natCast, map_zero] at h2
    exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h2
  have hu : IsUnit ((l : ℕ) : b.O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(l : Ω)⁻¹, hl⟩, Subtype.ext ?_⟩
    simp [hl0]
  have hr := hu.map b.r
  rw [map_natCast, CharP.cast_eq_zero] at hr
  exact not_isUnit_zero hr

theorem evalAtGenerators_eq_zero_of_forall_point (h0 : M0) (hb : SupNormIntegralityCriterion) (M : GaussModel b F) (x : F) (P : Polynomial (Polynomial Ω))
    (hX : IsIntegralGenerator M x P) (H : Polynomial (Polynomial Ω))
    (hH : ∀ c ξ, IsIntegralPlanePoint b P c ξ → EvalAtPoint H c ξ = 0) : EvalAtGenerators M x H = 0 := by
  by_contra hne
  obtain ⟨i⟩ := gaussModel_nonempty_places h0 M
  obtain ⟨c, hc⟩ := LtL_holds M i _ hne
  have he := inv_prime_not_mem_valuationRing h0 b F
  have h1 := (hb l Ω κ F b M x P hX (C (C ((l : Ω)⁻¹ * c)) * H)).1 (fun c' ξ hp => by
    rw [evalAtPoint_mul, hH c' ξ hp, mul_zero, map_zero, norm_zero]; exact zero_le_one) i
  have hev : EvalAtGenerators M x (C (C ((l : Ω)⁻¹ * c)) * H) =
      algebraMap Ω F ((l : Ω)⁻¹) * (algebraMap Ω F c * EvalAtGenerators M x H) := by
    simp [EvalAtGenerators, mul_assoc]
  rw [hev] at h1
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 _).2 ⟨i, rfl⟩
  have h2 := ((M.V i).valuation_le_one_iff _).2 h1
  rw [map_mul, hc, mul_one] at h2
  exact he ((hG.1 _).1 (((M.V i).valuation_le_one_iff _).1 h2))

end

end PadicSections.G.LocalCurveModels
