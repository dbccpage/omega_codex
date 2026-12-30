import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.HasseWeil
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph)
open TotallyRealModularity (pl SphericalWithParameterAt sE)
noncomputable section
namespace ModularityOverCMFields.PositiveDegreeEigenvalues
open ModularityOverCMFields.Z
variable {K : Fld} [NumberField K]

theorem one_lt_residueCard₁₂ (P : Ideal Zb) [P.IsMaximal] : 1 < GaloisComparison.qq K P := by
  haveI : Finite (𝓞 K ⧸ P.under (𝓞 K)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot K P)
  haveI : Nontrivial (𝓞 K ⧸ P.under (𝓞 K)) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.under (𝓞 K) P).ne_top
  exact Finite.one_lt_card

theorem frobeniusDegree_pow {P : Ideal Zb} {g : G} (h : IsFrob K P g) (d : ℕ) : ActsAsFrobeniusPow₂ K P (g ^ d) d :=
  ⟨pow_mem h.1 d, fun x => Ideal.Quotient.eq.1 (by simpa [map_pow, GaloisComparison.qq] using frob_pow h d x)⟩

theorem frobeniusDegree_mul_inertia {P : Ideal Zb} {g τ : G} {d : ℕ} (h : ActsAsFrobeniusPow₂ K P g d) (hτ : τ ∈ Ine P ⊓ Gal K) : ActsAsFrobeniusPow₂ K P (g * τ) d := by
  refine ⟨mul_mem h.1 hτ.2, fun x => ?_⟩
  have h1 : τ • x - x ∈ P := hτ.1 x
  have h2 : (τ • x) ^ (GaloisComparison.qq K P ^ d) - x ^ (GaloisComparison.qq K P ^ d) ∈ P :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) h1
  have := P.add_mem (h.2 (τ • x)) h2
  rwa [sub_add_sub_cancel, ← mul_smul] at this

theorem frobeniusDegree_inertia_inv_mul {P : Ideal Zb} {g τ : G} {d : ℕ} (h : ActsAsFrobeniusPow₂ K P g d) (hτ : τ ∈ Ine P ⊓ Gal K) :
    ActsAsFrobeniusPow₂ K P (τ⁻¹ * g) d := by
  refine ⟨mul_mem (inv_mem hτ.2) h.1, fun x => ?_⟩
  have h1 : τ⁻¹ • (g • x) - g • x ∈ P := (inv_mem hτ.1 : τ⁻¹ ∈ Ine P) (g • x)
  have := P.add_mem h1 (h.2 x)
  rwa [sub_add_sub_cancel, ← mul_smul] at this

theorem norm_one {a t : ℂ} {b : ℝ} (h : a * t = 1) (hs : a + t = b) (hb : |b| ≤ 2) : ‖a‖ = 1 := by
  have h2 : b ^ 2 ≤ 4 * 1 := by nlinarith [abs_le.1 hb]
  have := EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.norm_sq_eq_of_discriminant_nonpos hs (by simpa using h) h2
  nlinarith [norm_nonneg a]

theorem pair_ne {α : ℂ} (h : α ≠ 0) : α ^ 1 + α⁻¹ ^ 1 ≠ 0 ∨ α ^ 2 + α⁻¹ ^ 2 ≠ 0 := by
  by_contra hn
  push_neg at hn
  have e : α * α⁻¹ = 1 := mul_inv_cancel₀ h
  have : (2 : ℂ) = 0 := by linear_combination (α + α⁻¹) * hn.1 - hn.2 - 2 * e
  norm_num at this
end ModularityOverCMFields.PositiveDegreeEigenvalues
