import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.FromGenerators
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.DiscCentre
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.SeparableGenerators
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.ValueAtPoint
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.Main
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem tsum_coeff_mul_zero_pow {B : Type} [NormedField B] (p : PowerSeries B) :
    ∑' n : ℕ, PowerSeries.coeff n p * (0 : B) ^ n = PowerSeries.coeff 0 p := by
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

theorem tsum_coeff_X_mul_pow {B : Type} [NormedField B] (z : B) :
    ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X : PowerSeries B) * z ^ n = z := by
  rw [tsum_eq_single 1 (fun n hn => by simp [PowerSeries.coeff_X, hn])]
  simp

theorem disc_parameter_division_holds : DiscParameterDivision := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd h1 Q j s hA z hz
  have hXc : ∀ i (c : κ), algebraMap (M.Fb i) (L i) (algebraMap κ (M.Fb i) c) = algebraMap B (L i) (algebraMap κ B c) :=
    fun i => (hX i).2.2.2.2.2.2.2.2
  have h1W := hA.2.1
  have hm : ∀ x y, x ∈ DiscRegularSpan X B L j → y ∈ DiscRegularSpan X B L j → x * y ∈ DiscRegularSpan X B L j :=
    fun x y hx hy => (hA.2.2.1 x hx y hy).1
  set e : L (X.w j).1 → B := fun h => ∑' n : ℕ, PowerSeries.coeff n (s h) * z ^ n with he
  have hv : ∀ h ∈ DiscRegularSpan X B L j, Val (Q j z) h (e h) := fun h hh => hA.2.2.2.2.2.2.1 h hh z hz
  have hgW : ∀ x ∈ DiscRegularFunctions X j, algebraMap _ (L (X.w j).1) (M.red (X.w j).1 x) ∈ DiscRegularSpan X B L j :=
    fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  have hes : ∀ x ∈ DiscRegularFunctions X j, e (algebraMap _ (L (X.w j).1) (M.red (X.w j).1 x)) =
      ∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n := by
    intro x hx
    simp only [he, hA.1 x hx, DiscPowerSeries, PowerSeries.coeff_mk]
  have tW := hgW _ (ParameterSeriesShift.parameter_mem_discRegularFunctions X j)
  have heT : e (algebraMap _ (L (X.w j).1) (M.red (X.w j).1 (X.ta j))) = z := by
    simp only [he, hA.1 _ (ParameterSeriesShift.parameter_mem_discRegularFunctions X j), ParameterSeriesShift.discPowerSeries_parameter X h1 j, tsum_coeff_X_mul_pow]
  have main := ParameterDivisionGenerator.claim_of_gen (Q j z) (DiscRegularSpan X B L j) h1W hm e hv _ tW
    ((fun x => algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 x)) '' DiscRegularFunctions X j) rfl ?_
  · intro h hh
    obtain ⟨S', hS', a', ha', hne, heq⟩ := main h hh
    rw [heT] at heq
    exact ⟨S', hS', a', ha', hne, heq⟩
  rintro g hg ⟨x, hx, rfl⟩
  by_cases hz0 : z = 0
  · obtain ⟨x1, hx1, heq⟩ := ParameterSeriesShift.shift0 X h1 L hXc j x hx
    refine ⟨1, ⟨_, hgW x1 hx1⟩, by simp, ?_⟩
    apply Subtype.ext
    simp only [SeriesEvaluationValue.evA_apply, one_mul, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap]
    rw [heT, hz0, map_zero, sub_zero, hes x hx, hz0, ← heq]
    congr 2
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp
  · obtain ⟨ι, hι⟩ := value_at_disc_point_holds l f r k ρ R Ω κ F B P b a ε E Y M τ S X rd h1 j z hz hz0
    have hi := hX (X.w j).1
    have hsep := uniformiserSeparating_holds l κ (M.Fb (X.w j).1) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.2.2.1 (X.w j).2
      (M.red (X.w j).1 (X.ta j)) (X.pl.2.2.2.2 j).2.2.1
    have hmem : ∀ y ∈ DiscRegularFunctions X j, M.red (X.w j).1 y ∈ SeparableGeneratorEvaluation.EmbeddingValueSubalgebra (hXc (X.w j).1) (Q j z) (DiscRegularSpan X B L j) h1W hm e hv ι :=
      fun y hy => ⟨hgW y hy, by rw [hes y hy, hι y hy]⟩
    exact SeparableGeneratorEvaluation.gen_sep (hXc (X.w j).1) (Q j z) (DiscRegularSpan X B L j) h1W hm e hv ι _ _ hsep
      (hmem _ (ParameterSeriesShift.parameter_mem_discRegularFunctions X j)) (hmem x hx)
end PadicSections.G.LocalCurveModels
