import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.PoleDiscPoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

open ValuationOrderLemmas (ord)
section U2MC6
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

section PS
variable {B' : Type} [NormedField B'] [IsUltrametricDist B']

theorem norm_powerSeries_coeff_mul_le_one {A C : PowerSeries B'} (hA : ∀ n, ‖PowerSeries.coeff n A‖ ≤ 1)
    (hC : ∀ n, ‖PowerSeries.coeff n C‖ ≤ 1) (n : ℕ) : ‖PowerSeries.coeff n (A * C)‖ ≤ 1 := by
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hA _) (norm_nonneg _) (hC _)

omit [IsUltrametricDist B'] in
theorem norm_coeff_X_sub_algebraMap_le_one {z : B'} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.X - algebraMap B' (PowerSeries B') z)‖ ≤ 1 := by
  simp only [map_sub, PowerSeries.coeff_X, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_C]
  rcases n with _ | _ | n
  · simpa using hz
  · simp
  · simp

theorem norm_powerSeries_coeff_pow_le_one {A : PowerSeries B'} (hA : ∀ n, ‖PowerSeries.coeff n A‖ ≤ 1) (m : ℕ) (n : ℕ) :
    ‖PowerSeries.coeff n (A ^ m)‖ ≤ 1 := by
  induction m generalizing n with
  | zero => rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ m ih => rw [pow_succ]; exact norm_powerSeries_coeff_mul_le_one ih hA n

theorem norm_powerSeries_coeff_prod_le_one {ι : Type} (T : Finset ι) (A : ι → PowerSeries B') (hA : ∀ i ∈ T, ∀ n, ‖PowerSeries.coeff n (A i)‖ ≤ 1)
    (n : ℕ) : ‖PowerSeries.coeff n (∏ i ∈ T, A i)‖ ≤ 1 := by
  induction T using Finset.induction_on generalizing n with
  | empty => rw [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi]
    exact norm_powerSeries_coeff_mul_le_one (hA i (Finset.mem_insert_self _ _))
      (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi')) n
end PS

theorem multiplicity_le_ord_at_disc_point (U : TiltedModelCover X Y) (j : Fin (r + 1)) {sm : U.L (X.w j).1 → PowerSeries B} (hs : IsDiscSeriesMap₂ U j sm)
    {hh : U.L (X.w j).1} (hOw : hh ∈ DiscRegularSpan X B U.L j) (hh0 : hh ≠ 0) {ι : Type} (T : Finset ι) (mult : ι → ℕ)
    (pt : ι → B) (hT : ∀ q ∈ T, ‖pt q‖ < 1) {g : ℕ → B} (hg : ∀ n, ‖g n‖ ≤ 1)
    (hfac : sm hh = (∏ q ∈ T, (PowerSeries.X - algebraMap B (PowerSeries B) (pt q)) ^ mult q) * PowerSeries.mk g)
    {q₀ : ι} (hq₀ : q₀ ∈ T) : (mult q₀ : ℤ) ≤ ord (U.Q j (pt q₀)) hh := by
  have : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hF : IsFunField B (U.L (X.w j).1) := (U.xt.1 (X.w j).1).2.2.2.2.2.2.1
  rw [← Finset.mul_prod_erase T _ hq₀, mul_assoc] at hfac
  set G := (∏ q ∈ T.erase q₀, (PowerSeries.X - algebraMap B (PowerSeries B) (pt q)) ^ mult q) * PowerSeries.mk g
  have hG : ∀ n, ‖PowerSeries.coeff n G‖ ≤ 1 := norm_powerSeries_coeff_mul_le_one
    (norm_powerSeries_coeff_prod_le_one _ _ fun q hq n => norm_powerSeries_coeff_pow_le_one (norm_coeff_X_sub_algebraMap_le_one (hT q (Finset.mem_of_mem_erase hq)).le) _ n)
    (fun n => by rw [PowerSeries.coeff_mk]; exact hg n)
  have hfac' : sm hh = (PowerSeries.X - algebraMap B (PowerSeries B) (pt q₀)) ^ mult q₀ *
      PowerSeries.mk fun n => PowerSeries.coeff n G := by
    rw [hfac]; congr 1; ext n; rw [PowerSeries.coeff_mk]
  have hle := hs.2.2.2.2.2.2.2.2.2 hh hOw (pt q₀) (hT q₀ hq₀) (mult q₀) _ ⟨1, hG⟩ hfac'
  have hun := hs.2.2.2.2.2.2.2.2.1 (pt q₀) (hT q₀ hq₀)
  rw [← zpow_natCast] at hle
  exact (ValuationOrderLemmas.le_iff hF _ hh0 hun _).1 hle

theorem clearedChordNumerator_eq_pow_mul (U : TiltedModelCover X Y) (j : Fin (r + 1)) (n : ℕ) {x y : F} (x₀ y₀ m : B) (hxV : x ∈ M.V (X.w j).1)
    (hyV : y ∈ M.V (X.w j).1) :
    ClearedChordNumerator U j n x y x₀ y₀ m = algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j)) ^ (3 * n) *
      (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x) + algebraMap B _ (-m) * algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y) +
        algebraMap B _ (-(x₀ + m * y₀))) := by
  have htV : X.ta j ∈ M.V (X.w j).1 := mem_part_ring_of_integralOverChart_inv _ _ (X.pl.2.2.2.2 j).2.1
  unfold ClearedChordNumerator
  rw [gaussModel_red_mul₃ M _ ((M.V _).pow_mem htV _) hxV, gaussModel_red_mul₃ M _ ((M.V _).pow_mem htV _) hyV,
    red_pow₂ _ htV, map_mul, map_mul, map_pow, Algebra.smul_def, Algebra.smul_def]
  ring

theorem LtL_U2M_C6_line {L' : Type} [Field L'] [Algebra B L'] (xL yL : L') {x₀ y₀ x₁ y₁ : B} (hx : x₁ ≠ x₀)
    (hy : y₁ + y₀ ≠ 0) :
    yL - algebraMap B L' ((y₁ + y₀) / (x₁ - x₀)) * xL - algebraMap B L' (-y₀ - (y₁ + y₀) / (x₁ - x₀) * x₀) =
      algebraMap B L' (-((y₁ + y₀) / (x₁ - x₀))) * (xL + algebraMap B L' (-((x₁ - x₀) / (y₁ + y₀))) * yL +
        algebraMap B L' (-(x₀ + (x₁ - x₀) / (y₁ + y₀) * y₀))) := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.2 hx
  have h1 : (y₁ + y₀) / (x₁ - x₀) * ((x₁ - x₀) / (y₁ + y₀)) = 1 := by field_simp
  have h2 : (y₁ + y₀) / (x₁ - x₀) * x₀ + (y₁ + y₀) / (x₁ - x₀) * ((x₁ - x₀) / (y₁ + y₀)) * y₀ +
      (-y₀ - (y₁ + y₀) / (x₁ - x₀) * x₀) = 0 := by rw [h1]; ring
  have e1 := congrArg (algebraMap B L') h1
  have e2 := congrArg (algebraMap B L') h2
  simp only [map_mul, map_one, map_add, map_zero, map_sub, map_neg] at e1 e2
  simp only [map_neg, map_add, map_mul, map_sub]
  linear_combination (-yL) * e1 - e2
end U2MC6
end PadicSections.G.LocalCurveModels
