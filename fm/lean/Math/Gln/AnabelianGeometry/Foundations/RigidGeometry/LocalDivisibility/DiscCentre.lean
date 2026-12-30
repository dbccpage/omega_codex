import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalDivisibility.OneDisc
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.CoefficientShift
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ReductionMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace ParameterSeriesShift
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C)

theorem ta_ne_zero₂ (j : Fin (r + 1)) : X.ta j ≠ 0 := by
  intro h
  have hta := (X.pl.2.2.2.2 j).2.2.2
  rw [h, map_zero, map_zero] at hta
  have := congrFun hta 1
  simp at this

theorem parameter_mem_discRegularFunctions (j : Fin (r + 1)) : X.ta j ∈ DiscRegularFunctions X j := by
  have hta := (X.pl.2.2.2.2 j).2.2.2
  refine ⟨((X.xp.2.2 (X.ta j)).2.2.2 j).1.2 fun n => ?_, fun n hn => ?_⟩
  · rw [hta, Pi.single_apply]; split_ifs <;> simp
  · rw [hta, Pi.single_apply, if_neg (by omega)]; simp

theorem red_add_mul (i : Fin M.n) {a c d : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) (hd : d ∈ M.V i) :
    M.red i (a + c * d) = M.red i a + M.red i c * M.red i d := by
  have hs : a + c * d ∈ M.V i := (M.V i).add_mem _ _ ha ((M.V i).mul_mem _ _ hc hd)
  unfold GaussModel.red
  rw [dif_pos hs, dif_pos ha, dif_pos hc, dif_pos hd, ← map_mul, ← map_add]
  rfl

theorem const_mem (i : Fin M.n) (c : b.O) : algebraMap Ω F c ∈ M.V i :=
  (((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 c).2 c.2

theorem red_const (i : Fin M.n) (c : b.O) : M.red i (algebraMap Ω F c) = algebraMap κ (M.Fb i) (b.r c) := by
  unfold GaussModel.red
  rw [dif_pos (const_mem i c)]
  exact (M.rd i).2.2.2 c _

variable {B : Type} [NormedField B] [Algebra κ B] {rd : ℂ_[l] → B} (h1 : ∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c))
include h1

theorem discPowerSeries_parameter (j : Fin (r + 1)) : DiscPowerSeries X rd j (X.ta j) = PowerSeries.X := by
  have hta := (X.pl.2.2.2.2 j).2.2.2
  ext n
  simp only [DiscPowerSeries, PowerSeries.coeff_mk, hta, Pi.single_apply, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst hn; simp [UnitCoefficientShift.reduction_one₅ b h1]
  · rw [if_neg (by exact_mod_cast hn), if_neg hn, UnitCoefficientShift.reduction_zero₆ b h1]

theorem shift0 (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)]
    (hXc : ∀ i (c : κ), algebraMap (M.Fb i) (L i) (algebraMap κ (M.Fb i) c) = algebraMap B (L i) (algebraMap κ B c))
    (j : Fin (r + 1)) (x : F) (hx : x ∈ DiscRegularFunctions X j) : ∃ x1 ∈ DiscRegularFunctions X j,
      algebraMap _ (L (X.w j).1) (M.red (X.w j).1 x) - algebraMap B (L (X.w j).1) (rd (S.C.co (X.ex x) j 0)) =
        algebraMap _ (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) * algebraMap _ (L (X.w j).1) (M.red (X.w j).1 x1) := by
  obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
  have hb : ∀ n, ‖S.C.co (X.ex x) j n‖ ≤ 1 := ((X.xp.2.2 x).2.2.2 j).1.1 hx.1
  obtain ⟨c, hc⟩ := residueSeriesEmbedding_int b k' (hk' j 0) (hb 0)
  have hta := (X.pl.2.2.2.2 j).2.2.2
  have hta0 := ta_ne_zero₂ X j
  have hinv : ∀ m, S.C.co (X.ex (X.ta j)⁻¹) j m = if m = -1 then 1 else 0 :=
    UnitCoefficientShift.co_inv S.C.toLr j hta (by rw [← map_mul, mul_inv_cancel₀ hta0, map_one])
  set x1 := (x - algebraMap Ω F c) * (X.ta j)⁻¹ with hx1
  have hco : ∀ m : ℤ, S.C.co (X.ex x1) j m = S.C.co (X.ex x) j (m + 1) - if m + 1 = 0 then b.j c else 0 := by
    intro m
    rw [hx1, map_mul, UnitCoefficientShift.co_shift S.C.toLr j hinv, map_sub, X.xp.1 c]
    have := S.C.cs (b.j c) j (m + 1)
    simp only [map_sub, Pi.sub_apply]
    rw [this]
  have hx1m : x1 ∈ DiscRegularFunctions X j := by
    refine ⟨((X.xp.2.2 x1).2.2.2 j).1.2 fun n => ?_, fun n hn => ?_⟩
    · rw [hco]
      by_cases h0 : n + 1 = 0
      · rw [if_pos h0, h0, hc, sub_self, norm_zero]; exact zero_le_one
      · rw [if_neg h0, sub_zero]; exact hb _
    · rw [hco]
      by_cases h0 : n + 1 = 0
      · rw [if_pos h0, h0, hc, sub_self, norm_zero]; exact zero_lt_one
      · rw [if_neg h0, sub_zero]; exact hx.2 _ (by omega)
  refine ⟨x1, hx1m, ?_⟩
  have eF : x = algebraMap Ω F c + X.ta j * x1 := by
    rw [hx1]; field_simp; ring
  have hr := red_add_mul (X.w j).1 (const_mem (X.w j).1 c) (parameter_mem_discRegularFunctions X j).1 hx1m.1
  rw [← eF, red_const] at hr
  rw [hr, map_add, map_mul, hXc, ← h1 c, hc]
  ring
end ParameterSeriesShift
end PadicSections.G.LocalCurveModels
