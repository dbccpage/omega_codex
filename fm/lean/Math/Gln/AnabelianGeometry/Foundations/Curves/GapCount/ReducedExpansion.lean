import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.Defs
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.UniformizerPolynomial
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.PlaceComap
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace ReductionExpansionOrder
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem red_poly {i : Fin M.n} {x : F} (hx : x ∈ M.V i) (c : ℕ → Ω) (hc : ∀ n, c n ∈ b.O) :
    ∀ N : ℕ, (∑ n ∈ Finset.range N, algebraMap Ω F (c n) * x ^ n) ∈ M.V i ∧
      M.red i (∑ n ∈ Finset.range N, algebraMap Ω F (c n) * x ^ n) =
        ∑ n ∈ Finset.range N, algebraMap κ (M.Fb i) (b.r ⟨c n, hc n⟩) * M.red i x ^ n
  | 0 => by
    refine ⟨by rw [Finset.sum_range_zero]; exact (M.V i).zero_mem, ?_⟩
    rw [Finset.sum_range_zero, Finset.sum_range_zero, LtL_D1_PtA.red_zero]
  | N + 1 => by
    obtain ⟨h1, h2⟩ := red_poly hx c hc N
    have hcV : algebraMap Ω F (c N) ∈ M.V i := LtL_D1_PtA.const_mem.2 (hc N)
    have hm : algebraMap Ω F (c N) * x ^ N ∈ M.V i := mul_mem hcV (pow_mem hx N)
    refine ⟨by rw [Finset.sum_range_succ]; exact add_mem h1 hm, ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, PowerSeriesOnDisc.red_add h1 hm, h2, PowerSeriesOnDisc.red_mul hcV (pow_mem hx N),
      PowerSeriesOnDisc.red_pow hx, LtL_D1_PtA.red_const (hc N)]

theorem expand (hM1 : M1) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) :
    ∃ (c : ℕ → Ω) (hcO : ∀ n, c n ∈ b.O), (∀ n : ℕ, b.j (c n) = X.e M.t⁻¹ j n) ∧ ∀ N : ℕ, ∃ q ∈ (X.w j).2.1,
      M.red (X.w j).1 M.t⁻¹ = ∑ n ∈ Finset.range N, algebraMap κ _ (b.r ⟨c n, hcO n⟩) * M.red (X.w j).1 (X.ta j) ^ n +
        M.red (X.w j).1 (X.ta j) ^ N * q := by
  obtain ⟨-, -, polarization_condition, hj⟩ := X.pl
  obtain ⟨-, hta, hU, -⟩ := hj j
  obtain ⟨-, hxp⟩ := X.xp
  have hpole : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (polarization_condition (X.w j)).2 ⟨j, rfl⟩
  obtain ⟨-, htiV, -⟩ := ModelPlaceValues.t_unit M (X.w j).1
  have hreg : ∀ P, M.PlaceReducesTo₂ P (X.w j) → M.t⁻¹ ∈ P.1 := fun P hP => by
    obtain ⟨c, hc, -⟩ := ModelPlaceValues.pole_of_parameter M hP hpole
    exact LtL_D1_PtA.mem_of_val hc
  obtain ⟨c, hcj, hcN⟩ := X.se j M.t⁻¹ hreg
  have hxj := (hxp M.t⁻¹).2.2 j
  have hcO : ∀ n, c n ∈ b.O := fun n => (b.ok.2.2.1 (c n)).2 (by rw [hcj n]; exact (hxj.1.1 htiV) n)
  have htaV : X.ta j ∈ M.V (X.w j).1 := LtL_D1_PtA.nm hM1 hta _
  have hta0 : M.red (X.w j).1 (X.ta j) ≠ 0 := by
    intro h; exact Voc_unif_ne_zero _ hU (by rw [h, map_zero])
  have hvta : (M.V (X.w j).1).valuation (X.ta j) = 1 := LtL_D1_PtA.val_one_of_red htaV hta0
  refine ⟨c, hcO, hcj, fun N => ?_⟩
  obtain ⟨a', ha', he⟩ := hcN N
  obtain ⟨hs, hrs⟩ := red_poly htaV c hcO N
  have hprod : X.ta j ^ N * a' ∈ M.V (X.w j).1 := by rw [← he]; exact sub_mem htiV hs
  have ha'V : a' ∈ M.V (X.w j).1 := by
    have h1 := ((M.V (X.w j).1).valuation_le_one_iff _).2 hprod
    rw [map_mul, map_pow, hvta, one_pow, one_mul] at h1
    exact ((M.V (X.w j).1).valuation_le_one_iff _).1 h1
  obtain ⟨c', hc'j, -⟩ := X.se j a' ha'
  have hx' := (hxp a').2.2 j
  have hc0 : b.j (c' 0) = X.e a' j 0 := by have := hc'j 0; simpa using this
  have hc'O : c' 0 ∈ b.O := (b.ok.2.2.1 _).2 (by rw [hc0]; exact (hx'.1.1 ha'V) 0)
  have hval : Val (X.w j).2 (M.red (X.w j).1 a') (b.r ⟨c' 0, hc'O⟩) := by
    refine (hx'.2.2 ha'V ⟨c' 0, hc'O⟩).2 ⟨?_, fun n hn => ?_⟩
    · show ‖X.e a' j 0 - b.j (c' 0)‖ < 1
      rw [hc0, sub_self, norm_zero]; exact one_pos
    · rw [(hx'.2.1.1 ha') n hn, norm_zero]; exact one_pos
  refine ⟨M.red (X.w j).1 a', ((X.w j).2.1.valuation_le_one_iff _).1 (ResidueValueDivisor.valuation_le_one_of_isVal hval), ?_⟩
  have e1 : M.t⁻¹ = (∑ n ∈ Finset.range N, algebraMap Ω F (c n) * X.ta j ^ n) + X.ta j ^ N * a' := by
    rw [← he]; ring
  rw [e1, PowerSeriesOnDisc.red_add hs hprod, hrs, PowerSeriesOnDisc.red_mul (pow_mem htaV N) ha'V, PowerSeriesOnDisc.red_pow htaV]
end ReductionExpansionOrder
end PadicSections.G.LocalCurveModels
