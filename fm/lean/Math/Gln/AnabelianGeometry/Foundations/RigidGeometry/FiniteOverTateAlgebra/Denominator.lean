import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.PoleCancellation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C)

theorem t_ne_zero₂ : M.t ≠ 0 := fun h => M.ff.2.1 (h ▸ isAlgebraic_zero)

theorem exists_valuation_one_sub_mul_t_lt_one {a : F} (hA : X.ex a ∈ C.A) (P : HPlace Ω F) (haP : a ∉ P.1) (htP : M.t ∈ P.1) :
    ∃ c : b.O, b.r c = 0 ∧ P.1.valuation (1 - algebraMap Ω F c * M.t) < 1 ∧ 1 - algebraMap Ω F c * M.t ≠ 0 := by
  obtain ⟨j, hOv⟩ := (X.xp.2.2 a).1.1 hA P haP
  have hred : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩
  have hch := LtL_D1_PtA.chart_eq_inv_of_reduction_not_mem hred
  obtain ⟨c, hc1, hc2⟩ := hOv M.t⁻¹ (by rw [hch]; exact self_mem_integralOverChart₂ _)
  have ht0 := t_ne_zero₂ (M := M)
  refine ⟨c, ?_, ?_, ?_⟩
  ·
    set i := (X.w j).1
    set W := (X.w j).2
    have htV := parameter_and_inv_mem_gaussValuation M i
    have h1 : M.red i M.t * M.red i M.t⁻¹ = 1 := by
      rw [← gaussModel_red_mul M i htV.1 htV.2, mul_inv_cancel₀ ht0]
      have := LtL_D1_PtA.red_const (M := M) (i := i) (c := (1 : Ω)) b.O.one_mem
      rw [map_one] at this; rw [this]
      have h1' : b.r ⟨1, b.O.one_mem⟩ = 1 := map_one b.r
      rw [h1', map_one]
    have hinv : M.red i M.t⁻¹ = (M.red i M.t)⁻¹ := eq_inv_of_mul_eq_one_right h1
    have hv1 : 1 < W.1.valuation (M.red i M.t) := by
      rw [← not_le, W.1.valuation_le_one_iff]; exact hred
    have hv2 : W.1.valuation (M.red i M.t⁻¹) < 1 := by
      rw [hinv, map_inv₀]; exact inv_lt_one_of_one_lt₀ hv1
    have hv3 : W.1.valuation (algebraMap κ (M.Fb i) (b.r c)) < 1 := by
      have : algebraMap κ (M.Fb i) (b.r c) = M.red i M.t⁻¹ - (M.red i M.t⁻¹ - algebraMap κ (M.Fb i) (b.r c)) := by ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hv2 hc2)
    by_contra hrc
    have hW := W.2.1 (b.r c)⁻¹
    rw [← W.1.valuation_le_one_iff, map_inv₀, map_inv₀] at hW
    have hpos : 0 < W.1.valuation (algebraMap κ (M.Fb i) (b.r c)) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]
      exact (map_ne_zero _).2 hrc
    have := (inv_le_one₀ hpos).1 hW
    exact absurd hv3 (not_lt.2 this)
  · have heq : 1 - algebraMap Ω F c * M.t = M.t * (M.t⁻¹ - algebraMap Ω F c) := by
      rw [mul_sub, mul_inv_cancel₀ ht0, mul_comm]
    rw [heq, map_mul]
    have htv : P.1.valuation M.t ≤ 1 := (P.1.valuation_le_one_iff _).2 htP
    calc P.1.valuation M.t * P.1.valuation (M.t⁻¹ - algebraMap Ω F c) ≤ P.1.valuation (M.t⁻¹ - algebraMap Ω F c) :=
          mul_le_of_le_one_left' htv
      _ < 1 := hc1
  · intro h0
    apply M.ff.2.1
    refine ⟨1 - Polynomial.C (c : Ω) * Polynomial.X, ?_, ?_⟩
    · intro hp
      have := congrArg (fun q => Polynomial.coeff q 0) hp
      simp at this
    · simp [Polynomial.aeval_def, h0]

theorem integralAfterDenominator_of (hM1 : M1) : IntegralAfterDenominator := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X a hA hb
  haveI : IsAlgClosed Ω := X.pl.1.1.ff.1
  have hF : IsFunField Ω F := M.ff.1
  have hIt := (hM1 l Ω κ F b M M.t (Or.inl rfl)).1
  have hdisc : ∀ i, ∃ j, (X.w j).1 = i := fun i => by
    obtain ⟨W, hW⟩ := PoleOfReducedParameter.pole_of_parameter (M := M) i
    obtain ⟨j, hj⟩ := (X.pl.2.2.2.1 ⟨i, W⟩).1 hW
    exact ⟨j, by rw [hj]⟩
  have haV : ∀ i, a ∈ M.V i := fun i => by
    obtain ⟨j, hj⟩ := hdisc i
    have := ((X.xp.2.2 a).2.2.2 j).1.2 (hb j)
    rwa [hj] at this
  by_cases ha0 : a = 0
  · refine ⟨1, Polynomial.map_one _, ?_⟩
    rw [ha0, mul_zero]; exact isIntegral_zero
  obtain ⟨E, hE⟩ := exists_isDivOf_of_ne_zero₂ hF ha0
  set S := E.support.filter (fun P => a ∉ P.1 ∧ M.t ∈ P.1) with hS
  have hpole : ∀ P ∈ S, ∃ c : b.O, b.r c = 0 ∧ P.1.valuation (1 - algebraMap Ω F c * M.t) < 1 ∧
      1 - algebraMap Ω F c * M.t ≠ 0 := fun P hP => by
    rw [hS, Finset.mem_filter] at hP
    exact exists_valuation_one_sub_mul_t_lt_one X hA P hP.2.1 hP.2.2
  choose! cP hcP using hpole
  have hkill : ∀ P ∈ S, ∃ m : ℕ, (1 - algebraMap Ω F (cP P) * M.t) ^ m * a ∈ P.1 := fun P hP =>
    exists_pow_mul_mem_place hF ha0 (hcP P hP).2.2 P (hcP P hP).2.1
  choose! mP hmP using hkill
  set d : Polynomial b.O := ∏ P ∈ S, (1 - Polynomial.C (cP P) * Polynomial.X) ^ (mP P) with hd
  have hdr : d.map b.r = 1 := by
    rw [hd, Polynomial.map_prod]
    refine Finset.prod_eq_one fun P hP => ?_
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, (hcP P hP).1, map_zero, zero_mul, sub_zero, one_pow]
  have hev : d.eval₂ (ArtinSchreierPicard.up b.O) M.t = ∏ P ∈ S, (1 - algebraMap Ω F (cP P) * M.t) ^ (mP P) := by
    rw [hd, Polynomial.eval₂_finsetProd]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    rfl
  refine ⟨d, hdr, (hIt _).2 ⟨fun i => mul_mem (eval_mem_gaussValuation_and_red_eq_aeval M (parameter_and_inv_mem_gaussValuation M i).1 d).1 (haV i), fun Q htQ => ?_⟩⟩
  have hfac : ∀ P, (1 - algebraMap Ω F (cP P) * M.t) ^ (mP P) ∈ Q.1 := fun P =>
    pow_mem (sub_mem (one_mem _) (mul_mem (Q.2.1 _) htQ)) _
  by_cases haQ : a ∈ Q.1
  · rw [hev]; exact mul_mem (prod_mem fun P _ => hfac P) haQ
  · obtain ⟨π, hπ⟩ := exists_isUnif_of_isFunField hF Q
    have hEQ : E Q ≠ 0 := fun h => haQ ((mem_place_iff_nonneg_of_isDivOf hE Q hπ).2 (le_of_eq h.symm))
    have hQS : Q ∈ S := by
      rw [hS, Finset.mem_filter]; exact ⟨Finsupp.mem_support_iff.2 hEQ, haQ, htQ⟩
    rw [hev, ← Finset.mul_prod_erase S _ hQS, mul_comm ((1 - _) ^ _), mul_assoc]
    exact mul_mem (prod_mem fun P _ => hfac P) (hmP Q hQS)
end
end PadicSections.G.LocalCurveModels
