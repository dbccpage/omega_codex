import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.LevelPoints
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem exists_nat_div_pow_norm_sub_lt {l : ℕ} [Fact l.Prime] (a : ℚ_[l]) {ε : ℝ} (hε : 0 < ε) :
    ∃ m e : ℕ, ‖a - (m : ℚ_[l]) * ((l : ℚ_[l]) ^ e)⁻¹‖ < ε := by
  have hlne : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hl1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have hl0 : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 hlne
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖a‖ + 1) by positivity) hl1
  have hx : ‖(l : ℚ_[l]) ^ e * a‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    have h1 : ‖(l : ℚ_[l])‖ ^ e * (‖a‖ + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at he
    nlinarith [pow_nonneg hl0.le e, norm_nonneg a]
  let y : ℤ_[l] := ⟨(l : ℚ_[l]) ^ e * a, hx⟩
  have hy : (y : ℚ_[l]) = (l : ℚ_[l]) ^ e * a := rfl
  obtain ⟨m, hm0⟩ := (PadicInt.denseRange_natCast (p := l)).exists_dist_lt y
    (show 0 < ε * ‖(l : ℚ_[l])‖ ^ e by positivity)
  have hm : ‖(l : ℚ_[l]) ^ e * a - (m : ℚ_[l])‖ < ε * ‖(l : ℚ_[l])‖ ^ e := by
    rw [dist_eq_norm, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, hy] at hm0
    exact hm0
  refine ⟨m, e, ?_⟩
  have hle : ((l : ℚ_[l]) ^ e) ≠ 0 := pow_ne_zero _ hlne
  have heq : a - (m : ℚ_[l]) * ((l : ℚ_[l]) ^ e)⁻¹ = ((l : ℚ_[l]) ^ e)⁻¹ * ((l : ℚ_[l]) ^ e * a - m) := by
    field_simp
  rw [heq, norm_mul, norm_inv, norm_pow, inv_mul_lt_iff₀ (pow_pos hl0 e)]
  linarith [hm]

section L
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem torsion_basis_smul_mem_of_levels_mem (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (v : Fin T.w → ℚ_[l])
    (hv : ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) (a : ℚ_[l]) : T.b (a • v) ∈ M.SameDiscClasses := by
  obtain ⟨m, e, hme⟩ := exists_nat_div_pow_norm_sub_lt a (show (0 : ℝ) < 1 / (‖v‖ + 1) by positivity)
  have hsplit : a • v = (m : ℚ_[l]) • (((l : ℚ_[l]) ^ e)⁻¹ • v) + (a - (m : ℚ_[l]) * ((l : ℚ_[l]) ^ e)⁻¹) • v := by
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have h0 : T.b ((a - (m : ℚ_[l]) * ((l : ℚ_[l]) ^ e)⁻¹) • v) = 0 := by
    refine (T.ker _).2 fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    have hvi := norm_le_pi_norm v i
    have h1 : ‖a - (m : ℚ_[l]) * ((l : ℚ_[l]) ^ e)⁻¹‖ * (‖v‖ + 1) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hme
    nlinarith [norm_nonneg (a - (m : ℚ_[l]) * ((l : ℚ_[l]) ^ e)⁻¹), norm_nonneg (v i), norm_nonneg v]
  rw [hsplit, map_add, h0, add_zero, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact AddSubgroup.nsmul_mem _ (hv e) m

def LiftableThetaPart (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) : Submodule ℚ_[l] (Fin T.w → ℚ_[l]) where
  carrier := {v | v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun n => by rw [smul_add, map_add]; exact add_mem (ha.2 n) (hb.2 n)⟩
  zero_mem' := ⟨zero_mem _, fun n => by rw [smul_zero, map_zero]; exact zero_mem _⟩
  smul_mem' c v hv := ⟨Submodule.smul_mem _ c hv.1, fun n => by rw [smul_smul]; exact torsion_basis_smul_mem_of_levels_mem T M v hv.2 _⟩

theorem mem_liftableThetaPart_iff (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) (v : Fin T.w → ℚ_[l]) :
    v ∈ LiftableThetaPart T M φ θ ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses := Iff.rfl

theorem mem_sameDiscClasses_of_liftableThetaPart (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) :
    ∀ v ∈ LiftableThetaPart T M φ θ, T.b v ∈ M.SameDiscClasses := fun v hv => by simpa using hv.2 0

theorem liftableThetaPart_le_thetaPart (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) : LiftableThetaPart T M φ θ ≤ Vp T φ θ :=
  fun _ hv => hv.1
end L
end PadicSections.G.LocalCurveModels
