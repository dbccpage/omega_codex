import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.SpanStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Intertwiners
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.LevelPoints
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ]
  [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}
theorem system_representative_unique (X : ModelInDiscsAtInfinity M τ S.C) {y : ℕ → Pic Ω F} {z z' : S.Z} (h : X.PicardSequenceMapsTo y z) (h' : X.PicardSequenceMapsTo y z') : z = z' := by
  apply cover_point_ext_of_levels
  intro n
  obtain ⟨h1, e1⟩ := h n
  obtain ⟨h2, e2⟩ := h' n
  exact e1.trans e2.symm
theorem injective_of_coverInclusionCondition (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι : V →ₗ[ℚ_[l]] S.Z)
    (h : CoverInclusionCondition X T ι) : Function.Injective ι := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply Subtype.ext
  apply eq_zero_of_torsion_points_eq_zero T v.1
  intro n
  obtain ⟨hm, e⟩ := h v n
  rw [hv] at e
  have e0 : X.io ⟨T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1), hm⟩ = X.io ⟨0, M.SameDiscClasses.zero_mem⟩ := by
    rw [← e, show (⟨0, M.SameDiscClasses.zero_mem⟩ : M.SameDiscClasses) = 0 from rfl, map_zero]; rfl
  exact congrArg Subtype.val (X.cls.1 e0)
end D
theorem exists_pow_smul_norm_le_one₂ {l : ℕ} [Fact l.Prime] {w : ℕ} (x : Fin w → ℚ_[l]) :
    ∃ m : ℕ, ∀ i, ‖((l : ℚ_[l]) ^ m • x) i‖ ≤ 1 := by
  have hl : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have hl0 : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have : ∀ i, ∃ m : ℕ, ∀ m' ≥ m, ‖((l : ℚ_[l]) ^ m' • x) i‖ ≤ 1 := by
    intro i
    by_cases hx : x i = 0
    · exact ⟨0, fun m' _ => by simp [hx]⟩
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hx)) hl
    refine ⟨m, fun m' hm' => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
    have h1 : ‖(l : ℚ_[l])‖ ^ m' ≤ ‖(l : ℚ_[l])‖ ^ m := pow_le_pow_of_le_one hl0.le hl.le hm'
    have h2 : ‖(l : ℚ_[l])‖ ^ m * ‖x i‖ < 1 := by
      have := mul_lt_mul_of_pos_right hm (norm_pos_iff.2 hx)
      rwa [inv_mul_cancel₀ (norm_pos_iff.2 hx).ne'] at this
    nlinarith [norm_nonneg (x i)]
  choose m hm using this
  refine ⟨∑ i, m i, fun i => hm i _ ?_⟩
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
theorem ringEquiv_pow_apply_of_fixed {F : Type} [Field F] (s : F ≃+* F) (t : F) (h : s t = t) (n : ℕ) : (s ^ n) t = t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ]; show (s ^ n) (s t) = t; rw [h, ih]
end PadicSections.G.LocalCurveModels
