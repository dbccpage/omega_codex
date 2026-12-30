import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.ResidueFieldEmbedding
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.Completeness
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.Main02
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltAlgebraicallyClosed.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem sharp_surjective_of_compatible_roots {l : ℕ} [Fact l.Prime] {B : Type} [Field B] (sh : B →*₀ ℂ_[l])
    (hsys : ∀ ξ : ℕ → ℂ_[l], (∀ n, ξ (n + 1) ^ l = ξ n) → ∃! a : B, ∀ n b, b ^ l ^ n = a → sh b = ξ n)
    (z : ℂ_[l]) : ∃ a : B, sh a = z := by
  let ξ : ℕ → ℂ_[l] := fun n => Nat.rec z (fun _ y => Classical.choose (IsAlgClosed.exists_pow_nat_eq y (Fact.out : l.Prime).pos)) n
  have hc : ∀ n, ξ (n + 1) ^ l = ξ n := fun n =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (ξ n) (Fact.out : l.Prime).pos)
  obtain ⟨a, ha, -⟩ := hsys ξ hc
  exact ⟨a, ha 0 a (by simp)⟩

theorem G2_of (hx : PadicSections.G.SectionDatumSenTheory.ExistsTilt₂) (hc : PadicSections.G.SectionDatumSenTheory.TiltFirstProperty) : G2 := by
  intro l _ Ω κ _ _ b
  have norms_le_uniformBound := PadicSections.G.PadicComplexField.big l
  obtain ⟨B, iF, iC, O, sh, θ, hT⟩ := hx l ℂ_[l] norms_le_uniformBound
  obtain ⟨hadd, hac⟩ := hc l ℂ_[l] B O sh θ norms_le_uniformBound hT
  have hn : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := norms_le_uniformBound.2.2.2
  have hp : Function.Surjective fun a : B => a ^ l := hT.perf.2
  have hsys := hT.sys
  have hl1 : (1 : ℝ) ≤ l := one_le_prime_cast_real sh hadd hn hp
  have hlam : (0 : ℝ) ≤ (l : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hm := norm_sharp_add_le_max hl1 sh hadd
  letI NF : NormedField B := TiltNormedField sh hm
  letI : Algebra κ B := (ResidueFieldToTilt b sh hadd hp hsys).toAlgebra
  have hbw : ∀ x y : B, ‖sh x‖ ≤ 1 → ‖sh y‖ ≤ 1 → ‖sh (x - y)‖ ≤ max ‖sh x - sh y‖ (l : ℝ)⁻¹ :=
    fun x y hx hy => norm_sh_sub_le_max sh hl1 hadd hx hy
  have hfl : ∀ z, sh (Classical.choose (sharp_surjective_of_compatible_roots sh hsys z)) = z :=
    fun z => Classical.choose_spec (sharp_surjective_of_compatible_roots sh hsys z)
  refine ⟨B, NF, inferInstance, ⇑sh, fun z => Classical.choose (sharp_surjective_of_compatible_roots sh hsys z), fun ρ hρ => ?_⟩
  have hlρ : (l : ℝ)⁻¹ ≤ ρ := hρ
  have hρ0 : 0 ≤ ρ := le_trans hlam hlρ
  constructor
  · refine ⟨⟨isUltrametricDist_tiltNormedField sh hm, completeSpace_tiltNormedField sh hadd hn hp hsys, ?_⟩, hac, ?_, ?_, ?_⟩
    · show ‖sh 1‖ ≤ 1
      simp
    · refine ⟨by simpa using hρ0, fun x y hx hy => ⟨le_max_left _ _, ?_, ?_⟩⟩
      · have hx' : ‖sh x‖ ≤ 1 := hx
        have hy' : ‖sh y‖ ≤ 1 := hy
        calc _ ≤ (l : ℝ)⁻¹ * max ‖sh x‖ ‖sh y‖ := hadd x y
          _ ≤ (l : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (max_le hx' hy') hlam
          _ ≤ ρ := by rw [mul_one]; exact hlρ
      · rw [map_mul, sub_self, norm_zero]; exact hρ0
    · refine ⟨?_, fun z w hz hw => ⟨?_, ?_, ?_⟩⟩
      · show ‖sh (Classical.choose (sharp_surjective_of_compatible_roots sh hsys 1) - 1)‖ ≤ ρ
        refine le_trans (hbw _ _ (by rw [hfl]; simp) (by simp)) (max_le ?_ hlρ)
        rw [hfl, map_one, sub_self, norm_zero]; exact hρ0
      · show ‖sh (Classical.choose (sharp_surjective_of_compatible_roots sh hsys z))‖ ≤ max ‖z‖ ρ
        rw [hfl]; exact le_max_left _ _
      · show ‖sh (Classical.choose (sharp_surjective_of_compatible_roots sh hsys (z + w)) - Classical.choose (sharp_surjective_of_compatible_roots sh hsys z)
          - Classical.choose (sharp_surjective_of_compatible_roots sh hsys w))‖ ≤ ρ
        rw [sub_sub]
        have hzw : ‖z + w‖ ≤ 1 := le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hz hw)
        have hs2 : ‖sh (Classical.choose (sharp_surjective_of_compatible_roots sh hsys z) + Classical.choose (sharp_surjective_of_compatible_roots sh hsys w))‖ ≤ 1 :=
          le_trans (hm _ _) (max_le (by rw [hfl]; exact hz) (by rw [hfl]; exact hw))
        refine le_trans (hbw _ _ (by rw [hfl]; exact hzw) hs2) (max_le ?_ hlρ)
        have ha := hadd (Classical.choose (sharp_surjective_of_compatible_roots sh hsys z)) (Classical.choose (sharp_surjective_of_compatible_roots sh hsys w))
        rw [hfl, hfl] at ha
        rw [hfl]
        have e : z + w - sh (Classical.choose (sharp_surjective_of_compatible_roots sh hsys z) + Classical.choose (sharp_surjective_of_compatible_roots sh hsys w)) =
          -(sh (Classical.choose (sharp_surjective_of_compatible_roots sh hsys z) + Classical.choose (sharp_surjective_of_compatible_roots sh hsys w)) - z - w) := by ring
        rw [e, norm_neg]
        calc _ ≤ _ := ha
          _ ≤ (l : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (max_le hz hw) hlam
          _ ≤ ρ := by rw [mul_one]; exact hlρ
      · show ‖sh (Classical.choose (sharp_surjective_of_compatible_roots sh hsys (z * w)) - Classical.choose (sharp_surjective_of_compatible_roots sh hsys z)
          * Classical.choose (sharp_surjective_of_compatible_roots sh hsys w))‖ ≤ ρ
        have hzw : ‖z * w‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hz (norm_nonneg _) hw
        refine le_trans (hbw _ _ (by rw [hfl]; exact hzw) (by rw [map_mul, hfl, hfl]; exact hzw)) (max_le ?_ hlρ)
        rw [map_mul, hfl, hfl, hfl, sub_self, norm_zero]; exact hρ0
    · intro c
      exact sharp_residueFieldToTilt_teichmuller b sh hadd hp hsys c
  · refine ⟨fun x => ⟨rfl, fun hx => ?_⟩, hfl⟩
    show ‖sh (Classical.choose (sharp_surjective_of_compatible_roots sh hsys (sh x)) - x)‖ ≤ ρ
    have hx' : ‖sh x‖ ≤ 1 := hx
    refine le_trans (hbw _ _ (by rw [hfl]; exact hx') hx') (max_le ?_ hlρ)
    rw [hfl, sub_self, norm_zero]; exact hρ0

theorem G2_holds : G2 := G2_of PadicSections.G.SectionDatumSenTheory.tilt_Tx_holds PadicSections.G.SectionDatumSenTheory.tilt_Tc_holds
end PadicSections.G.LocalCurveModels
