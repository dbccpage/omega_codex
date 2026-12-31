import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.StableActions
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def GaloisIntertwiners {l : ℕ} [Fact l.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
    (k : FinitePadicSubfield l) (gV : Au l → Module.End ℚ_[l] V) (gW : Au l → Module.End ℚ_[l] W) : Submodule ℚ_[l] (V →ₗ[ℚ_[l]] W) where
  carrier := {j | ∀ σ, IsIsometryFixingField k σ → j ∘ₗ gV σ = gW σ ∘ₗ j}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro σ hσ
    rw [LinearMap.add_comp, LinearMap.comp_add, ha σ hσ, hb σ hσ]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro σ _
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' := by
    intro c j hj
    simp only [Set.mem_ofPred_eq] at hj ⊢
    intro σ hσ
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hj σ hσ]

section L
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem eq_zero_of_torsion_points_eq_zero (T : PicardTorsionBasis l Ω F) (v : Fin T.w → ℚ_[l]) (h : ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) = 0) : v = 0 := by
  have hlne : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  funext i
  by_contra hne
  have hpos : 0 < ‖v i‖ := norm_pos_iff.2 hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (Padic.norm_p_lt_one (p := l))
  have h1 := (T.ker _).1 (h n) i
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow] at h1
  have hl0 : 0 < ‖(l : ℚ_[l])‖ ^ n := pow_pos (norm_pos_iff.2 hlne) n
  rw [inv_mul_le_iff₀ hl0, mul_one] at h1
  linarith

theorem pic_push_injective_of_torsion_basis (hTM : ArtinSchreierPicard.TM) (T : PicardTorsionBasis l Ω F) (s : ConstantPreservingAut₃ Ω F) : Function.Injective (Pic.push s) := by
  obtain ⟨t, ht⟩ := (hTM l Ω F T).2.2.1 s.inv s
  have h1 := (((hTM l Ω F T).2.2.2 s.inv s t).2 ht).1
  have ht1 : t.σ = 1 := by
    rw [ht]
    show s.σ⁻¹ * s.σ = 1
    exact inv_mul_cancel _
  have h2 := (((hTM l Ω F T).2.2.2 t t t).1 ht1).1
  intro x y hxy
  have e := congrArg (Pic.push s.inv) hxy
  have ex : Pic.push t x = x := by rw [h2]; rfl
  have ey : Pic.push t y = y := by rw [h2]; rfl
  rw [← ex, ← ey, h1]
  exact e
end L
end PadicSections.G.LocalCurveModels
