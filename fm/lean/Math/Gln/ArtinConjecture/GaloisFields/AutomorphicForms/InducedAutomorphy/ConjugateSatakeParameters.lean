import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.SatakeNormalisation
set_option autoImplicit false
open scoped NumberField Polynomial Matrix Pointwise
open NumberField DworkFamily.St ArtinGalois.Data Polynomial
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem conj_local {K : Fld} [NumberField K] [IsCMField K] (ι : Ql p ≃+* ℂ) {φ : RamanujanSelberg.G K p → ℂ}
    (hφ : RamanujanSelberg.IsCuspForm φ) (e : ℤ) (r : Rep p p) (hcsd : IsConjugateSelfDual₃ K r) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c)
    (hcc : c * c = 1) {P : Ideal Zb} {f : AbsGaloisRat} (hf : IsFrob K P f) (hf' : IsFrob K (c • P) (c * f * c⁻¹))
    {v v' : RamanujanSelberg.Pl K} {a a' : Multiset ℂ} (hsa : RamanujanSelberg.Sat v φ a) (hsa' : RamanujanSelberg.Sat v' φ a')
    (hm : RegularReciprocity.St.MatchAt ι e r P v a) (hm' : RegularReciprocity.St.MatchAt ι e r (c • P) v' a') :
    (p : ℤ) - 1 - e = 0 ∧ a' = a.map (·⁻¹) := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  obtain ⟨Y, hX⟩ := hcsd c hc
  have hfK : f⁻¹ ∈ Gal K := inv_mem hf.1
  have hrel := hX f⁻¹ hfK
  have e1 : c * f⁻¹ * c = (c * f * c⁻¹)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, inv_inv, hci, mul_assoc]
  rw [e1] at hrel
  have hcp := charpoly_eq_charpoly_inv_of_transpose_mul_mul (r f⁻¹) (r (c * f * c⁻¹)⁻¹) Y hrel
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (p : ℤ) - 1 - e := ⟨_, rfl⟩
  have h1 := hm f hf
  have h2 := hm' _ hf'
  unfold RegularReciprocity.St.heckePoly at h1 h2
  rw [← hk] at h1 h2
  rw [← hk]
  have mm : ∀ (w : RamanujanSelberg.Pl K) (b : Multiset ℂ), (b.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ k * z)) =
      ((b.map fun z => (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ k * z).map fun z => X - C z) := by
    intro w b; rw [Multiset.map_map]; rfl
  rw [mm] at h1 h2
  have nz : ∀ (w : RamanujanSelberg.Pl K) (b : Multiset ℂ), RamanujanSelberg.Sat w φ b →
      (0 : ℂ) ∉ b.map (fun z => (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ k * z) := by
    intro w b hb h0
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    have hq : (Real.sqrt (RamanujanSelberg.q w) : ℂ) ≠ 0 := by
      have := q_gt_one w
      exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
    rcases mul_eq_zero.1 hz0 with h | h
    · exact zpow_ne_zero _ hq h
    · have hpr := norm_prod_sat hφ hb
      rw [Multiset.prod_eq_zero (h ▸ hz), norm_zero] at hpr
      exact zero_ne_one hpr
  have hs := key_mat ι (r f⁻¹) (r (c * f * c⁻¹)⁻¹) _ _ (nz v a hsa) (nz v' a' hsa') h1 h2 hcp
  have hk0 : k = 0 := key_num a a' hsa.1 hsa'.1 (Nat.Prime.pos Fact.out) (norm_prod_sat hφ hsa)
    (norm_prod_sat hφ hsa') _ _ (q_gt_one v) (q_gt_one v') k hs
  refine ⟨hk0, ?_⟩
  rw [hk0] at hs
  simpa using hs

end ArtinGaloisProofs.StepWeightsRepresentation
