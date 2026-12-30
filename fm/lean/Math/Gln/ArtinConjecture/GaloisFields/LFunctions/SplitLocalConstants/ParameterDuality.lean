import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.DeligneDuality

open scoped NumberField Classical Topology Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory MeasureTheory Finset
open SymmetricPowerDeduction.Loc (dualP)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
open WeilDeligneTheory.E

theorem dn_seg {x : Pt} (a : BoundedIrreducibleWeilCharacter x.k x.P) (j : ℕ) (z : ℂ) :
    dn x (a.1 * seg x j z) = ((locOf x).dual (a, 0)).1.1 * seg x j (1 - z) := by
  funext g
  rw [dual_val]
  show (a.1 g⁻¹ * seg x j z g⁻¹) * nrm x.k x.P 1 g = a.1 g⁻¹ * seg x j (1 - z) g
  by_cases hg : g ∈ x.W
  swap; · simp [BoundedIrreducibleWeilCharacter.not_mem a (show g⁻¹ ∉ x.W by simpa using hg)]
  have hn : ∀ t, nrm x.k x.P t g⁻¹ = nrm x.k x.P (-t) g := fun t => by
    rw [WeilDeligneTheory.nrm, WeilDeligneTheory.nrm, weil_deg_inv₂ weil x hg]; push_cast; congr 1; ring
  rw [mul_assoc]
  congr 1
  simp only [seg, Finset.sum_apply, hn, sum_mul]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have : i ≤ j := by have := mem_range.1 hi; omega
  rw [← Pi.mul_apply, ← nrm_add weil, show j + 1 - 1 - i = j - i by omega, Nat.cast_sub this]
  congr 1
  ring

theorem epsIDual {x : Pt} {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) (a : IrrF x) (z : ℂ) :
    indecomposableEpsilon x ψ a z * indecomposableEpsilon x ψ⁻¹ ((locOf x).dual a) (1 - z) = 1 := by
  obtain ⟨χ, j⟩ := a
  obtain ⟨d1, d2⟩ := WeilDeligneTheory.E.unr_dual (x := x) (χ, j)
  rw [indecomposableEpsilon_eq ψ (χ, j) z, show indecomposableEpsilon x ψ⁻¹ ((locOf x).dual (χ, j)) (1 - z) = _ from indecomposableEpsilon_eq ψ⁻¹ _ _, mul_mul_mul_comm]
  have e : deligneEpsilon x ψ (WeilDeligneTheory.sd x ψ) (χ.1 * seg x j z) *
      deligneEpsilon x ψ⁻¹ (WeilDeligneTheory.sd x ψ⁻¹) (((locOf x).dual (χ, j)).1.1 * seg x j (1 - z)) = 1 := by
    have := eps0Dual g (isLocalWeilCharacter_mul_segment (ch_of_irreducible χ) j z)
    rwa [dn_seg] at this
  show deligneEpsilon x ψ (WeilDeligneTheory.sd x ψ) (χ.1 * seg x j z) *
      deligneEpsilon x ψ⁻¹ (WeilDeligneTheory.sd x ψ⁻¹) (((locOf x).dual (χ, j)).1.1 * seg x j (1 - z)) *
    ((∏ i ∈ range j, xf χ (z + (j : ℂ) / 2 - (i + 1 : ℕ))) *
      ∏ i ∈ range j, xf ((locOf x).dual (χ, j)).1 (1 - z + (j : ℂ) / 2 - (i + 1 : ℕ))) = 1
  rw [e, one_mul, ← prod_range_reflect (fun i => xf ((locOf x).dual (χ, j)).1 (1 - z + (j : ℂ) / 2 - (i + 1 : ℕ))),
    ← prod_mul_distrib]
  refine prod_eq_one fun i hi => ?_
  have : i + 1 ≤ j := mem_range.1 hi
  simp only [xf]
  by_cases h : IsUnramifiedIrreducible χ
  · rw [if_pos h, if_pos (d1.2 h), d2 h, show j - 1 - i + 1 = j - i by omega, Nat.cast_sub (by omega),
      show 1 - z + (j : ℂ) / 2 - ((j : ℂ) - (i : ℂ)) = -(z + (j : ℂ) / 2 - (i + 1 : ℕ)) by push_cast; ring,
      neg_neg, neg_mul_neg, Complex.cpow_neg]
    have h0 := (if_pos h).symm.trans_ne (xf_ne_zero χ (z + (j : ℂ) / 2 - (i + 1 : ℕ)))
    rw [neg_ne_zero, mul_ne_zero_iff, Complex.cpow_neg] at h0
    obtain ⟨a0, b0⟩ := h0
    have b1 : (x.q : ℂ) ^ (z + (j : ℂ) / 2 - (i + 1 : ℕ)) ≠ 0 := fun e => b0 (by rw [e, inv_zero])
    show χ.1 (Phi x.k x.P) * _ * ((χ.1 (Phi x.k x.P))⁻¹ * _) = 1
    rw [mul_mul_mul_comm, mul_inv_cancel₀ a0, one_mul, inv_mul_cancel₀ b1]
  · rw [if_neg h, if_neg (mt d1.1 h), mul_one]

theorem epsPsiDual {x : Pt} {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) (φ : Par x) (s : ℂ) :
    epsPsi x ψ φ s * epsPsi x ψ⁻¹ (dualP φ) (1 - s) = 1 := by
  unfold epsPsi dualP
  rw [Multiset.map_map, ← Multiset.prod_map_mul]
  refine Multiset.prod_eq_one fun c hc => ?_
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hc
  show indecomposableEpsilon x ψ a.1 (s + a.2) * indecomposableEpsilon x ψ⁻¹ ((locOf x).dual a.1) (1 - s + ((-a.2 : ℝ) : ℂ)) = 1
  rw [show 1 - s + ((-a.2 : ℝ) : ℂ) = 1 - (s + a.2) by push_cast; ring]
  exact epsIDual g a.1 _

end ArtinGaloisProofs.SplitTateLocalConstantDuality
