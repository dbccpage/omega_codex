import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamLimits.TeichmullerRootLimits
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem exists_approx_teichmuller (B : Base p) (m : ℕ) (hm : 0 < m) (r : ℕ → PadicAlgCl p) (hr1 : r 1 = B.π) (hrM : ∀ k, 0 < k → r k ∈ B.M)
    (hrr : ∀ k j, 0 < k → 0 < j → r (k * j) ^ j = r k) (x' : Fl p) (hx' : x' ^ m = B.x)
    (hunt : ((PreTilt.untilt x' : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (r m : ℂ_[p]))
    (hfix : ∀ s ∈ B.M.fixingSubgroup, PadicHodge.σF s x' = x') :
    ∀ κ n : ℕ, ∃ a ∈ B.M, ∃ (r₀ : PadicHodge.Ainf p) (d₀ : PadicHodge.BdRPlus p),
      PadicHodge.aD p (PadicHodge.tm x') - PadicHodge.G.fD p a = (p : PadicHodge.BdRPlus p) ^ n * PadicHodge.aD p r₀ + PadicHodge.G.xiBdRPlus p ^ κ * d₀ := by
  have hπ0 : B.π ≠ 0 := norm_pos_iff.1 B.unif.2.1
  have hρ0 : r m ≠ 0 := by
    intro h0
    have h := hrr 1 m one_pos hm
    rw [one_mul, h0, zero_pow hm.ne', hr1] at h
    exact hπ0 h.symm
  exact ArtinAllFieldsProofs.BdRPlusTeichmullerLimits.lim_teichmuller_root (M := B.M) hm (hrM m hm) hρ0 hx' hunt (fun κ n => B.hD.tm κ n)
end ArtinAllFieldsProofs.PotentialDiagonalisability
