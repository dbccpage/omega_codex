import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.CompatibleRootsOfUnity

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties Matrix

theorem exists_isCompatibleRootsOfUnity₂ (p l : ℕ) [Fact l.Prime] (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) (hlp : l ≠ p) :
    ∃ ζ : ℕ → Ω, IsCompatibleRootsOfUnity₄ l ζ := by
  haveI : IsAlgClosed Ω := hUm.2.2.1
  haveI : CharP K p := hUm.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hl0 : (l : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    intro hd
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).1 hd).symm
  obtain ⟨ζ, h1, h2⟩ := PadicSections.G.exists_compatible_primitiveRoots₃ (Fact.out : l.Prime) hl0
  exact ⟨ζ, fun j => ⟨h1 j, h2 j⟩⟩

theorem mulVec_mem_padicInt_subring {l : ℕ} [Fact l.Prime] {n n' : Type} [Fintype n] (A : Matrix n' n ℚ_[l]) (v : n → ℚ_[l])
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) (i : n') : (A *ᵥ v) i ∈ PadicInt.subring l := by
  simp only [Matrix.mulVec, dotProduct]
  refine Subring.sum_mem _ fun j _ => Subring.mul_mem _ ?_ ?_
  · exact (PadicInt.mem_subring_iff l).2 (hA i j)
  · exact (PadicInt.mem_subring_iff l).2 (hv j)

end PadicSections.G.ZarhinThetaJacobians
