import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.GaloisFrobeniusLift
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.DegreeMaps
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_galois_frobenius_on_constSet (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) :
    ∃ g : HE.GK K, ∀ c : HE.Cl K, c ∈ constSet ka (HE.Cl K) → g c = c ^ Nat.card ka := by
  obtain ⟨l, hpl, hl⟩ := Nat.exists_infinite_primes (p + 1)
  have hl0 : (l : ka) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff ka p]
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp hl).1 hd
    omega
  obtain ⟨ph, hph⟩ := absGalois_frob l ka K hl hl0 hK
  refine ⟨ph.liftNormal (HE.Cl K), fun c hc => ?_⟩
  have hcM : c ∈ M ka K l := absDeg_const_mem_M ka K l hc
  have h1 := AlgEquiv.liftNormal_commutes ph (HE.Cl K) ⟨c, hcM⟩
  have h2 := hph ⟨c, hcM⟩ hc
  simp only [pow_one] at h2
  rw [h2] at h1
  simpa using h1

end FunctionFieldLFunctionRoots
end G
end PadicSections
