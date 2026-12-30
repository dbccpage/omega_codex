import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem norm_coe_completedMaxUnramified (x : completedMaxUnramified p) : ‖x‖ = ‖(x : ℂ_[p])‖ := rfl

instance nontrivNormedCompletedMaxUnramified : NontriviallyNormedField (completedMaxUnramified p) :=
  { (inferInstance : NormedField (completedMaxUnramified p)) with
    non_trivial := ⟨padicToCompletedUnramified (p := p) ((p : ℚ_[p])⁻¹), by
      change 1 < ‖algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p])⁻¹)‖
      rw [padicComplex_norm_algebraMap, norm_inv, Padic.norm_p, inv_inv]
      exact_mod_cast (Fact.out : p.Prime).one_lt⟩ }

instance isUltrametricDistCompletedMaxUnramified : IsUltrametricDist (completedMaxUnramified p) := inferInstance

instance completeSpaceCompletedMaxUnramified : CompleteSpace (completedMaxUnramified p) := (completedMaxUnramified_closed p).completeSpace_coe

instance charZeroCompletedMaxUnramified : CharZero (completedMaxUnramified p) := inferInstance

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
