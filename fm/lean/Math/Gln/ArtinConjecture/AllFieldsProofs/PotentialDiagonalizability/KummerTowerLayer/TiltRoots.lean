import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.TiltRoots.Basic
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

theorem tiltRoots (x : PadicHodge.Fl p) (π : PadicAlgCl p)
    (hx : ((PreTilt.untilt x : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p])) :
    ∃ r : ℕ → PadicAlgCl p, r 0 = π ∧ (∀ n, r (n + 1) ^ p = r n) ∧
      ∀ h : PadicAbsoluteGaloisGroup₂ p, (∀ n, h (r n) = r n) → PadicHodge.σF h x = x := by
  have hu : ∀ n, ∃ a : PadicAlgCl p, (a : ℂ_[p]) =
      ((PreTilt.untilt (ArtinAllFieldsProofs.TiltRoots₂.rt x n) : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) := fun n =>
    ArtinAllFieldsProofs.TiltRoots₂.root_range (p ^ n) π _ (pow_pos (Fact.out : p.Prime).pos n) (by
      rw [← hx, ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n]
      norm_cast)
  choose r hr using hu
  refine ⟨r, ?_, ?_, ?_⟩
  · apply ArtinAllFieldsProofs.TiltRoots₂.coe_inj
    rw [hr 0]
    exact hx
  · intro n
    apply ArtinAllFieldsProofs.TiltRoots₂.coe_inj
    rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, hr (n + 1), hr n,
      ← ArtinAllFieldsProofs.TiltRoots₂.untilt_tiltRoot_succ_pow x n]
    norm_cast
  · intro h hh
    apply ArtinAllFieldsProofs.TiltRoots₂.ext_untilt
    intro n
    rw [← ArtinAllFieldsProofs.TiltRoots₂.map_tiltRoot, PadicHodge.untilt_σF]
    apply Subtype.ext
    show PadicHodge.σC h ((PreTilt.untilt (ArtinAllFieldsProofs.TiltRoots₂.rt x n) : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = _
    rw [← hr n, PadicHodge.σC_coe, hh n]

end ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
