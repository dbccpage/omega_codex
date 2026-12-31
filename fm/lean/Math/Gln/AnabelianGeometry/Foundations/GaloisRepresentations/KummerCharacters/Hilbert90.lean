import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.GaloisCharacter
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_coboundary_hilbert90 (hH9 : AffineCurveCorrespondences.H9) {K k L : Type} [Field K] [Field k] [Field L] [Algebra k L] [Algebra K L]
    (ι : L →ₐ[K] HE.Cl K) (η : HE.GK K →* kˣ) (hη : IsOpen (η.ker : Set (HE.GK K))) :
    ∃ ψ : HE.Cl K, ψ ≠ 0 ∧ ∀ g ∈ (ι.fieldRange).fixingSubgroup, g ψ = ι (algebraMap k L (η g)) * ψ := by
  refine hH9 K ι.fieldRange (fun g => ι (algebraMap k L (η g))) η.ker hη (fun g hg => ⟨fun hU => ?_, fun h hh => ?_⟩)
  · rw [MonoidHom.mem_ker.1 hU]; simp
  · have hfix : g (ι (algebraMap k L (η h))) = ι (algebraMap k L (η h)) :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨_, rfl⟩
    rw [hfix, map_mul, Units.val_mul, map_mul, map_mul]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
