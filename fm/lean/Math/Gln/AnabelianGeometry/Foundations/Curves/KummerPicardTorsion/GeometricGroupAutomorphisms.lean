import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.DiscreteLogarithmRootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

def RestrictScalarsAut (L : Subfield (Cl K)) (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L)
    (σ : Cl K ≃ₐ[L] Cl K) : GK K :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a => σ.commutes ⟨_, hK a⟩)

theorem restrictScalarsAut_apply₃ (L : Subfield (Cl K)) (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L)
    (σ : Cl K ≃ₐ[L] Cl K) (x : Cl K) : RestrictScalarsAut L hK σ x = σ x := rfl

theorem restrictScalarsAut_mul (L : Subfield (Cl K)) (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L)
    (σ τ : Cl K ≃ₐ[L] Cl K) :
    RestrictScalarsAut L hK (σ * τ) = RestrictScalarsAut L hK σ * RestrictScalarsAut L hK τ := by
  ext x; rfl

theorem restrictScalarsAut_one₂ (L : Subfield (Cl K)) (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L) :
    RestrictScalarsAut L hK 1 = 1 := by
  ext x; rfl

theorem restrictScalarsAut_geo (L : Subfield (Cl K)) (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L)
    (σ : Cl K ≃ₐ[L] Cl K) : RestrictScalarsAut L hK σ ∈ GeometricGroupOfSubfield L := by
  intro x hx
  exact σ.commutes ⟨x, hx⟩

def GeometricElementAsAut (L : Subfield (Cl K)) (g : GK K) (hg : g ∈ GeometricGroupOfSubfield L) :
    Cl K ≃ₐ[L] Cl K :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) (fun x => hg x.1 x.2)

theorem restrictScalarsAut_psi (L : Subfield (Cl K)) (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L)
    (g : GK K) (hg : g ∈ GeometricGroupOfSubfield L) : RestrictScalarsAut L hK (GeometricElementAsAut L g hg) = g := by
  ext x; rfl

theorem geometricElementAsAut_apply (L : Subfield (Cl K)) (g : GK K) (hg : g ∈ GeometricGroupOfSubfield L) (x : Cl K) :
    GeometricElementAsAut L g hg x = g x := rfl

theorem isAlgClosure_subfield_of_algebraMap_mem (L : Subfield (Cl K)) (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L) :
    IsAlgClosure L (Cl K) := by
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨q, hq0, hqx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  let ι : K →+* L := (algebraMap K (Cl K)).codRestrict L hK
  refine ⟨q.map ι, (Polynomial.map_ne_zero_iff ι.injective).mpr hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hqx

end G
end PadicSections

end
