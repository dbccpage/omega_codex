import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements

noncomputable section

namespace PadicSections
namespace G

open HE Polynomial

section
variable {K : Type} [Field K] (L : Subfield (Cl K)) (hKL : ∀ a : K, algebraMap K (Cl K) a ∈ L)

@[instance_reducible] def BaseAlgebraSubfield : Algebra K L :=
  ({ toFun := fun a => ⟨algebraMap K (Cl K) a, hKL a⟩
     map_one' := by ext; simp
     map_mul' := fun a b => by ext; simp
     map_zero' := by ext; simp
     map_add' := fun a b => by ext; simp } : K →+* L).toAlgebra

include hKL in
theorem normal_closure_over_subfield : Normal L (Cl K) := by
  let _ := BaseAlgebraSubfield L hKL
  have : IsScalarTower K L (Cl K) := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  exact normal_iff.2 fun x =>
    ⟨(Algebra.IsIntegral.isIntegral (R := K) x).tower_top, IsAlgClosed.splits _⟩

def AutOverBase (e : Cl K ≃ₐ[L] Cl K) : GK K :=
  AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun a => e.commutes (⟨algebraMap K (Cl K) a, hKL a⟩ : L))

theorem autOverBase_apply (e : Cl K ≃ₐ[L] Cl K) (x : Cl K) : AutOverBase L hKL e x = e x := rfl

theorem autOverBase_geo (e : Cl K ≃ₐ[L] Cl K) : AutOverBase L hKL e ∈ GeometricGroupOfSubfield L :=
  fun x hx => e.commutes (⟨x, hx⟩ : L)

end

end G
end PadicSections

end
