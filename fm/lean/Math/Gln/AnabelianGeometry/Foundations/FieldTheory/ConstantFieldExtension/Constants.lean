import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Statement

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem charP_closure_of_charP_base (p : ℕ) (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] :
    CharP (Cl K) p :=
  charP_of_injective_ringHom ((algebraMap K (Cl K)).comp (algebraMap ka K)).injective p

theorem fixes_closureConstantField_of_fixes_kSet {p : ℕ} (g : GK K) (h : ∀ x ∈ kSet (K := K) p, g x = x) :
    ∀ x ∈ ClosureConstantField (K := K) p, g x = x := by
  intro x hx
  have := RingHom.eqOn_field_closure (f := (g : Cl K →+* Cl K)) (g := RingHom.id (Cl K))
    (s := kSet (K := K) p) (fun y hy => h y hy) hx
  simpa using this

theorem frobenius_on_closureConstantField_of_kSet {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] (g : GK K) (d : ℕ)
    (h : ∀ x ∈ kSet (K := K) p, g x = x ^ (p ^ d)) :
    ∀ x ∈ ClosureConstantField (K := K) p, g x = x ^ (p ^ d) := by
  have := Fact.mk hp
  intro x hx
  have := RingHom.eqOn_field_closure (f := (g : Cl K →+* Cl K))
    (g := iterateFrobenius (Cl K) p d) (s := kSet (K := K) p)
    (fun y hy => by simpa [iterateFrobenius_def] using h y hy) hx
  simpa [iterateFrobenius_def] using this

theorem kSet_subset_closureConstantField {p : ℕ} : kSet (K := K) p ⊆ ClosureConstantField (K := K) p := Subfield.subset_closure

end G
end PadicSections
