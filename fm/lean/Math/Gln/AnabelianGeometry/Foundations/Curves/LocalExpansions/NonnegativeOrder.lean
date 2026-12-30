import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.RegularFunctions
import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.RiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ResidueFieldSize

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace SubringNonnegativity

open FunctionFieldLFunctionRoots

theorem th_nonneg_of_mem {ka K k L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k]
    [Field L] [Algebra k L] [Algebra K L] (T : UnitRootTestData ka K k) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m)
    (p b : ℕ) (hT : T.IsBoundedTestData p b) (hD : DualNodeData.IsCompatibleDualData T c D)
    (h2 : ∀ x, B.IsUnif x (algebraMap K L (T.pi (c.bl x) : K)))
    (h3 : ∀ v, {x | c.bl x = v}.ncard = v.deg)
    (h5 : ∀ (E : B.HDiv ka K) (E' : B.HDiv k L), (∀ x, E' x = E (c.bl x)) →
      B.LSp E' = Submodule.span k (algebraMap K L '' (B.LSp E : Set K)))
    (y : L) (hy : y ∈ D.z.1) : 0 ≤ (D.θ y).orderTop := by
  have hK : B.IsFunField ka K := hT.1
  have hL : B.IsFunField k L := hD.1.1
  have hfin : ∀ v, {x | c.bl x = v}.Finite := fun v =>
    Set.finite_of_ncard_ne_zero (by rw [h3]; have := PlaceDegreeResidueCard.deg_pos hK v; omega)
  have hz1 : T.z.deg = 1 := (hT.2.2.2.2.2.1 T.z (Finset.mem_insert_of_mem hT.2.2.2.1)).1
  have exists_place_above₆ : ∀ x, c.bl x = T.z → x = D.z := by
    intro x hx
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((h3 T.z).trans hz1)
    have h1 : x ∈ {x | c.bl x = T.z} := hx
    have h2' : D.z ∈ {x | c.bl x = T.z} := hD.2.2.1
    rw [ha] at h1 h2'
    exact h1.trans h2'.symm
  obtain ⟨E, E', hE0, hE', hyE⟩ := SubringOrderNonneg.exists_mem_riemannRochSpace_of_regular hL c.bl D.z T.z exists_place_above₆ hfin
    (fun V => ⟨_, h2 V⟩) y hy
  exact RiemannRochExpansionNonneg.th_nonneg T c D p b hT hD E hE0 E' (h5 E E' hE') y hyE

end SubringNonnegativity
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
