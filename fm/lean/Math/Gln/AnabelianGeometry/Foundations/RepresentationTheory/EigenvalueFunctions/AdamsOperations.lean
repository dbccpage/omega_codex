import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Defs
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.TracePowerRoots

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial

variable {l : ℕ} [Fact l.Prime]

theorem eigAt_iff_charpoly_eq {n : ℕ} (io : Qb →+* PadicAlgCl l)
    (M : Matrix (Fin n) (Fin n) (PadicAlgCl l)) (A : Multiset Qbˣ) :
    EigAt l io M A ↔ M.charpoly = ((A.map fun a : Qbˣ => io a.val).map fun b => X - C b).prod := by
  unfold EigAt
  simp only [Multiset.pure_def, Multiset.bind_def, Multiset.bind_singleton, Multiset.map_map,
    Function.comp_def]

theorem charpoly_roots_of_eigAt {n : ℕ} (io : Qb →+* PadicAlgCl l)
    (M : Matrix (Fin n) (Fin n) (PadicAlgCl l)) (A : Multiset Qbˣ) (h : EigAt l io M A) :
    M.charpoly.roots = A.map (fun a : Qbˣ => io a.val) := by
  rw [(eigAt_iff_charpoly_eq io M A).1 h]
  exact roots_multiset_prod_X_sub_C _

theorem eigAt_unique {n : ℕ} (io : Qb →+* PadicAlgCl l)
    (M : Matrix (Fin n) (Fin n) (PadicAlgCl l)) (A B : Multiset Qbˣ)
    (hA : EigAt l io M A) (hB : EigAt l io M B) : A = B := by
  have h1 := charpoly_roots_of_eigAt io M A hA
  have h2 := charpoly_roots_of_eigAt io M B hB
  have hinj : Function.Injective (fun a : Qbˣ => io a.val) :=
    io.injective.comp Units.val_injective
  exact Multiset.map_injective hinj (h1.symm.trans h2)

instance infinite_padicAlgCl : Infinite (PadicAlgCl l) :=
  Infinite.of_injective (Nat.cast : ℕ → PadicAlgCl l) Nat.cast_injective

theorem eigAt_pow {n : ℕ} (io : Qb →+* PadicAlgCl l)
    (M : Matrix (Fin n) (Fin n) (PadicAlgCl l)) (A : Multiset Qbˣ) (j : ℕ) (hj : 1 ≤ j)
    (hA : EigAt l io M A) : EigAt l io (M ^ j) (A.map (· ^ j)) := by
  rw [eigAt_iff_charpoly_eq, PadicSections.G.CharpolyPowerTrace.charpoly_pow_eq M j hj, charpoly_roots_of_eigAt io M A hA]
  simp only [Multiset.map_map, Function.comp_def, Units.val_pow_eq_pow_val, map_pow]

theorem eigAt_conj {n : ℕ} (io : Qb →+* PadicAlgCl l)
    (P : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l))
    (M : Matrix (Fin n) (Fin n) (PadicAlgCl l)) (A : Multiset Qbˣ)
    (hA : EigAt l io M A) :
    EigAt l io ((P : Matrix (Fin n) (Fin n) (PadicAlgCl l)) * M *
      ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l)) : Matrix (Fin n) (Fin n) (PadicAlgCl l))) A := by
  unfold EigAt at *
  rw [← hA]
  rw [Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj P M

theorem ofUnitsMultiset_map_pow (A : Multiset Qbˣ) (j : ℕ) :
    ofUnitsMultiset (A.map (· ^ j)) = groupRingPowerMap j (ofUnitsMultiset A) := by
  unfold ofUnitsMultiset groupRingPowerMap
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
