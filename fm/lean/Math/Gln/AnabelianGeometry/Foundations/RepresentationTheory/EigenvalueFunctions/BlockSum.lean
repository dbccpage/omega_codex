import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Defs
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.SumAndProduct

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial Matrix

variable (l : ℕ) [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H]

def repBlockSum {Hs : Subgroup H} {n m : ℕ}
    (ρ : Hs →* GeneralLinearGroup (Fin n) (PadicAlgCl l))
    (σ : Hs →* GeneralLinearGroup (Fin m) (PadicAlgCl l)) :
    Hs →* GeneralLinearGroup (Fin (n + m)) (PadicAlgCl l) :=
  MonoidHom.toHomUnits
    { toFun := fun h => reindexAlgEquiv (PadicAlgCl l) (PadicAlgCl l) finSumFinEquiv
        (fromBlocks (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl l)) 0 0
          (σ h : Matrix (Fin m) (Fin m) (PadicAlgCl l)))
      map_one' := by simp [fromBlocks_one]
      map_mul' := fun a b => by
        rw [← map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, fromBlocks_multiply]
        simp }

def repKronecker {Hs : Subgroup H} {n m : ℕ}
    (ρ : Hs →* GeneralLinearGroup (Fin n) (PadicAlgCl l))
    (σ : Hs →* GeneralLinearGroup (Fin m) (PadicAlgCl l)) :
    Hs →* GeneralLinearGroup (Fin (n * m)) (PadicAlgCl l) :=
  MonoidHom.toHomUnits
    { toFun := fun h => reindexAlgEquiv (PadicAlgCl l) (PadicAlgCl l) finProdFinEquiv
        (kroneckerMap (· * ·) (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl l))
          (σ h : Matrix (Fin m) (Fin m) (PadicAlgCl l)))
      map_one' := by simp [one_kronecker_one]
      map_mul' := fun a b => by
        rw [← map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul]
        congr 1
        exact mul_kronecker_mul _ _ _ _ }

theorem repBlockSum_apply {Hs : Subgroup H} {n m : ℕ}
    (ρ : Hs →* GeneralLinearGroup (Fin n) (PadicAlgCl l))
    (σ : Hs →* GeneralLinearGroup (Fin m) (PadicAlgCl l)) (h : Hs) :
    (repBlockSum l ρ σ h : Matrix (Fin (n + m)) (Fin (n + m)) (PadicAlgCl l)) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl l)) 0 0
          (σ h : Matrix (Fin m) (Fin m) (PadicAlgCl l))) := by
  simp [repBlockSum]

theorem repKronecker_apply {Hs : Subgroup H} {n m : ℕ}
    (ρ : Hs →* GeneralLinearGroup (Fin n) (PadicAlgCl l))
    (σ : Hs →* GeneralLinearGroup (Fin m) (PadicAlgCl l)) (h : Hs) :
    (repKronecker l ρ σ h : Matrix (Fin (n * m)) (Fin (n * m)) (PadicAlgCl l)) =
      reindex finProdFinEquiv finProdFinEquiv
        (kroneckerMap (· * ·) (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl l))
          (σ h : Matrix (Fin m) (Fin m) (PadicAlgCl l))) := by
  simp [repKronecker]

theorem padicCyclotomicIntegers_mono {N N' : ℕ} (h : N ∣ N') : PadicCyclotomicIntegers l N ≤ PadicCyclotomicIntegers l N' := by
  apply Subring.closure_mono
  apply Set.union_subset_union_right
  intro x hx
  obtain ⟨k, rfl⟩ := h
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [pow_mul, hx, one_pow]

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
