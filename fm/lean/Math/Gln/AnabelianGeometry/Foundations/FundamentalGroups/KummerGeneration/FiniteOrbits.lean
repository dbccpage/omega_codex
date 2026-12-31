import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.LayerStability

namespace PadicSections
namespace G
namespace LayerLinearAction

open B FrattiniLayerStability

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

def lin (j : ℕ) (σ : FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j) :
    twT K F E l S →ₗ[UltralimitFunctionField.FrattiniLayerField K F E l j S] twT K F E l S where
  toFun := fun t => (σ : towerGaloisGroup₂ K F E l S) t
  map_add' := fun a b => map_add _ a b
  map_smul' := fun m t => by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
    congr 1
    exact (IntermediateField.mem_fixedField_iff _ _).mp m.2 σ σ.2

theorem lin_apply (j : ℕ) (σ : FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j) (t : twT K F E l S) :
    lin j σ t = (σ : towerGaloisGroup₂ K F E l S) t := rfl

theorem lin_pow (j : ℕ) (σ : FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j) (t : twT K F E l S) :
    ∀ n : ℕ, (lin j σ ^ n) t = ((σ : towerGaloisGroup₂ K F E l S) ^ n) t
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ', Module.End.mul_apply, lin_pow j σ t n, pow_succ', AlgEquiv.mul_apply, lin_apply]

theorem frattiniLayer_le_succ (j : ℕ) : UltralimitFunctionField.FrattiniLayerField K F E l j S ≤ UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S := by
  intro w hw
  rw [IntermediateField.mem_fixedField_iff] at hw ⊢
  exact fun τ hτ => hw τ (frattini_succ_le_towerGaloisGroup j hτ)

theorem alg_int [Algebra.IsAlgebraic F E] (x : twT K F E l S) : IsIntegral F x := by
  have : IsIntegral F (x : E) := (Algebra.IsAlgebraic.isAlgebraic (x : E)).isIntegral
  exact (isIntegral_algHom_iff (twT K F E l S).val Subtype.val_injective).mp this

theorem orb_fin [Algebra.IsAlgebraic F E] (j : ℕ) (x : twT K F E l S) :
    (Set.range fun σ : FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j => (σ : towerGaloisGroup₂ K F E l S) x).Finite := by
  refine (Polynomial.rootSet_finite (minpoly F x) (twT K F E l S)).subset ?_
  rintro _ ⟨σ, rfl⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero (alg_int x), ?_⟩
  have := Polynomial.aeval_algHom_apply (σ : towerGaloisGroup₂ K F E l S).toAlgHom x (minpoly F x)
  rw [minpoly.aeval, map_zero] at this
  exact this

end LayerLinearAction
end G
end PadicSections
