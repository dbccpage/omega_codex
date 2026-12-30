import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.PlacesAbove

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

section Key

variable (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
include hd hu

theorem orderAtPlace_prod {ι : Type} (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0)
    (V : HPlace k F) :
    OrderAtPlace V (∏ i ∈ s, f i) = ∑ i ∈ s, OrderAtPlace V (f i) := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ => ?_) (fun a s ha ih hf => ?_)
  · simp [orderAtPlace_one hu]
  · rw [Finset.prod_insert ha, Finset.sum_insert ha,
      orderAtPlace_mul hd hu (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem key_zero_le_order_sum_add_order_discr [FiniteDimensional F E] {n : ℕ} (bs : Module.Basis (Fin n) F E) (P : HPlace k F)
    (b : Fin n → E) (hint : ∀ i, IsIntegralAtPlace P (b i))
    (htri : ∀ i j, i < j → bs.repr (b i) j = 0) (hne : ∀ i, bs.repr (b i) i ≠ 0)
    (hds : Algebra.discr F bs ≠ 0) :
    0 ≤ 2 * ∑ i, OrderAtPlace P (bs.repr (b i) i) + OrderAtPlace P (Algebra.discr F bs) := by
  let M : Matrix (Fin n) (Fin n) F := fun j i => bs.repr (b i) j
  have hb : b = Matrix.vecMul (fun j => bs j) (M.map (algebraMap F E)) := by
    funext i
    simp only [Matrix.vecMul, dotProduct, M]
    conv_lhs => rw [← bs.sum_repr (b i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]; rfl
  have hdet : M.det = ∏ i, bs.repr (b i) i :=
    Matrix.det_of_isUpperTriangular (fun i j hij => htri j i hij)
  have hdisc : Algebra.discr F b = (∏ i, bs.repr (b i) i) ^ 2 * Algebra.discr F bs := by
    conv_lhs => rw [hb]
    rw [Algebra.discr_of_matrix_vecMul, hdet]
  let _ := PlaceRingAlgebra (E := E) P
  have : IsScalarTower P.1 F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hI : IsIntegral P.1 (Algebra.discr F b) := Algebra.discr_isIntegral F (fun i => hint i)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := P.1) (K := F)).1 hI
  have hmem : Algebra.discr F b ∈ P.1 := by rw [← hy]; exact y.2
  have hprod : ∏ i, bs.repr (b i) i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hne i
  rw [hdisc] at hmem
  have h0 := (mem_place_iff_orderAtPlace_nonneg hd hu (mul_ne_zero (pow_ne_zero 2 hprod) hds) P).1 hmem
  rw [orderAtPlace_mul hd hu (pow_ne_zero 2 hprod) hds, orderAtPlace_pow hd hu hprod,
    orderAtPlace_prod hd hu _ _ (fun i _ => hne i)] at h0
  push_cast at h0
  linarith

end Key

end G
end PadicSections
