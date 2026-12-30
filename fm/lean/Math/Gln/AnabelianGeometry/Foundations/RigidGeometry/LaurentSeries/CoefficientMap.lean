import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.Derivation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.Evaluation
noncomputable section
open Filter Topology Classical PadicSections.G.LtL_L1_A
namespace PadicSections.G.LtL_L1_D
open PadicSections.G.LocalCurveModels

variable {r : ℕ} {S K S' K' : Type} [NormedCommRing S] [NormedCommRing K] [NormedCommRing S']
  [NormedCommRing K'] (L : Lr r S K) (L' : Lr r S' K')

theorem laurentCoeff_of_map_contraction (φ : S →+* S') (hφ : ∀ s, ‖φ s‖ ≤ ‖s‖) (x : K) :
    L'.co (L'.of fun j i => φ (L.co x j i)) = fun j i => φ (L.co x j i) :=
  laurentCoeff_of L' ⟨‖x‖, fun j i => (hφ _).trans (norm_laurentCoeff_le L x j i)⟩ fun j =>
    squeeze_zero_norm (fun i => hφ _) (by simpa using (tendsto_laurentCoeff_atBot L x j).norm)

def LaurentCoeffMapHom (φ : S →+* S') (hφ : ∀ s, ‖φ s‖ ≤ ‖s‖) : K →+* K' where
  toFun x := L'.of fun j i => φ (L.co x j i)
  map_one' := laurentCoeff_injective L' (funext fun j => funext fun i => by
    rw [laurentCoeff_of_map_contraction L L' φ hφ]
    beta_reduce
    rw [laurentCoeff_one L, laurentCoeff_one L']
    split_ifs <;> simp)
  map_mul' x y := laurentCoeff_injective L' (funext fun j => funext fun n => by
    have hcont : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1
      (fun s => by rw [one_mul]; exact hφ s)
    have h1 := (L.mu x y j n).map φ hcont
    have h2 := L'.mu (L'.of fun j i => φ (L.co x j i)) (L'.of fun j i => φ (L.co y j i)) j n
    rw [laurentCoeff_of_map_contraction L L' φ hφ x, laurentCoeff_of_map_contraction L L' φ hφ y] at h2
    rw [laurentCoeff_of_map_contraction L L' φ hφ]
    refine h1.unique ?_
    convert h2 using 1
    funext i
    simp [map_mul])
  map_zero' := laurentCoeff_injective L' (funext fun j => funext fun i => by
    rw [laurentCoeff_of_map_contraction L L' φ hφ]
    simp)
  map_add' x y := laurentCoeff_injective L' (funext fun j => funext fun i => by
    rw [laurentCoeff_add₃, laurentCoeff_of_map_contraction L L' φ hφ, laurentCoeff_of_map_contraction L L' φ hφ, laurentCoeff_of_map_contraction L L' φ hφ]
    beta_reduce
    rw [laurentCoeff_add₃, map_add])

theorem up_laurentCoeffMapHom (φ : S →+* S') (hφ : ∀ s, ‖φ s‖ ≤ ‖s‖) : L.Up L' φ (LaurentCoeffMapHom L L' φ hφ) :=
  fun x j i => by
    show L'.co (L'.of fun j i => φ (L.co x j i)) j i = φ (L.co x j i)
    rw [laurentCoeff_of_map_contraction L L' φ hφ]

end PadicSections.G.LtL_L1_D

namespace PadicSections.G.LocalCurveModels

theorem L1_holds : L1 := fun _r _S _K _ _ L =>
  ⟨PadicSections.G.LtL_L1_A.laurentRing_complete_ultrametric L,
   fun x y => ⟨PadicSections.G.LtL_L1_B.laurentDerivative_mul L x y, PadicSections.G.LtL_L1_B.laurentDerivative_add L x y,
     PadicSections.G.LtL_L1_B.norm_laurentDerivative_le L x, PadicSections.G.LtL_L1_B.residue_laurentDerivative L x⟩,
   fun _ _ j _ hx hy hz => ⟨PadicSections.G.LtL_L1_C.polar_mul_eq_zero L hx hy, PadicSections.G.LtL_L1_C.laurentEval_mul_of_polar_eq_zero L hx hy j hz⟩,
   fun _ _ _ _ L' φ hφ => ⟨PadicSections.G.LtL_L1_D.LaurentCoeffMapHom L L' φ hφ, PadicSections.G.LtL_L1_D.up_laurentCoeffMapHom L L' φ hφ⟩⟩

end PadicSections.G.LocalCurveModels
