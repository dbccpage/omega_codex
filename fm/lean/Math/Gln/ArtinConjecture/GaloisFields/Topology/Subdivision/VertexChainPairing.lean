import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.ChainAlgebra
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.Subdivision
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument
open ArtinGalois.Z ArtinGalois.FineTriangulation
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def lift (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {d : ℕ} (t : Fin d → X.H) : Fin d → X.Z := fun i => (t i, a)

def ComponentLiftOnChains (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (d : ℕ) : ((Fin d → X.H) →₀ ℤ) →ₗ[ℤ] ((Fin d → X.Z) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (lift X a)

def prL {d : ℕ} (F : (Fin d → X.Z) → ℂ) : ((Fin d → X.Z) →₀ ℤ) →ₗ[ℤ] ℂ := Finsupp.linearCombination ℤ F

def dF {d : ℕ} (F : (Fin d → X.Z) → ℂ) (τ : Fin (d + 1) → X.Z) : ℂ :=
  ∑ i : Fin (d + 1), (-1 : ℂ) ^ i.val * F (fun x => τ (i.succAbove x))

theorem vertexChain_pairing_eq_sum {d : ℕ} (F : (Fin d → X.Z) → ℂ) (c : (Fin d → X.Z) →₀ ℤ) :
    prL X F c = ∑ σ ∈ c.support, (c σ : ℂ) * F σ := by
  simp [prL, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]

theorem Ml_eq_mapDomain_lift (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (d : ℕ) (c : (Fin d → X.H) →₀ ℤ) :
    ComponentLiftOnChains X a d c = Finsupp.mapDomain (lift X a) c := rfl

theorem pairing_Ml_single (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {d : ℕ} (F : (Fin d → X.Z) → ℂ) (t : Fin d → X.H) (r : ℤ) :
    prL X F (ComponentLiftOnChains X a d (Finsupp.single t r)) = r * F (lift X a t) := by
  simp [Ml_eq_mapDomain_lift, prL, Finsupp.mapDomain_single, Finsupp.linearCombination_single, zsmul_eq_mul]

theorem bd_pair (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (k : ℕ) (F : (Fin (k + 1) → X.Z) → ℂ) (x : (Fin (k + 2) → X.H) →₀ ℤ) :
    prL X F (ComponentLiftOnChains X a (k + 1) (bdM k x)) = prL X (dF X F) (ComponentLiftOnChains X a (k + 2) x) := by
  refine Finsupp.induction_linear x (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) fun t r => ?_
  rw [boundaryMap_single, map_zsmul, map_zsmul, pairing_Ml_single, bdS, map_sum, map_sum]
  simp only [pairing_Ml_single, dF, zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rfl

def PointChainAction (g : GL (Fin N) K) (d : ℕ) : ((Fin d → X.H) →₀ ℤ) →ₗ[ℤ] ((Fin d → X.H) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun s : Fin d → X.H => ⇑(ArtinGaloisProofs.CapProductCycle.hermitianActionLinear X g) ∘ s)

theorem pointChainAction_single (g : GL (Fin N) K) {d : ℕ} (t : Fin d → X.H) (r : ℤ) :
    PointChainAction X g d (Finsupp.single t r) = Finsupp.single (⇑(ArtinGaloisProofs.CapProductCycle.hermitianActionLinear X g) ∘ t) r := by
  simp [PointChainAction, Finsupp.mapDomain_single]

theorem subdivisionMap_pointChainAction (g : GL (Fin N) K) (k : ℕ) (c : (Fin (k + 1) → X.H) →₀ ℤ) :
    sdM k (PointChainAction X g (k + 1) c) = PointChainAction X g (k + 1) (sdM k c) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) fun t r => ?_
  rw [pointChainAction_single, subdivisionMap_single, subdivisionMap_single, map_zsmul, (sdNat_holds X.H X.H (ArtinGaloisProofs.CapProductCycle.hermitianActionLinear X g) k t).1]
  rfl

theorem homotopyMap_pointChainAction (g : GL (Fin N) K) (k : ℕ) (c : (Fin (k + 1) → X.H) →₀ ℤ) :
    hoM k (PointChainAction X g (k + 1) c) = PointChainAction X g (k + 2) (hoM k c) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) fun t r => ?_
  rw [pointChainAction_single, homotopyMap_single, homotopyMap_single, map_zsmul, (sdNat_holds X.H X.H (ArtinGaloisProofs.CapProductCycle.hermitianActionLinear X g) k t).2]
  rfl

theorem subdivision_pow_comm_Pm (g : GL (Fin N) K) (k j : ℕ) (c : (Fin (k + 1) → X.H) →₀ ℤ) :
    (sdM k ^ j) (PointChainAction X g (k + 1) c) = PointChainAction X g (k + 1) ((sdM k ^ j) c) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, subdivisionMap_pointChainAction, ih, Module.End.mul_apply]

theorem Ml_Pm_eq_mapDomain (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (d : ℕ) (c : (Fin d → X.H) →₀ ℤ) :
    ComponentLiftOnChains X (iK K N g • a) d (PointChainAction X g d c) = Finsupp.mapDomain (ArtinGalois.SmallTriangulationOrientation.tr X g) (ComponentLiftOnChains X a d c) := by
  simp only [Ml_eq_mapDomain_lift, PointChainAction, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

theorem pairing_mapDomain_translate {d : ℕ} (F : (Fin d → X.Z) → ℂ) (hF : ∀ g σ, F (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = F σ) (g : GL (Fin N) K)
    (c : (Fin d → X.Z) →₀ ℤ) : prL X F (Finsupp.mapDomain (ArtinGalois.SmallTriangulationOrientation.tr X g) c) = prL X F c := by
  rw [prL, Finsupp.linearCombination_mapDomain]
  congr 2
  funext σ
  exact hF g σ

theorem short_hull {c : ℝ} (hS : X.Std) {d : ℕ} (σ : Fin d → X.Z) (i0 : Fin d) (hb : X.Bdc c (Finset.univ.image σ))
    {y : X.H} (hy : y ∈ convexHull ℝ (Set.range fun i => (σ i).1)) : X.Short c (y, (σ i0).2) := by
  obtain ⟨a, ha, v, hv, hlat, hh⟩ := hb
  have e1 : (σ i0).2 = QuotientGroup.mk a := ha _ (Finset.mem_image_of_mem σ (Finset.mem_univ i0))
  rw [e1]
  refine ArtinGaloisProofs.CapProductCycle.short_of X hS hv hlat (hh y (convexHull_mono ?_ hy))
  rintro _ ⟨i, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨σ i, Finset.mem_image_of_mem σ (Finset.mem_univ i), rfl⟩)

end ArtinGaloisProofs.SubdivisionArgument
