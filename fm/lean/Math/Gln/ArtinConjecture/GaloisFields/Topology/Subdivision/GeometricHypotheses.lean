import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.VertexChainPairing
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument
open ArtinGalois.Z ArtinGalois.FineTriangulation Filter
open scoped Classical

def UniformLengthRatioContinuity : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (d : ℕ) (t : Fin d → X.H),
  (∀ i, t i ∈ X.cone) → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ convexHull ℝ (Set.range t), ∀ y' ∈ convexHull ℝ (Set.range t),
    ‖y - y'‖ ≤ δ → ∀ (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (v : Fin N → K), X.scaleFreeLength (y, q) v ≤ 4 * X.scaleFreeLength (y', q) v

def HullSmall4 : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (d : ℕ)
  (τ : Fin d → X.Z) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), (∀ i, (τ i).1 ∈ X.cone) → (∀ i, (τ i).2 = q) → ArtinGalois.SmallTriangulationOrientation.Small X τ →
  ∀ y ∈ convexHull ℝ (Set.range fun i => (τ i).1), ∀ y' ∈ convexHull ℝ (Set.range fun i => (τ i).1),
    ∀ v : Fin N → K, X.scaleFreeLength (y, q) v ≤ 4 * X.scaleFreeLength (y', q) v

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def pts {d : ℕ} (σ : Fin d → X.Z) : Fin d → X.H := fun i => (σ i).1

def Phi (k j : ℕ) : ((Fin (k + 1) → X.H) →₀ ℤ) →ₗ[ℤ] ((Fin (k + 2) → X.H) →₀ ℤ) :=
  ∑ i ∈ Finset.range j, (hoM k).comp (sdM k ^ i)

theorem Phi_apply (k j : ℕ) (x : (Fin (k + 1) → X.H) →₀ ℤ) :
    Phi X k j x = ∑ i ∈ Finset.range j, hoM k ((sdM k ^ i) x) := by
  simp [Phi]

theorem iteratedHomotopy_pointChainAction (g : GL (Fin N) K) (k j : ℕ) (x : (Fin (k + 1) → X.H) →₀ ℤ) :
    Phi X k j (PointChainAction X g (k + 1) x) = PointChainAction X g (k + 2) (Phi X k j x) := by
  simp only [Phi_apply, map_sum, subdivision_pow_comm_Pm, homotopyMap_pointChainAction]

def fF (k j : ℕ) (F : (Fin (k + 2) → X.Z) → ℂ) (u : Fin (k + 1) → X.Z) : ℂ :=
  prL X F (ComponentLiftOnChains X (u 0).2 (k + 2) (Phi X k j (Finsupp.single (pts X u) 1)))

theorem fF_translate_invariant (k j : ℕ) (F : (Fin (k + 2) → X.Z) → ℂ) (hF : ∀ g σ, F (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = F σ)
    (g : GL (Fin N) K) (u : Fin (k + 1) → X.Z) : fF X k j F (ArtinGalois.SmallTriangulationOrientation.tr X g u) = fF X k j F u := by
  have e1 : Finsupp.single (pts X (ArtinGalois.SmallTriangulationOrientation.tr X g u)) (1 : ℤ) = PointChainAction X g (k + 1) (Finsupp.single (pts X u) 1) := by
    rw [pointChainAction_single]; rfl
  unfold fF
  rw [e1, iteratedHomotopy_pointChainAction]
  show prL X F (ComponentLiftOnChains X (iK K N g • (u 0).2) (k + 2) _) = _
  rw [Ml_Pm_eq_mapDomain, pairing_mapDomain_translate X F hF]

theorem phi_bd (k j : ℕ) (F : (Fin (k + 2) → X.Z) → ℂ) (σ : Fin (k + 2) → X.Z) (hσ : ∀ i i', (σ i).2 = (σ i').2) :
    prL X F (ComponentLiftOnChains X (σ 0).2 (k + 2) (Phi X k j (bdM k (Finsupp.single (pts X σ) 1)))) =
      ∑ i : Fin (k + 2), (-1 : ℂ) ^ i.val * fF X k j F (fun x => σ (i.succAbove x)) := by
  rw [boundaryMap_single, one_smul, bdS, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul]
  simp only [fF]
  rw [hσ (i.succAbove 0) 0]
  push_cast
  rfl

end ArtinGaloisProofs.SubdivisionArgument
