import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.PrismCochain
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.PrismCombinatorics
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.ClosedForms
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.RelativeCycle
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.LabelHadamardSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.LabelledCapChange ArtinSoluble ArtinGaloisProofs.CapProductCycle

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem ptγ_cone (γ : GL (Fin N) K) : ptγ X γ ∈ X.cone := fun σ => by
  unfold ptγ
  rw [ArtinGaloisProofs.RelativeCycle.hermitianMatrix_hermitianCoords_cancel _ (Matrix.isHermitian_mul_conjTranspose_self _)]
  have hu : IsUnit (γ.val.map σ.1) := γ.isUnit.map (σ.1.mapMatrix (m := Fin N))
  exact Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_of_isUnit hu)

theorem ptγ_mul (g γ : GL (Fin N) K) : ptγ X (g * γ) = X.act g (ptγ X γ) := by
  funext σ
  unfold ptγ Setup.act
  rw [ArtinGaloisProofs.RelativeCycle.hermitianMatrix_hermitianCoords_cancel _ (Matrix.isHermitian_mul_conjTranspose_self _), Units.val_mul, Matrix.map_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

def tuplePoints {m : ℕ} (τ : Fin m → X.Z) (i : ℕ) : X.H := if h : i < m then (τ ⟨i, h⟩).1 else 0
def tupleLabelPoints (L : X.Z → GL (Fin N) K) {m : ℕ} (τ : Fin m → X.Z) (i : ℕ) : X.H :=
  if h : i < m then ptγ X (L (τ ⟨i, h⟩)) else 0

theorem tuplePoints_lt {m : ℕ} (τ : Fin m → X.Z) {i : ℕ} (h : i < m) : tuplePoints X τ i = (τ ⟨i, h⟩).1 := dif_pos h
theorem tupleLabelPoints_lt (L : X.Z → GL (Fin N) K) {m : ℕ} (τ : Fin m → X.Z) {i : ℕ} (h : i < m) :
    tupleLabelPoints X L τ i = ptγ X (L (τ ⟨i, h⟩)) := dif_pos h

theorem prismPt_mem {H : Type} {S : Set H} {xs ys : ℕ → H} {j l : ℕ} (hx : l ≤ j → xs l ∈ S)
    (hy : j < l → ys (l - 1) ∈ S) : prismPt xs ys j l ∈ S := by
  unfold prismPt
  split_ifs with h
  · exact hx h
  · exact hy (by omega)

theorem prismPt_map {H H' : Type} (φ : H → H') {xs ys : ℕ → H} {xs' ys' : ℕ → H'} {j l : ℕ}
    (hx : l ≤ j → xs' l = φ (xs l)) (hy : j < l → ys' (l - 1) = φ (ys (l - 1))) :
    prismPt xs' ys' j l = φ (prismPt xs ys j l) := by
  unfold prismPt
  split_ifs with h
  · exact hx h
  · exact hy (by omega)

def prismP (L : X.Z → GL (Fin N) K) (ϑ : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N) (τ : Fin X.q → X.Z) : X.δ → ℂ :=
  ∑ j ∈ Finset.range X.q, ((-1 : ℂ) ^ j) • X.straightSimplexDeRhamMap ϑ a fun l : Fin (X.q + 1) => prismPt (tuplePoints X τ) (tupleLabelPoints X L τ) j l.val
end

theorem prism_holds : Prism := by
  unfold Prism
  intro K _ _ N X L ϑ hS hL hϑ
  refine ⟨prismP X L ϑ, fun g a u hu τ hτ => ?_, fun hq a τ => ?_, fun a τ hτ => ?_⟩
  · have hq1 : ∀ j ∈ Finset.range X.q, ∀ l : Fin (X.q + 1), prismPt (tuplePoints X τ) (tupleLabelPoints X L τ) j l.val ∈ X.cone := by
      intro j hj l
      have := Finset.mem_range.1 hj
      have := l.isLt
      refine prismPt_mem (fun h => ?_) (fun h => ?_)
      · rw [tuplePoints_lt X τ (by omega)]
        exact hτ _
      · rw [tupleLabelPoints_lt X L τ (by omega)]
        exact ptγ_cone X _
    unfold prismP
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Matrix.mulVec_smul]
    congr 1
    have hpts : (fun l : Fin (X.q + 1) => prismPt (tuplePoints X (ArtinGalois.SmallTriangulationOrientation.tr X g τ)) (tupleLabelPoints X L (ArtinGalois.SmallTriangulationOrientation.tr X g τ)) j l.val) =
        fun l => X.act g (prismPt (tuplePoints X τ) (tupleLabelPoints X L τ) j l.val) := by
      funext l
      have := Finset.mem_range.1 hj
      have := l.isLt
      refine prismPt_map (X.act g) (fun h => ?_) (fun h => ?_)
      · rw [tuplePoints_lt X _ (by omega), tuplePoints_lt X _ (by omega)]
        rfl
      · rw [tupleLabelPoints_lt X L _ (by omega), tupleLabelPoints_lt X L _ (by omega), ← ptγ_mul, ← hL.1 g _ (hτ _)]
        rfl
    rw [hpts]
    exact dRv_eqv X ϑ hϑ.eqv hϑ.lev g a u hu _ (hq1 j hj)
  · unfold prismP
    simp [hq]
  · have hcl : X.Closed0 false ϑ := ⟨hϑ.smooth, hϑ.eqv, hϑ.lev, hϑ.scale, hϑ.basic, hϑ.closed⟩
    funext d
    have hc := prism_comb X.q (fun y => X.straightSimplexDeRhamMap ϑ a y d) (tuplePoints X τ) (tupleLabelPoints X L τ) fun j hj => by
      have h := congrFun (ArtinGalois.Z.deRhamCochainIsCocycle_holds _ N X false X.q ϑ hcl a
        (fun l : Fin (X.q + 2) => prismPt (tuplePoints X τ) (tupleLabelPoints X L τ) j l.val) fun l => by
          have := l.isLt
          refine prismPt_mem (fun h => ?_) (fun h => ?_)
          · rw [tuplePoints_lt X τ (by omega)]
            exact hτ _
          · rw [tupleLabelPoints_lt X L τ (by omega)]
            exact ptγ_cone X _) d
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℂ) ^ i *
        X.straightSimplexDeRhamMap ϑ a (fun l => prismPt (tuplePoints X τ) (tupleLabelPoints X L τ) j (sk i l.val)) d) (X.q + 2)]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
      simp only [Function.comp_def, sk_val]
    have hy : (fun i : Fin (X.q + 1) => ptγ X (L (τ i))) = fun l => tupleLabelPoints X L τ l.val :=
      funext fun l => by rw [tupleLabelPoints_lt X L τ l.isLt]
    have hx : (fun i : Fin (X.q + 1) => (τ i).1) = fun l => tuplePoints X τ l.val :=
      funext fun l => by rw [tuplePoints_lt X τ l.isLt]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    unfold prismP
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy, hx, hc, ← Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ k * ∑ j ∈ Finset.range X.q, (-1 : ℂ) ^ j *
      X.straightSimplexDeRhamMap ϑ a (fun l => prismPt (fun i => tuplePoints X τ (sk k i)) (fun i => tupleLabelPoints X L τ (sk k i)) j l.val) d) (X.q + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjq := Finset.mem_range.1 hj
    congr 2
    funext l
    have := l.isLt
    refine (prismPt_map id (fun h => ?_) (fun h => ?_)).symm
    · rw [tuplePoints_lt X _ (by omega : l.val < X.q), tuplePoints_lt X τ (by rw [← sk_val k ⟨l.val, by omega⟩]; exact Fin.isLt _)]
      simp only [id]
      congr 2
      exact Fin.ext (sk_val k _)
    · rw [tupleLabelPoints_lt X L _ (by omega : l.val - 1 < X.q),
        tupleLabelPoints_lt X L τ (by rw [← sk_val k ⟨l.val - 1, by omega⟩]; exact Fin.isLt _)]
      simp only [id]
      congr 3
      exact Fin.ext (sk_val k _)
end ArtinGaloisProofs.LabelHadamardSplit
