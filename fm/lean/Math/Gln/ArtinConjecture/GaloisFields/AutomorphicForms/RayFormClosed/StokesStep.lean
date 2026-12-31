import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.SimplexFaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

section wt
variable {n q' : ℕ} (U : Fin (q' + 1) → X.H)

lemma Vw_update_comm (W : Fin n → HermitianPairSpace X) (j : Fin n) (w : HermitianPairSpace X) :
    ConcatenatedVectors U (Function.update W j w) = Function.update (ConcatenatedVectors U W) (⟨j.val, by omega⟩ : Fin (n + 1 + q')) w := by
  funext k
  by_cases hk : k = ⟨j.val, by omega⟩
  · subst hk; simp [ConcatenatedVectors]
  · rw [Function.update_of_ne hk]
    simp only [ConcatenatedVectors]
    split_ifs with h
    · rw [Function.update_of_ne]
      intro e; apply hk; ext; simp [← e]
    · rfl

def contractedFormMultilinear (Ωf : HermitianPairSpace X → HermitianPairSpace X [⋀^Fin (n + 1 + q')]→L[ℝ] ℂ) (p : HermitianPairSpace X) :
    MultilinearMap ℝ (fun _ : Fin n => HermitianPairSpace X) ℂ where
  toFun W := Ωf p (ConcatenatedVectors U W)
  map_update_add' := fun {inst} W j a c => by
    have := Subsingleton.elim inst (instDecidableEqFin n); subst this
    rw [Vw_update_comm, Vw_update_comm, Vw_update_comm, ContinuousAlternatingMap.map_update_add]
  map_update_smul' := fun {inst} W j c a => by
    have := Subsingleton.elim inst (instDecidableEqFin n); subst this
    rw [Vw_update_comm, Vw_update_comm, ContinuousAlternatingMap.map_update_smul]

def wt (Ωf : HermitianPairSpace X → HermitianPairSpace X [⋀^Fin (n + 1 + q')]→L[ℝ] ℂ) (p : HermitianPairSpace X) : HermitianPairSpace X [⋀^Fin n]→L[ℝ] ℂ :=
  { toContinuousMultilinearMap := ⟨contractedFormMultilinear X U Ωf p, multilinearMap_continuous _⟩
    map_eq_zero_of_eq' := fun W i j hW hij =>
      (Ωf p).map_eq_zero_of_eq (ConcatenatedVectors U W) (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩)
        (by simp [ConcatenatedVectors, i.isLt, j.isLt, hW])
        (by intro h; apply hij; ext; simpa using congrArg Fin.val h) }

lemma wt_apply (Ωf : HermitianPairSpace X → HermitianPairSpace X [⋀^Fin (n + 1 + q')]→L[ℝ] ℂ) (p : HermitianPairSpace X) (W : Fin n → HermitianPairSpace X) :
    wt X U Ωf p W = Ωf p (ConcatenatedVectors U W) := rfl

lemma contDiffOn_contractedForm (Ωf : HermitianPairSpace X → HermitianPairSpace X [⋀^Fin (n + 1 + q')]→L[ℝ] ℂ) (hs : ContDiffOn ℝ ∞ Ωf (O2 X)) :
    ContDiffOn ℝ ∞ (wt X U Ωf) (O2 X) :=
  contDiffOn_of_forall_eval _ fun W => (ContinuousAlternatingMap.apply ℝ (HermitianPairSpace X) ℂ (ConcatenatedVectors U W)).contDiff.comp_contDiffOn hs

end wt

lemma stokes_step (hS : StS) {n q' : ℕ} (Ωf : HermitianPairSpace X → HermitianPairSpace X [⋀^Fin (n + 1 + q')]→L[ℝ] ℂ)
    (hs : ContDiffOn ℝ ∞ Ωf (O2 X)) (y : Fin (n + 2) → X.H) (hy : ∀ i, y i ∈ X.cone) {x : X.H} (hx : x ∈ X.cone)
    (U : Fin (q' + 1) → X.H) :
    ∫ t in Setup.simp (n + 1), ∑ i : Fin (n + 1), (-1 : ℂ) ^ i.val *
        fderiv ℝ (fun p => Ωf p (Fin.removeNth (⟨i.val, by omega⟩ : Fin (n + 1 + q' + 1))
          (SplitVectorFamilySucc (fun j => y j.succ - y 0) U))) (X.pt y t, x) (y i.succ - y 0, (0 : X.H)) =
      ∑ j : Fin (n + 2), (-1 : ℂ) ^ j.val * ∫ t in Setup.simp n,
        Ωf (X.pt (y ∘ j.succAbove) t, x)
          (ConcatenatedVectors U (fun i => ((y ∘ j.succAbove) i.succ - (y ∘ j.succAbove) 0, (0 : X.H)))) := by
  have hO := isOpen_pairDomain X
  have hw := contDiffOn_contractedForm X U Ωf hs
  have hc : ∀ t ∈ Setup.simp (n + 1), ContDiffAt ℝ ∞ (fun t => (X.pt y t, x)) t ∧ (X.pt y t, x) ∈ O2 X :=
    fun t ht => ⟨(contDiff_simplexPoint_prod X y x).contDiffAt, pt_mem X y hy t ht, hx⟩
  have h := hS (HermitianPairSpace X) (O2 X) hO n (wt X U Ωf) (fun t => (X.pt y t, x)) hw hc
  unfold simplexFormIntegral at h
  have hL : ∀ t ∈ Setup.simp (n + 1), extDeriv (wt X U Ωf) (X.pt y t, x)
      (fun i => fderiv ℝ (fun t => (X.pt y t, x)) t (Pi.single i 1)) = ∑ i : Fin (n + 1), (-1 : ℂ) ^ i.val *
        fderiv ℝ (fun p => Ωf p (Fin.removeNth (⟨i.val, by omega⟩ : Fin (n + 1 + q' + 1))
          (SplitVectorFamilySucc (fun j => y j.succ - y 0) U))) (X.pt y t, x) (y i.succ - y 0, (0 : X.H)) := by
    intro t ht
    have hd : DifferentiableAt ℝ (wt X U Ωf) (X.pt y t, x) :=
      (hw.contDiffAt (hO.mem_nhds (hc t ht).2)).differentiableAt (by simp)
    simp only [pt_deriv]
    rw [extDeriv_apply hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
    push_cast
    congr 2
    congr 1
    funext p
    rw [wt_apply, ← R2 (fun j => y j.succ - y 0) U i]
  rw [setIntegral_congr_fun (simp_compact _).measurableSet hL] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hf : ((fun t => (X.pt y t, x)) ∘ face j) = fun t => (X.pt (y ∘ j.succAbove) t, x) :=
    funext fun t => by simp only [Function.comp_apply, pt_face]
  simp only [hf, pt_deriv, wt_apply]

end ArtinGaloisProofs.RayFormClosedness
