import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.ShuffleSummand
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

theorem hermitianMatrix_smul₂ {N : ℕ} (r : ℝ) (x : Fin N → Fin N → ℝ) : hm (r • x) = r • hm x := by
  ext a b
  simp only [hm, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

theorem hermitianMatrix_add₃ {N : ℕ} (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b
  simp only [hm, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  push_cast; ring

theorem hermitianMatrix_zero₂ {N : ℕ} : hm (0 : Fin N → Fin N → ℝ) = 0 := by
  ext a b; simp [hm]

def hmL (N : ℕ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := hm
  map_add' := hermitianMatrix_add₃
  map_smul' := hermitianMatrix_smul₂

theorem posDef_comb {m : Type} [Fintype m] {n : ℕ} (w : Fin (n + 1) → ℝ) (P : Fin (n + 1) → Matrix m m ℂ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (hP : ∀ j, (P j).PosDef) : (∑ j, w j • P j).PosDef := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < w k := by
    by_contra h
    push Not at h
    have : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hw j)
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact ((hP k).smul hk).add_posSemidef
    (Matrix.posSemidef_sum _ fun j _ => (hP j).posSemidef.smul (hw j))

theorem pt_mem {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {n : ℕ} (x : Fin (n + 1) → X.H)
    (hx : ∀ i, x i ∈ X.cone) (t : Fin n → ℝ) (ht : t ∈ Setup.simp n) : X.pt x t ∈ X.cone := by
  have hpt : X.pt x t = ∑ j, (Fin.cons (1 - ∑ i, t i) t : Fin (n + 1) → ℝ) j • x j := by
    rw [Fin.sum_univ_succ]
    simp only [Setup.pt, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul,
      ← Finset.sum_smul]
    abel
  intro σ
  have h1 : hm (X.pt x t σ) = ∑ j, (Fin.cons (1 - ∑ i, t i) t : Fin (n + 1) → ℝ) j • hm (x j σ) := by
    rw [hpt, Finset.sum_apply]
    simp only [Pi.smul_apply]
    exact map_sum (hmL N) _ _ |>.trans (by simp [hmL])
  rw [h1]
  refine posDef_comb _ _ (fun j => ?_) ?_ (fun j => hx j σ)
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]; linarith [ht.2]
    · simp only [Fin.cons_succ]; exact ht.1 i
  · rw [Fin.sum_univ_succ]; simp

theorem smul_mem {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (x : X.H) (hx : x ∈ X.cone)
    (r : ℝ) (hr : 0 < r) : r • x ∈ X.cone := by
  intro σ
  rw [Pi.smul_apply, hermitianMatrix_smul₂]
  exact (hx σ).smul hr

theorem measurableSet_simp (n : ℕ) : MeasurableSet (Setup.simp n) := by
  simp only [Setup.simp, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)

end ArtinGaloisProofs.z6cyc2
