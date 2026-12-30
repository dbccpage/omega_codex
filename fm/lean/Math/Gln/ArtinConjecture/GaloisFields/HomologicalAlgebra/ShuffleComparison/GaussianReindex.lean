import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.LabelCocycleComparison
open ArtinSoluble.Z.K

variable {J : Type} [Fintype J] [DecidableEq J]

theorem gaussAt_perm (H : J → Matrix J J ℂ) (α : Frac J) (π : Equiv.Perm J) (t : J → ℝ) :
    gaussAt (fun i => H (π i)) α t = (Equiv.Perm.sign π : ℂ) * gaussAt H α (fun i => t (π.symm i)) := by
  unfold gaussAt
  have hs : (∑ i, (t i : ℂ) • H (π i)) = ∑ i, ((t (π.symm i) : ℝ) : ℂ) • H i := by
    rw [← Equiv.sum_comp π (fun i => ((t (π.symm i) : ℝ) : ℂ) • H i)]
    simp
  rw [hs, ← tsum_mul_left]
  congr 1
  funext l
  have hd : (Matrix.of fun i => H (π i) *ᵥ star l).det = (Equiv.Perm.sign π : ℂ) * (Matrix.of fun i => H i *ᵥ star l).det := by
    rw [← Matrix.det_permute]
    rfl
  rw [hd]
  ring

theorem gauss_perm (H : J → Matrix J J ℂ) (α : Frac J) (π : Equiv.Perm J) :
    gauss (fun i => H (π i)) α = (Equiv.Perm.sign π : ℂ) * gauss H α := by
  unfold gauss
  simp_rw [gaussAt_perm H α π]
  rw [integral_const_mul]
  congr 1
  let g := MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) π
  have hg : ∀ t : J → ℝ, g t = fun i => t (π.symm i) := by
    intro t; funext i
    simp [g, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hm : MeasurePreserving g volume volume := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) π
  have hpre : g ⁻¹' {t : J → ℝ | ∀ i, 0 < t i} = {t : J → ℝ | ∀ i, 0 < t i} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hg]
    exact ⟨fun h i => by simpa using h (π i), fun h i => h _⟩
  have := hm.setIntegral_preimage_emb g.measurableEmbedding (gaussAt H α) {t : J → ℝ | ∀ i, 0 < t i}
  rw [hpre] at this
  simpa only [hg] using this


theorem reindex_mulVec_comp {J' : Type} [Fintype J'] [DecidableEq J'] (e : J ≃ J') (M : Matrix J J ℂ) (v : J → ℂ) :
    Matrix.reindex e e M *ᵥ (fun j => v (e.symm j)) = fun j => (M *ᵥ v) (e.symm j) := by
  funext j
  simp only [Matrix.reindex_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M (e.symm j) i * v i)

theorem gaussAt_reindex {J' : Type} [Fintype J'] [DecidableEq J'] (e : J ≃ J') (H : J → Matrix J J ℂ) (α : Frac J)
    (t : J' → ℝ) :
    gaussAt (fun j => Matrix.reindex e e (H (e.symm j))) (fun l u => α (fun i => l (e i)) (fun i => u (e i))) t =
      gaussAt H α (fun i => t (e i)) := by
  unfold gaussAt
  have hs : (∑ j, (t j : ℂ) • Matrix.reindex e e (H (e.symm j))) =
      Matrix.reindex e e (∑ i, ((t (e i) : ℝ) : ℂ) • H i) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
    rw [← Equiv.sum_comp e]
    simp
  rw [hs]
  rw [← (Equiv.arrowCongr e (Equiv.refl ℂ)).tsum_eq]
  congr 1
  funext l
  set M := ∑ i, ((t (e i) : ℝ) : ℂ) • H i
  have hl : (Equiv.arrowCongr e (Equiv.refl ℂ)) l = fun j => l (e.symm j) := by
    funext j; simp [Equiv.arrowCongr_apply]
  have hst : star (fun j => l (e.symm j)) = fun j => (star l) (e.symm j) := rfl
  rw [hl, hst, reindex_mulVec_comp]
  have h1 : (fun i => (fun j => (M *ᵥ star l) (e.symm j)) (e i)) = M *ᵥ star l := by funext i; simp
  have h2 : (fun i => (fun j => l (e.symm j)) (e i)) = l := by funext i; simp
  have h3 : herm (Matrix.reindex e e M) (fun j => l (e.symm j)) (fun j => l (e.symm j)) = herm M l l := by
    unfold herm
    rw [hst, reindex_mulVec_comp]
    simp only [dotProduct]
    exact Equiv.sum_comp e.symm (fun i => l i * (M *ᵥ star l) i)
  have h4 : (Matrix.of fun j => Matrix.reindex e e (H (e.symm j)) *ᵥ fun k => (star l) (e.symm k)).det =
      (Matrix.of fun i => H i *ᵥ star l).det := by
    rw [← Matrix.det_reindex_self e (Matrix.of fun i => H i *ᵥ star l)]
    congr 1
    ext a b
    simp only [Matrix.of_apply]
    rw [reindex_mulVec_comp]
    simp [Matrix.reindex_apply]
  simp only [h2, h3, h4]
  rw [h1]

theorem gauss_reindex {J' : Type} [Fintype J'] [DecidableEq J'] (e : J ≃ J') (H : J → Matrix J J ℂ) (α : Frac J) :
    gauss (fun j => Matrix.reindex e e (H (e.symm j))) (fun l u => α (fun i => l (e i)) (fun i => u (e i))) =
      gauss H α := by
  unfold gauss
  simp_rw [gaussAt_reindex e H α]
  let g := MeasurableEquiv.piCongrLeft (fun _ : J' => ℝ) e
  have hg : ∀ t : J' → ℝ, g.symm t = fun i => t (e i) := by
    intro t
    have : g (fun i => t (e i)) = t := by
      funext j
      simp [g, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    calc g.symm t = g.symm (g (fun i => t (e i))) := by rw [this]
      _ = _ := g.symm_apply_apply _
  have hm : MeasurePreserving g.symm volume volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : J' => ℝ) e).symm g
  have hpre : g.symm ⁻¹' {t : J → ℝ | ∀ i, 0 < t i} = {t : J' → ℝ | ∀ i, 0 < t i} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hg]
    exact ⟨fun h i => by simpa using h (e.symm i), fun h i => h _⟩
  have := hm.setIntegral_preimage_emb g.symm.measurableEmbedding (gaussAt H α) {t : J → ℝ | ∀ i, 0 < t i}
  rw [hpre] at this
  simpa only [hg] using this

end ArtinGaloisProofs.LabelCocycleComparison
