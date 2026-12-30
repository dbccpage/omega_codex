import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.FineTriangulationReduction
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FineTriangulationFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem hermitianMatrix_hermitianCoords_of_conjTranspose {M : Matrix (Fin N) (Fin N) ℂ} (hM : Mᴴ = M) : hm (un M) = M := by
  ext a b
  have hba : M b a = star (M a b) := by
    have := congrFun (congrFun hM a) b
    rw [Matrix.conjTranspose_apply] at this
    rw [← this, star_star]
  apply Complex.ext <;>
  simp only [hm, un, Matrix.of_apply, hba, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
  ring

theorem conjTranspose_hermitianMatrix (x : Fin N → Fin N → ℝ) : (hm x)ᴴ = hm x := by
  ext a b
  simp only [Matrix.conjTranspose_apply, hm, Matrix.of_apply]
  apply Complex.ext <;>
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

theorem act_mul (X : Setup K N) (g h : GL (Fin N) K) (x : X.H) : X.act (g * h) x = X.act g (X.act h x) := by
  funext σ
  show un (((g * h : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).map σ.1 * hm (x σ) *
    (((g * h : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).map σ.1)ᴴ) =
    un ((g : Matrix (Fin N) (Fin N) K).map σ.1 * hm (un ((h : Matrix (Fin N) (Fin N) K).map σ.1 * hm (x σ) *
      ((h : Matrix (Fin N) (Fin N) K).map σ.1)ᴴ)) * ((g : Matrix (Fin N) (Fin N) K).map σ.1)ᴴ)
  have hH : (((h : Matrix (Fin N) (Fin N) K).map σ.1 * hm (x σ) * ((h : Matrix (Fin N) (Fin N) K).map σ.1)ᴴ))ᴴ =
      (h : Matrix (Fin N) (Fin N) K).map σ.1 * hm (x σ) * ((h : Matrix (Fin N) (Fin N) K).map σ.1)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_hermitianMatrix,
      Matrix.mul_assoc]
  rw [hermitianMatrix_hermitianCoords_of_conjTranspose hH, Units.val_mul, Matrix.map_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem vertexAction_mul (X : Setup K N) (g h : GL (Fin N) K) (z : X.Z) : X.vertexAction₂ (g * h) z = X.vertexAction₂ g (X.vertexAction₂ h z) := by
  simp only [Setup.vertexAction₂, act_mul, map_mul, mul_smul]

theorem tr_mul (X : Setup K N) {d : ℕ} (g h : GL (Fin N) K) (ρ : Fin d → X.Z) :
    tr X (g * h) ρ = tr X g (tr X h ρ) := by
  funext i; exact vertexAction_mul X g h (ρ i)

theorem tr_inv (X : Setup K N) {d : ℕ} (g : GL (Fin N) K) (ρ : Fin d → X.Z) : tr X g⁻¹ (tr X g ρ) = ρ := by
  rw [← tr_mul, inv_mul_cancel, tr_one]

theorem reps (X : Setup K N) {d : ℕ} (F : Finset (Fin d → X.Z)) :
    ∃ R ⊆ F, (∀ ρ ∈ R, ∀ ρ' ∈ R, ∀ g, tr X g ρ = ρ' → ρ = ρ') ∧ ∀ a ∈ F, ∃ g, ∃ ρ ∈ R, a = tr X g ρ := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨R, hRs, h1, h2⟩ := ih
    by_cases hc : ∃ g, ∃ ρ ∈ R, a = tr X g ρ
    · refine ⟨R, hRs.trans (Finset.subset_insert _ _), h1, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hc
      · exact h2 b hb
    · refine ⟨insert a R, Finset.insert_subset_insert _ hRs, fun ρ hρ ρ' hρ' g hg => ?_, fun b hb => ?_⟩
      · rcases Finset.mem_insert.1 hρ with h3 | h3 <;> rcases Finset.mem_insert.1 hρ' with h4 | h4
        · rw [h3, h4]
        · subst h3; exact absurd ⟨g⁻¹, ρ', h4, by rw [← hg, tr_inv]⟩ hc
        · subst h4; exact absurd ⟨g, ρ, h3, hg.symm⟩ hc
        · exact h1 ρ h3 ρ' h4 g hg
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact ⟨1, b, Finset.mem_insert_self _ _, (tr_one X b).symm⟩
        · obtain ⟨g, ρ, hρ, e⟩ := h2 b hb
          exact ⟨g, ρ, Finset.mem_insert_of_mem hρ, e⟩

end ArtinGaloisProofs.FineTriangulationFan
