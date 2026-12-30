import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.Assembly
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientLattice.FieldUnique
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientLattice.LinearDescent
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientLattice.DenseCommutation
set_option autoImplicit false
open NumberField Matrix ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.ZZ
noncomputable section

theorem ArtinGalois.CoefficientLatticeShape.eUniq_holds : ArtinGalois.CoefficientLatticeShape.AdelicEmbeddingExtensionUnique := ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.eUniq

theorem ArtinGalois.CoefficientLatticeShape.intertwinerIntegralDescent_holds : ArtinGalois.CoefficientLatticeShape.IntertwinerIntegralDescent := ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.intertwinerIntegralDescent_core

theorem ArtinGalois.CoefficientLatticeShape.schurU_holds : ArtinGalois.CoefficientLatticeShape.SchurU := by
  unfold ArtinGalois.CoefficientLatticeShape.SchurU
  intro p _ B K _ N k O n V hV A hA
  classical
  obtain ⟨_, _, d, ξ, e, X, Y, hHW, he, hXY, hYX, hVe⟩ := hV
  have hBg : ∀ g : FiniteAdelicGeneralLinear₂ K N, (∀ w, cpt w g ∈ RamanujanSelberg.KO w N) →
      Y * A * X * ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.kroneckerOfTransposes (fun σ => ξ σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹)) =
      ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.kroneckerOfTransposes (fun σ => ξ σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹)) * (Y * A * X) := by
    intro g hg
    have h := hA g hg
    rw [hVe g] at h
    set T := ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.kroneckerOfTransposes (fun σ => ξ σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹))
    have hT : (Matrix.of fun a b : ∀ σ, Fin (d σ) =>
        ∏ σ, ξ σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹) (b σ) (a σ)) = T := rfl
    rw [hT] at h
    calc Y * A * X * T = Y * A * X * T * (Y * X) := by rw [hYX, Matrix.mul_one]
      _ = Y * (A * (X * T * Y)) * X := by simp only [Matrix.mul_assoc]
      _ = Y * (X * T * Y * A) * X := by rw [h]
      _ = Y * X * T * (Y * A * X) := by simp only [Matrix.mul_assoc]
      _ = T * (Y * A * X) := by rw [hYX, Matrix.one_mul]
  have hall := ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.dense_comm B.ι ξ (fun σ => (hHW σ).1) (Y * A * X) fun y => by
    refine ⟨fun σ => Matrix.GeneralLinearGroup.map (e σ) (ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.gPt p y)⁻¹, fun σ i j => ?_,
      hBg _ (ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.component_point_mem_maximalCompact p y)⟩
    show e σ (((ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.gPt p y)⁻¹ : FiniteAdelicGeneralLinear₂ K N).val i j) = _
    rw [ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.gPt_inv p y (e σ) (he σ).1]
    exact (he σ).2 _
  have hd : ∀ σ, 0 < d σ := by
    intro σ
    obtain ⟨v, hv, -⟩ := (hHW σ).2.2
    rcases Nat.eq_zero_or_pos (d σ) with h0 | h0
    · exfalso
      apply hv
      funext i
      exact absurd i.2 (by omega)
    · exact h0
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.LatticeSpanEmbeddingMatrix.comm_scalar hd ξ (fun σ => (hHW σ).2.1) (Y * A * X) hall
  refine ⟨c, ?_⟩
  calc A = X * Y * A * (X * Y) := by rw [hXY, Matrix.one_mul, Matrix.mul_one]
    _ = X * (Y * A * X) * Y := by simp only [Matrix.mul_assoc]
    _ = c • 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hXY]
