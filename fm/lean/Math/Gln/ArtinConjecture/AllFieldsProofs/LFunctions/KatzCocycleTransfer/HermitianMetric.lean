import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.HermitianMetric
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.Equivariance
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open Matrix NumberField
open ArtinSoluble.X.Katz
open ArtinSoluble.Z.K (herm)
open scoped Classical ComplexOrder
namespace ArtinAllFieldsLemmas.HermitianMetricCoordinates
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] (ιE : E →+* ℂ)
  {K : Type} [Field K] [NumberField K] [Algebra E K] {n : Type} [Fintype n] [DecidableEq n]
  (B : MatrixCoordinates₂.Bases E K n 1) (X : ArtinSoluble.Z.K.CMTypeData E p)

theorem over_mem {σ : K →+* ℂ} (h : σ ∈ Φ E ιE K) : σ.comp (algebraMap E K) = ιE :=
  (Finset.mem_filter.1 h).2

variable {X} (hΦ : X.Φ = {ιE})
include hΦ

theorem tau_eq (τ : X.Φ) : τ.1 = ιE := Finset.mem_singleton.1 (hΦ ▸ τ.2)

theorem embeddingMatrix_apply (i : TypeEmbeddingIndex E ιE K) (a : n × X.Φ) :
    embeddingMatrix ιE B X i a = i.1.1 (B.b a.1 i.2.1 i.2.2) := by
  rw [embeddingMatrix, of_apply, if_pos ((over_mem ιE i.1.2).trans (tau_eq ιE hΦ a.2).symm),
    Subsingleton.elim i.2.1 0, Subsingleton.elim i.2.2 0]

theorem dmat_entry_eq (i : TypeEmbeddingIndex E ιE K) (a : n × X.Φ) :
    dualBasisMatrix₂ ιE B X i a = i.1.1 (B.d a.1 i.2.1 i.2.2) := by
  rw [dualBasisMatrix₂, of_apply, if_pos ((over_mem ιE i.1.2).trans (tau_eq ιE hΦ a.2).symm),
    Subsingleton.elim i.2.1 0, Subsingleton.elim i.2.2 0]

omit hΦ in
theorem trace_phi (x : K) : ιE (Algebra.trace E K x) = ∑ σ : Φ E ιE K, σ.1 x := by
  let : Algebra E ℂ := ιE.toAlgebra
  have : Module.Finite E K := Module.Finite.of_restrictScalars_finite ℚ E K
  have := trace_eq_sum_embeddings ℂ (K := E) (L := K) (x := x)
  rw [RingHom.algebraMap_toAlgebra] at this
  rw [this]
  exact Fintype.sum_equiv
    { toFun := fun φ : K →ₐ[E] ℂ => (⟨φ.toRingHom, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        RingHom.ext fun e => φ.commutes e⟩⟩ : Φ E ιE K)
      invFun := fun σ => { σ.1 with commutes' := fun e => RingHom.congr_fun (over_mem ιE σ.2) e }
      left_inv := fun φ => rfl
      right_inv := fun σ => rfl } _ _ fun φ => rfl

theorem dmat_transpose_mul_embeddingMatrix : (dualBasisMatrix₂ ιE B X)ᵀ * embeddingMatrix ιE B X = 1 := by
  ext a c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, dmat_entry_eq ιE B hΦ, embeddingMatrix_apply ιE B hΦ, ← map_mul]
  rw [Fintype.sum_congr (g := fun σ : Φ E ιE K => σ.1 (B.d a.1 0 0 * B.b c.1 0 0))
    _ (fun σ => by simp [Fintype.sum_prod_type]), ← trace_phi]
  have h := B.dual a.1 c.1
  rw [Matrix.trace, Fin.sum_univ_one, diag_apply, Matrix.mul_apply, Fin.sum_univ_one] at h
  rw [h, Matrix.one_apply]
  have : a.2 = c.2 := Subtype.ext ((tau_eq ιE hΦ _).trans (tau_eq ιE hΦ _).symm)
  simp [Prod.ext_iff, this, apply_ite ιE]

omit hΦ in
theorem gl_apply (M : GL n E) (k : n) (τ : X.Φ) (a : n × X.Φ) :
    (X.gl M).val (k, τ) a = if τ = a.2 then τ.1 (M.val k a.1) else 0 := by
  show blockDiagonal (fun σ : X.Φ => M.val.map σ.1) (k, τ) a = _
  rw [blockDiagonal_apply]
  rfl

theorem embeddingMatrix_gl (g : GL (Fin 1) K × GL (Fin 1) K) :
    embeddingMatrix ιE B X * (X.gl (B.ρ g)).val =
      (ArtinSoluble.L.Op.ThetaComparison.rho (Equiv.refl _) (Φ E ιE K) g).val * embeddingMatrix ιE B X := by
  ext i a
  have hc : (fun j => embeddingMatrix ιE B X j a) = ArtinSoluble.L.Op.ThetaComparison.zof (Equiv.refl _) (Φ E ιE K) (B.b a.1) :=
    funext fun j => embeddingMatrix_apply ιE B hΦ j a
  change _ = ((ArtinSoluble.L.Op.ThetaComparison.rho (Equiv.refl _) (Φ E ιE K) g).val *ᵥ fun j => embeddingMatrix ιE B X j a) i
  rw [hc, ArtinSoluble.L.Op.ThetaComparison.rho_mulVec_zof]
  have hs : g.1.val * B.b a.1 * g.2⁻¹.val = ∑ k, (B.ρ g).val k a.1 • B.b k := by
    have hr := B.ρ_mulVec g (B.b a.1)
    rw [B.b.repr_self, Finsupp.single_eq_pi_single, mulVec_single_one] at hr
    rw [← B.b.sum_repr (g.1.val * B.b a.1 * g.2⁻¹.val), ← hr]
    rfl
  simp only [ArtinSoluble.L.Op.ThetaComparison.zof, hs, Matrix.sum_apply, map_sum, Equiv.refl_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun k => ?_
  rw [Fintype.sum_eq_single a.2 fun τ h => by rw [gl_apply, if_neg h, mul_zero]]
  rw [embeddingMatrix_apply ιE B hΦ, gl_apply, if_pos rfl, tau_eq ιE hΦ a.2]
  refine Eq.trans ?_ (congrArg i.1.1
    ((Algebra.smul_def ((B.ρ g).val k a.1) (B.b k i.2.1 i.2.2)).symm.trans
      (Matrix.smul_apply ((B.ρ g).val k a.1) (B.b k) i.2.1 i.2.2).symm))
  rw [map_mul, ← RingHom.comp_apply, over_mem ιE i.1.2, mul_comm]

omit hΦ in
theorem herm_metricSubfieldCoords (v : GL (Fin 1) K × GL (Fin 1) K) (z w : n × X.Φ → ℂ) :
    herm (metricSubfieldCoords ιE B X v) z w =
      herm (ArtinSoluble.L.Op.metric (Equiv.refl _) (Φ E ιE K) v) (embeddingMatrix ιE B X *ᵥ z) (embeddingMatrix ιE B X *ᵥ w) := by
  have hs : (embeddingMatrix ιE B X).map star *ᵥ star w = star (embeddingMatrix ιE B X *ᵥ w) := by
    funext i; simp [mulVec, dotProduct, star_sum]
  simp only [herm, metricSubfieldCoords, ← mulVec_mulVec, hs, dotProduct_mulVec, vecMul_transpose]

theorem metricSubfieldCoords_posDef (v : GL (Fin 1) K × GL (Fin 1) K) : (metricSubfieldCoords ιE B X v).PosDef := by
  have hA : Function.Injective ((embeddingMatrix ιE B X).map star).mulVec := by
    have h1 : ((dualBasisMatrix₂ ιE B X)ᵀ).map (starRingEnd ℂ) * (embeddingMatrix ιE B X).map (starRingEnd ℂ) = 1 := by
      rw [← Matrix.map_mul, dmat_transpose_mul_embeddingMatrix ιE B hΦ, Matrix.map_one _ (map_zero _) (map_one _)]
    intro z w h
    have := congrArg (((dualBasisMatrix₂ ιE B X)ᵀ).map (starRingEnd ℂ)).mulVec h
    rw [mulVec_mulVec, mulVec_mulVec] at this
    erw [h1] at this
    simpa using this
  have h := ((ArtinSoluble.L.Op.ThetaComparison.isMetric (Equiv.refl _) (Φ E ιE K)).pos v).conjTranspose_mul_mul_same hA
  have e : ((embeddingMatrix ιE B X).map star)ᴴ = (embeddingMatrix ιE B X)ᵀ := by ext i j; simp
  rwa [e] at h

end ArtinAllFieldsLemmas.HermitianMetricCoordinates

open ArtinAllFieldsLemmas.HermitianMetricCoordinates ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X in
theorem ArtinAllFieldsProofs.Z.X.headMetricE_holds : ArtinAllFieldsProofs.Z.X.HeadMetricE := by
  unfold ArtinAllFieldsProofs.Z.X.HeadMetricE
  intro p _ ι E _ _ ιE _ X hX K _ _ _ n _ _ B a a' G eV eΓ hG
  refine ⟨fun v => metricSubfieldCoords_posDef ιE B hX.2.1 (eV.symm v), fun γ v z w => ?_⟩
  obtain ⟨g, rfl⟩ := eΓ.surjective γ
  obtain ⟨x, rfl⟩ := eV.surjective v
  simp only [hG.smul, Equiv.symm_apply_apply, MonoidHom.comp_apply, hG.rho,
    herm_metricSubfieldCoords ιE B, mulVec_mulVec, embeddingMatrix_gl ιE B hX.2.1]
  simp only [← mulVec_mulVec]
  exact (ArtinSoluble.L.Op.ThetaComparison.isMetric (Equiv.refl _) (Φ E ιE K)).smul (g.1.1, g.2.1) x _ _
