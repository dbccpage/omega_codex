import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithFormComponentLift
open PadicHodge PadicHodge.G
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ}

theorem mat_ext {M M' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))}
    (h : ∀ σ : Sg E, M.map (piD σ) = M'.map (piD σ)) : M = M' :=
  Matrix.ext fun i j => deRhamProj_ext fun σ => by
    have := congrArg (fun A : Matrix (Fin n) (Fin n) (BdRPlus p) => A i j) (h σ)
    simpa using this

theorem exists_lift (F : Sg E → Matrix (Fin n) (Fin n) (BdRPlus p)) :
    ∃ M : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E)), ∀ σ, M.map (piD σ) = F σ := by
  choose d hd using fun i j => (deRhamProj_bijective (E := E)).2 (fun σ => F σ i j)
  exact ⟨Matrix.of d, fun σ => Matrix.ext fun i j => by simpa using congrFun (hd i j) σ⟩

theorem exists_lift_GL (K : Sg E → GL (Fin n) (BdRPlus p)) :
    ∃ U : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), ∀ σ, U.val.map (piD σ) = (K σ).val := by
  obtain ⟨M, hM⟩ := exists_lift fun σ => (K σ).val
  obtain ⟨M', hM'⟩ := exists_lift fun σ => (K σ)⁻¹.val
  refine ⟨⟨M, M', mat_ext fun σ => ?_, mat_ext fun σ => ?_⟩, hM⟩
  · rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]; simp
  · rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]; simp

theorem component_weightMatrix_eq_diagonal (lam : Sg E → Fin n → ℕ) (σ : Sg E) :
    (Del lam (inc (le_refl E))).map (piD σ) = Matrix.diagonal fun l => xiBdRPlus p ^ lam σ l := by
  rw [Del, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext l
  simp [map_sum, deRhamProj_coeffInclusion, deRhamProj_embeddingIdempotent, deRhamProj_xi]
  rw [Finset.sum_eq_single σ (fun b _ hb => by rw [if_neg (Ne.symm hb)]) (by simp)]
  simp

theorem matrix_map_gD_eq_of_components_permuted (g : Γ p) (K' : Sg E → Matrix (Fin n) (Fin n) (BdRPlus p))
    (M : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))) (hM : ∀ σ, M.map (piD σ) = K' σ)
    (hK : ∀ σ, (K' σ).map (σDp g) = K' ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ)) :
    M.map (gD (OE E) g) = M := by
  refine mat_ext fun τ => ?_
  obtain ⟨σ, rfl⟩ : ∃ σ : Sg E, (g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ = τ :=
    ⟨((g.symm : Qp p ≃ₐ[ℚ_[p]] Qp p) : Qp p →ₐ[ℚ_[p]] Qp p).comp τ, AlgHom.ext fun a => by simp⟩
  rw [hM, ← hK σ, ← hM σ]
  ext i j
  simp [deRhamProj_galois]

theorem exists_lies {𝒦 : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] (hS : ArtinAllFieldsProofs.PotentialDiagonalisability.Splits 𝒦 E) (σ : Sg E) :
    ∃ τ : ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E, ArtinAllFieldsProofs.PotentialDiagonalisability.Lies σ τ := by
  classical
  let g : ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E → (𝒦 →ₐ[ℚ_[p]] Qp p) := fun τ => E.val.comp τ
  have ginj : Function.Injective g := fun a b hab =>
    AlgHom.ext fun x => Subtype.ext (AlgHom.congr_fun hab x)
  have gsurj : Function.Surjective g := fun s =>
    ⟨AlgHom.codRestrict s E.toSubalgebra (fun b => hS s b), AlgHom.ext fun b => rfl⟩
  let f : ArtinAllFieldsProofs.PotentialDiagonalisability.SgK 𝒦 E → (𝒦 →ₐ[ℚ_[p]] Qp p) := fun τ => σ.comp τ
  have finj : Function.Injective f := fun a b hab =>
    AlgHom.ext fun x => (σ : E →+* Qp p).injective (AlgHom.congr_fun hab x)
  have : Finite (𝒦 →ₐ[ℚ_[p]] Qp p) := Finite.of_equiv _ (Equiv.ofBijective g ⟨ginj, gsurj⟩)
  obtain ⟨τ, hτ⟩ := (Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective g ⟨ginj, gsurj⟩)).1 finj 𝒦.val
  exact ⟨τ, fun b => AlgHom.congr_fun hτ b⟩

end ArtinAllFieldsProofs.SmithFormComponentLift
