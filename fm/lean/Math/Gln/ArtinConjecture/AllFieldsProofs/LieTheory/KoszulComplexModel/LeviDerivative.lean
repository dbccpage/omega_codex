import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.DerivativeConjugation
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Convolution
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open scoped Matrix Classical
open Filter Topology

namespace ArtinAllFieldsLemmas.LeviDerivative
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosD ArtinAllFieldsProofs.P3_11.KosG AutomorphicCohomology.UnipotentRadicalStructureProof

theorem lam_line {ι : Type} [Fintype ι] [LinearOrder ι] (b : Matrix ι ι ℂ) (S T : Finset ι) :
    HasDerivAt (fun s : ℂ => UnitaryBaseChange.Lam (1 + s • b) S T) (UnitaryBaseChange.dLam b S T) 0 := by
  have hd : DifferentiableAt ℂ (fun s : ℂ => UnitaryBaseChange.Lam (1 + s • b) S T) 0 := by
    unfold UnitaryBaseChange.Lam
    simp only [Matrix.of_apply]
    by_cases h : T.card = S.card
    · simp only [dif_pos h, Matrix.det_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Units.smul_def, zsmul_eq_mul]
      fun_prop
    · simp only [dif_neg h]; exact differentiableAt_const _
  have e := hd.hasDerivAt
  have h2 : HasDerivAt (fun s : ℂ => UnitaryBaseChange.Lam (1 + s • b) S T) (deriv (fun s : ℂ => UnitaryBaseChange.Lam (1 + s • b) S T) 0)
      (((0 : ℝ) : ℂ)) := by simpa using e
  have := h2.comp_ofReal.unique (TwistedTraceFormula.ChainKernelAnalysis.line_Lam b S T)
  rw [this] at e
  exact e

theorem xi_diff {n d : ℕ} {lam : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep lam ξ)
    (k k' : Fin n) (i j : Fin d) : DifferentiableAt ℂ (fun s : ℂ => ξ (gE k k' s) i j) 0 := by
  obtain ⟨⟨N, P, hP⟩, -⟩ := h
  refine ((ArtinAllFieldsLemmas.AdjointEquivariance.rat_line N (P i j) (Matrix.single k k' (1 : ℂ))).differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [ArtinAllFieldsLemmas.AdjointEquivariance.gE_ev k k'] with s hs
  show _ = MvPolynomial.eval (fun p => (1 + s • Matrix.single k k' (1 : ℂ)) p.1 p.2) (P i j) *
    ((1 + s • Matrix.single k k' (1 : ℂ)).det ^ N)⁻¹
  rw [← hs, ← hP, mul_inv_cancel_right₀ (pow_ne_zero N (ArtinAllFieldsLemmas.AdjointEquivariance.det_ne _))]

theorem gE_zero {n : ℕ} (k k' : Fin n) : gE k k' 0 = 1 := by
  ext1
  rw [(ArtinAllFieldsLemmas.AdjointEquivariance.gE_ev k k').self_of_nhds]
  simp

section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem lR_deriv {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) (τ₀ : E →+* ℂ) (k k' : Fin N) (p q : l.δ) :
    HasDerivAt (fun s : ℂ => lR l (Pi.mulSingle τ₀ (gE k k' s)) p q) (Ebm l τ₀ k k' p q) 0 := by
  show HasDerivAt _ (deriv (fun s : ℂ => lR l (Pi.mulSingle τ₀ (gE k k' s)) p q) 0) 0
  refine DifferentiableAt.hasDerivAt ?_
  show DifferentiableAt ℂ (fun s : ℂ => ∏ i, l.ξ i ((Pi.mulSingle τ₀ (gE k k' s) : (E →+* ℂ) → GL (Fin N) ℂ) (AutomorphicRepresentationsGL.coE i)) (p i).1 (q i).1 *
    l.ξ' i ((Pi.mulSingle τ₀ (gE k k' s) : (E →+* ℂ) → GL (Fin N) ℂ) (NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (p i).2 (q i).2) 0
  refine DifferentiableAt.fun_finsetProd fun i _ => DifferentiableAt.mul ?_ ?_
  · by_cases h : AutomorphicRepresentationsGL.coE i = τ₀
    · subst h; simp only [Pi.mulSingle_eq_same]; exact xi_diff (l.hw i) k k' _ _
    · simp only [Pi.mulSingle_eq_of_ne h]; exact differentiableAt_const _
  · by_cases h : NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) = τ₀
    · subst h; simp only [Pi.mulSingle_eq_same]; exact xi_diff (l.hw' i) k k' _ _
    · simp only [Pi.mulSingle_eq_of_ne h]; exact differentiableAt_const _

theorem cAd_apply {a b : ℕ} (x : (E →+* ℂ) → GL (Fin a) ℂ) (y : (E →+* ℂ) → GL (Fin b) ℂ)
    (u u' : (Fin a × Fin b) × (E →+* ℂ)) :
    complexifiedBlockAction (IndexPermutationMatrix₂ E a b) (Pe' E a b) x y (complexCoordinateIndex E a b u) (complexCoordinateIndex E a b u') = Dm x y u u' := by
  simp [complexifiedBlockAction, IndexPermutationMatrix₂, Pe', Matrix.mul_apply, Matrix.one_apply]

theorem rc_deriv {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    (z : ℂ → ((E →+* ℂ) → GL (Fin a) ℂ) × ((E →+* ℂ) → GL (Fin b) ℂ))
    (c : ℂ → ℂ) (hc0 : c 0 = 0) (hc : HasDerivAt c 1 0)
    (B : Matrix (Fin (rE E * (a * b))) (Fin (rE E * (a * b))) ℂ)
    (hA : ∀ᶠ s in 𝓝 (0 : ℂ), (complexifiedBlockAction (IndexPermutationMatrix₂ E a b) (Pe' E a b) (z s).1⁻¹ (z s).2⁻¹)ᵀ = 1 + c s • B)
    (τ₀ : E →+* ℂ) (K K' : Fin (a + b))
    (hR : ∀ᶠ s in 𝓝 (0 : ℂ), (fun τ => AutomorphicCohomology.blockDiagonalGL a b ((z s).1 τ, (z s).2 τ)) = Pi.mulSingle τ₀ (gE K K' s)) :
    (Matrix.of fun P Q => deriv (fun s : ℂ => RcM l (z s) P Q) 0) =
      Matrix.kroneckerMap (· * ·) (UnitaryBaseChange.dLam B) (1 : Matrix l.δ l.δ ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Finset (Fin (rE E * (a * b)))) (Finset (Fin (rE E * (a * b)))) ℂ)
          (Ebm l τ₀ K K') := by
  ext ⟨S, p⟩ ⟨T, q⟩
  have h1 : HasDerivAt (fun s : ℂ => UnitaryBaseChange.Lam (1 + c s • B) S T) (UnitaryBaseChange.dLam B S T * 1) 0 :=
    (lam_line B S T).comp_of_eq (0 : ℂ) hc hc0.symm
  have h2 := h1.fun_mul (lR_deriv l τ₀ K K' p q)
  have e : (fun s : ℂ => RcM l (z s) (S, p) (T, q)) =ᶠ[𝓝 0]
      fun s : ℂ => UnitaryBaseChange.Lam (1 + c s • B) S T * lR l (Pi.mulSingle τ₀ (gE K K' s)) p q := by
    filter_upwards [hA, hR] with s ha hr
    rw [← ha, ← hr]
    rfl
  rw [Matrix.of_apply, (h2.congr_of_eventuallyEq e).deriv]
  simp only [hc0, gE_zero, Pi.mulSingle_one, map_one, zero_smul, add_zero, UnitaryBaseChange.Lam_one, mul_one,
    Matrix.add_apply, Matrix.kroneckerMap_apply]

theorem eventually_blockDiag_elementary_left {a b : ℕ} (x x' : Fin a) : ∀ᶠ s in 𝓝 (0 : ℂ),
    AutomorphicCohomology.blockDiagonalGL a b (gE x x' s, (1 : GL (Fin b) ℂ)) = gE (Fin.castAdd b x) (Fin.castAdd b x') s := by
  filter_upwards [ArtinAllFieldsLemmas.AdjointEquivariance.gE_ev x x', ArtinAllFieldsLemmas.AdjointEquivariance.gE_ev (Fin.castAdd b x) (Fin.castAdd b x')] with s h h'
  ext1
  rw [h']
  show Matrix.reindexAlgEquiv ℤ ℂ finSumFinEquiv (Matrix.fromBlocks (gE x x' s).val 0 0 (1 : Matrix (Fin b) (Fin b) ℂ)) = _
  rw [h]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.one_apply, Matrix.single_apply, Fin.ext_iff]
  all_goals first
    | omega
    | (split_ifs <;> first | rfl | omega)
    | rw [if_neg (by omega), if_neg (by omega), add_zero]

theorem eventually_blockDiag_elementary_right {a b : ℕ} (y y' : Fin b) : ∀ᶠ s in 𝓝 (0 : ℂ),
    AutomorphicCohomology.blockDiagonalGL a b ((1 : GL (Fin a) ℂ), gE y y' s) = gE (Fin.natAdd a y) (Fin.natAdd a y') s := by
  filter_upwards [ArtinAllFieldsLemmas.AdjointEquivariance.gE_ev y y', ArtinAllFieldsLemmas.AdjointEquivariance.gE_ev (Fin.natAdd a y) (Fin.natAdd a y')] with s h h'
  ext1
  rw [h']
  show Matrix.reindexAlgEquiv ℤ ℂ finSumFinEquiv (Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) ℂ) 0 0 (gE y y' s).val) = _
  rw [h]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.one_apply, Matrix.single_apply, Fin.ext_iff]
  all_goals first
    | omega
    | (split_ifs <;> first | rfl | omega)
    | rw [if_neg (by omega), if_neg (by omega), add_zero]

def inverseCoefficient {n : ℕ} (k k' : Fin n) (s : ℂ) : ℂ := s / (1 + s * if k = k' then 1 else 0)

theorem hasDerivAt_cinv_zero {n : ℕ} (k k' : Fin n) : HasDerivAt (inverseCoefficient k k') 1 0 := by
  have h := (hasDerivAt_id (0 : ℂ)).div
    (((hasDerivAt_id (0 : ℂ)).mul_const (if k = k' then (1 : ℂ) else 0)).const_add 1) (by simp)
  have e : inverseCoefficient k k' = id / fun x => 1 + id x * if k = k' then 1 else 0 := by
    funext x; simp [inverseCoefficient]
  rw [e]
  simpa using h

theorem gE_inv {n : ℕ} (k k' : Fin n) : ∀ᶠ s in 𝓝 (0 : ℂ),
    ((gE k k' s)⁻¹).val = 1 - inverseCoefficient k k' s • Matrix.single k k' (1 : ℂ) := by
  have hc : Continuous fun s : ℂ => 1 + s * (if k = k' then (1 : ℂ) else 0) := by fun_prop
  filter_upwards [ArtinAllFieldsLemmas.AdjointEquivariance.gE_ev k k', hc.continuousAt.eventually_ne (show _ ≠ (0 : ℂ) by simp)] with s hs h0
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hs, inverseCoefficient]
  by_cases h : k = k'
  · subst h
    simp only [if_true, mul_one] at h0 ⊢
    simp only [mul_sub, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.single_mul_single_same, smul_smul]
    have e : s - (s / (1 + s) + s / (1 + s) * s) = 0 := by field_simp; ring
    calc _ = (1 : Matrix (Fin n) (Fin n) ℂ) + (s - (s / (1 + s) + s / (1 + s) * s)) • Matrix.single k k (1 : ℂ) := by module
      _ = _ := by rw [e, zero_smul, add_zero]
  · simp [h, mul_sub, add_mul, Ne.symm h]

theorem cix_eq_rootVectorIndex {a b : ℕ} (t : Fin (rE E)) (x : Fin a) (y : Fin b) :
    complexCoordinateIndex E a b ((x, y), eT E t) = KosM.rootVectorIndex t x y := by
  simp [complexCoordinateIndex, KosM.rootVectorIndex]

theorem hA1 {a b : ℕ} (t : Fin (rE E)) (x x' : Fin a) : ∀ᶠ s in 𝓝 (0 : ℂ),
    (complexifiedBlockAction (IndexPermutationMatrix₂ E a b) (Pe' E a b) (Pi.mulSingle (eT E t) (gE x x' s))⁻¹ (1 : (E →+* ℂ) → GL (Fin b) ℂ)⁻¹)ᵀ =
      1 + inverseCoefficient x x' s • ∑ y : Fin b, Matrix.single (KosM.rootVectorIndex t x' y) (KosM.rootVectorIndex t x y) (-1 : ℂ) := by
  filter_upwards [gE_inv x x'] with s hs
  have hB : ∀ u u' : (Fin a × Fin b) × (E →+* ℂ),
      (∑ y : Fin b, Matrix.single (KosM.rootVectorIndex t x' y) (KosM.rootVectorIndex t x y) (-1 : ℂ)) (complexCoordinateIndex E a b u) (complexCoordinateIndex E a b u') =
        if (x' = u.1.1 ∧ eT E t = u.2) ∧ (x = u'.1.1 ∧ eT E t = u'.2) ∧ u.1.2 = u'.1.2 then -1 else 0 := by
    rintro ⟨⟨i, j⟩, τ⟩ ⟨⟨i', j'⟩, τ'⟩
    simp only [Matrix.sum_apply, Matrix.single_apply, ← cix_eq_rootVectorIndex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rw [Finset.sum_eq_single j (fun c _ hc => if_neg (by tauto)) (by simp)]
    split_ifs <;> tauto
  ext k k'
  obtain ⟨⟨⟨i, j⟩, τ⟩, rfl⟩ := (complexCoordinateIndex E a b).surjective k
  obtain ⟨⟨⟨i', j'⟩, τ'⟩, rfl⟩ := (complexCoordinateIndex E a b).surjective k'
  rw [Matrix.transpose_apply, cAd_apply, Matrix.add_apply, Matrix.smul_apply, hB]
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, smul_eq_mul, Dm,
    Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, inv_one, Pi.one_apply, Units.val_one,
    Matrix.transpose_apply, Pi.inv_apply]
  by_cases hτ : τ' = τ
  · subst hτ
    by_cases ht : τ' = eT E t
    · subst ht
      simp only [Pi.mulSingle_eq_same, hs, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hj : j = j'
      · subst hj
        simp [eq_comm, and_comm]
        split_ifs <;> simp_all <;> ring
      · simp [hj, eq_comm]
    · simp [Matrix.one_apply, Ne.symm ht, eq_comm]
      split_ifs <;> simp_all
  · simp [hτ, Ne.symm hτ]
    intros; simp_all

theorem hA2 {a b : ℕ} (t : Fin (rE E)) (y y' : Fin b) : ∀ᶠ s in 𝓝 (0 : ℂ),
    (complexifiedBlockAction (IndexPermutationMatrix₂ E a b) (Pe' E a b) (1 : (E →+* ℂ) → GL (Fin a) ℂ)⁻¹ (Pi.mulSingle (eT E t) (gE y y' s))⁻¹)ᵀ =
      1 + s • ∑ x : Fin a, Matrix.single (KosM.rootVectorIndex t x y) (KosM.rootVectorIndex t x y') (1 : ℂ) := by
  filter_upwards [ArtinAllFieldsLemmas.AdjointEquivariance.gE_ev y y'] with s hs
  have hB : ∀ u u' : (Fin a × Fin b) × (E →+* ℂ),
      (∑ x : Fin a, Matrix.single (KosM.rootVectorIndex t x y) (KosM.rootVectorIndex t x y') (1 : ℂ)) (complexCoordinateIndex E a b u) (complexCoordinateIndex E a b u') =
        if (y = u.1.2 ∧ eT E t = u.2) ∧ (y' = u'.1.2 ∧ eT E t = u'.2) ∧ u.1.1 = u'.1.1 then 1 else 0 := by
    rintro ⟨⟨i, j⟩, τ⟩ ⟨⟨i', j'⟩, τ'⟩
    simp only [Matrix.sum_apply, Matrix.single_apply, ← cix_eq_rootVectorIndex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rw [Finset.sum_eq_single i (fun c _ hc => if_neg (by tauto)) (by simp)]
    split_ifs <;> tauto
  ext k k'
  obtain ⟨⟨⟨i, j⟩, τ⟩, rfl⟩ := (complexCoordinateIndex E a b).surjective k
  obtain ⟨⟨⟨i', j'⟩, τ'⟩, rfl⟩ := (complexCoordinateIndex E a b).surjective k'
  rw [Matrix.transpose_apply, cAd_apply, Matrix.add_apply, Matrix.smul_apply, hB]
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, smul_eq_mul, Dm,
    Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, inv_one, Pi.one_apply, Units.val_one,
    Matrix.transpose_apply, Pi.inv_apply, inv_inv]
  by_cases hτ : τ' = τ
  · subst hτ
    by_cases ht : τ' = eT E t
    · subst ht
      simp only [Pi.mulSingle_eq_same, hs, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases hi : i = i'
      · subst hi
        simp [and_comm]
      · simp [hi, eq_comm]
    · simp [Matrix.one_apply, Ne.symm ht, eq_comm]
      split_ifs <;> simp_all
  · simp [hτ, Ne.symm hτ]
    intros; simp_all

end

theorem eps_mv {d : ℕ} {δ : Type} (i : Fin d) (φ : Finset (Fin d) → δ → ℂ) (S : Finset (Fin d)) (p : δ) :
    (UnitaryBaseChange.eps ℂ i *ᵥ fun T => φ T p) S = KosA.eps i φ S p := by
  unfold KosA.eps KosA.sgn UnitaryBaseChange.eps
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  by_cases h : i ∈ S
  · rw [if_pos h, Finset.sum_eq_single (S.erase i)]
    · have e : (S.erase i).filter (· < i) = S.filter (· < i) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
        · exact fun h => ⟨h.1.2, h.2⟩
        · exact fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩
      simp [h, e]
    · intro T _ hT
      rw [if_neg, zero_mul]
      rintro ⟨h1, rfl⟩
      exact hT (Finset.erase_insert h1).symm
    · simp
  · rw [if_neg h, Finset.sum_eq_zero]
    · rfl
    · intro T _
      rw [if_neg, zero_mul]
      rintro ⟨h1, rfl⟩
      exact h (Finset.mem_insert_self _ _)

theorem iota_mv {d : ℕ} {δ : Type} (i : Fin d) (φ : Finset (Fin d) → δ → ℂ) (S : Finset (Fin d)) (p : δ) :
    ((UnitaryBaseChange.eps ℂ i)ᵀ *ᵥ fun T => φ T p) S = KosA.iota i φ S p := by
  unfold KosA.iota KosA.sgn UnitaryBaseChange.eps
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply]
  by_cases h : i ∈ S
  · simp [h]
  · simp [h, Finset.filter_insert]

theorem dLam_sum_single {d : ℕ} {ι : Type} [Fintype ι] (f g : ι → Fin d) (c : ℂ) :
    UnitaryBaseChange.dLam (∑ y, Matrix.single (f y) (g y) c) = c • ∑ y, UnitaryBaseChange.eps ℂ (f y) * (UnitaryBaseChange.eps ℂ (g y))ᵀ := by
  simp only [UnitaryBaseChange.dLam, Matrix.sum_apply, Finset.sum_smul]
  rw [Finset.smul_sum, Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Matrix.single_apply, ite_and, ite_smul]

theorem toFun_mulVec_eq_add_wedge_contraction {d : ℕ} {δ ι : Type} [Fintype δ] [DecidableEq δ] [Fintype ι] (f g : ι → Fin d) (c : ℂ) (M : Matrix δ δ ℂ)
    (ψ : Finset (Fin d) × δ → ℂ) :
    toF ((Matrix.kroneckerMap (· * ·) (UnitaryBaseChange.dLam (∑ y, Matrix.single (f y) (g y) c)) (1 : Matrix δ δ ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) M) *ᵥ ψ) =
      fun S => Matrix.toLin' M (toF ψ S) + c • ∑ y, KosA.eps (f y) (KosA.iota (g y) (toF ψ)) S := by
  funext S p
  rw [dLam_sum_single, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  simp only [toF, Matrix.add_mulVec, Pi.add_apply, Matrix.toLin'_apply]
  have e1 : ∀ X : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ,
      (Matrix.kroneckerMap (· * ·) X (1 : Matrix δ δ ℂ) *ᵥ ψ) (S, p) = (X *ᵥ fun T => toF ψ T p) S := fun X => by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, toF]
  rw [e1, add_comm]
  refine congrArg₂ _ ?_ ?_
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, toF]
  · simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mulVec_mulVec]
    have : ((UnitaryBaseChange.eps ℂ (g y))ᵀ *ᵥ fun T => toF ψ T p) = fun T => KosA.iota (g y) (toF ψ) T p :=
      funext fun T => iota_mv _ _ T p
    rw [this]
    exact eps_mv _ _ S p

end ArtinAllFieldsLemmas.LeviDerivative

open ArtinAllFieldsLemmas.LeviDerivative ArtinAllFieldsProofs.P3_11.KosD ArtinAllFieldsProofs.P3_11.KosG in
theorem ArtinAllFieldsProofs.P3_11.leviDerivativeFormula_holds : ArtinAllFieldsProofs.P3_11.LeviDerivativeFormula := by
  unfold ArtinAllFieldsProofs.P3_11.LeviDerivativeFormula
  intro E _ a b l t ψ
  refine ⟨fun x x' => ?_, fun y y' => ?_⟩
  · rw [rc_deriv l (fun s => (Pi.mulSingle (eT E t) (gE x x' s), 1)) (inverseCoefficient x x') (by simp [inverseCoefficient]) (hasDerivAt_cinv_zero x x')
      _ (hA1 t x x') (eT E t) (Fin.castAdd b x) (Fin.castAdd b x') ?_, toFun_mulVec_eq_add_wedge_contraction]
    · funext S
      simp only [KosM.GxM, EbM, neg_one_smul, sub_eq_add_neg]
    · filter_upwards [eventually_blockDiag_elementary_left (b := b) x x'] with s hs
      funext τ
      by_cases h : τ = eT E t
      · subst h; simpa using hs
      · simp only [Pi.mulSingle_eq_of_ne h, Pi.one_apply]; exact map_one (AutomorphicCohomology.blockDiagonalGL a b)
  · rw [rc_deriv l (fun s => (1, Pi.mulSingle (eT E t) (gE y y' s))) (fun s => s) rfl (hasDerivAt_id' (0 : ℂ))
      _ (hA2 t y y') (eT E t) (Fin.natAdd a y) (Fin.natAdd a y') ?_, toFun_mulVec_eq_add_wedge_contraction]
    · funext S
      simp only [KosM.GyM, EbM, one_smul]
    · filter_upwards [eventually_blockDiag_elementary_right (a := a) y y'] with s hs
      funext τ
      by_cases h : τ = eT E t
      · subst h; simpa using hs
      · simp only [Pi.mulSingle_eq_of_ne h, Pi.one_apply]; exact map_one (AutomorphicCohomology.blockDiagonalGL a b)
