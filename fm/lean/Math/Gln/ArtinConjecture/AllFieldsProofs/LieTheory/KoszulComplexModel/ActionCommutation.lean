import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.CoordinateChangeDifferential
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open scoped Classical Matrix

namespace ArtinAllFieldsLemmas.KoszulActionCommutation
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosC ArtinAllFieldsProofs.P3_11.KosD ArtinAllFieldsProofs.P3_11.KosG AutomorphicCohomology.UnipotentRadicalStructureProof

def vc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n → ℂ := fun p => A p.1 p.2

def IsEntrywiseDifferentiableAtOne {n : ℕ} (f : GL (Fin n) ℂ → ℂ) : Prop :=
  ∃ G : (Fin n × Fin n → ℂ) → ℂ, DifferentiableAt ℂ G (vc 1) ∧ ∀ g, f g = G (vc g.val)

theorem eval_diff {n : ℕ} (P : MvPolynomial (Fin n × Fin n) ℂ) :
    Differentiable ℂ (fun x : Fin n × Fin n → ℂ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact differentiable_const c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

theorem sm_entry_of_isHighestWeight {n d : ℕ} {lam : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep lam ξ) (r c : Fin d) :
    IsEntrywiseDifferentiableAtOne (fun g => ξ g r c) := by
  obtain ⟨⟨N, P, hP⟩, -⟩ := h
  refine ⟨fun x => MvPolynomial.eval x (P r c) * (((Matrix.of fun i j => x (i, j)).det) ^ N)⁻¹, ?_, fun g => ?_⟩
  · have h1 : (Matrix.of fun i j => vc (1 : Matrix (Fin n) (Fin n) ℂ) (i, j)).det = 1 := Matrix.det_one
    have hd : Differentiable ℂ (fun x : Fin n × Fin n → ℂ => (Matrix.of fun i j => x (i, j)).det) := by
      simp only [Matrix.det_apply, Matrix.of_apply]
      fun_prop
    refine DifferentiableAt.mul (eval_diff _).differentiableAt ?_
    refine DifferentiableAt.inv ((hd.differentiableAt).pow N) ?_
    rw [h1, one_pow]; exact one_ne_zero
  · show _ = MvPolynomial.eval (fun p => g.val p.1 p.2) (P r c) * (g.val.det ^ N)⁻¹
    rw [← hP g r c, mul_inv_cancel_right₀ (pow_ne_zero N ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero)]

theorem smooth_tensorRep_mulSingle_entry {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) (τ : E →+* ℂ) (p q : l.δ) :
    IsEntrywiseDifferentiableAtOne (fun g => lR l (Pi.mulSingle τ g) p q) := by
  have key : ∀ (d : ℕ) (lam : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep lam ξ → ∀ σ r c,
      IsEntrywiseDifferentiableAtOne (fun g => ξ ((Pi.mulSingle τ g : (E →+* ℂ) → GL (Fin N) ℂ) σ) r c) := by
    intro d lam ξ h σ r c
    by_cases e : σ = τ
    · subst e; simpa using sm_entry_of_isHighestWeight h r c
    · exact ⟨fun _ => (1 : WeilDeligneTheory.Mat d ℂ) r c, differentiableAt_const _, fun g => by simp [e]⟩
  choose G hG hGe using fun i => key _ _ (l.ξ i) (l.hw i) (AutomorphicRepresentationsGL.coE i) (p i).1 (q i).1
  choose G' hG' hGe' using fun i =>
    key _ _ (l.ξ' i) (l.hw' i) (NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) (p i).2 (q i).2
  refine ⟨fun x => ∏ i, G i x * G' i x, ?_, fun g => ?_⟩
  · fun_prop
  exact Finset.prod_congr rfl fun i _ => congrArg₂ (· * ·) (hGe i g) (hGe' i g)

theorem gE_ev {n : ℕ} (k l : Fin n) :
    ∀ᶠ s in nhds (0 : ℂ), (gE k l s).val = 1 + s • Matrix.single k l (1 : ℂ) := by
  have hc : Continuous fun s : ℂ => (1 + s • Matrix.single k l (1 : ℂ)).det := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (show _ ≠ (0 : ℂ) by simp)] with s hs
  rw [gE, dif_pos (isUnit_iff_ne_zero.2 hs)]
  rfl

theorem conj_deriv {n : ℕ} {δ : Type} [Fintype δ] (φ : GL (Fin n) ℂ → Matrix δ δ ℂ)
    (hφ : ∀ p q, IsEntrywiseDifferentiableAtOne (fun g => φ g p q)) (R R' : Matrix δ δ ℂ) (h : GL (Fin n) ℂ)
    (hc : ∀ g, R * φ g * R' = φ (h * g * h⁻¹)) (k l : Fin n) :
    R * (Matrix.of fun p q => deriv (fun s : ℂ => φ (gE k l s) p q) 0) * R' =
      ∑ u, ∑ v, cjE h k l u v • (Matrix.of fun p q => deriv (fun s : ℂ => φ (gE u v s) p q) 0) := by
  choose G hG hGe using hφ
  have hline : ∀ (p q : δ) (X : Matrix (Fin n) (Fin n) ℂ),
      HasDerivAt (fun s : ℂ => G p q (vc (1 + s • X))) (fderiv ℂ (G p q) (vc 1) (vc X)) 0 := fun p q X => by
    have hl : HasDerivAt (fun s : ℂ => vc (1 + s • X)) (vc X) 0 := by
      have h := ((hasDerivAt_id (0 : ℂ)).smul_const (vc X)).const_add (vc (1 : Matrix (Fin n) (Fin n) ℂ))
      rw [one_smul] at h
      exact h
    exact (hG p q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  have hd : ∀ u v p q, HasDerivAt (fun s : ℂ => φ (gE u v s) p q)
      (fderiv ℂ (G p q) (vc 1) (vc (Matrix.single u v (1 : ℂ)))) 0 := fun u v p q =>
    (hline p q _).congr_of_eventuallyEq ((gE_ev u v).mono fun s hs => by simp only [hGe, hs])
  ext r c
  have h1 : HasDerivAt (fun s : ℂ => (R * φ (gE k l s) * R') r c)
      ((R * (Matrix.of fun p q => deriv (fun s : ℂ => φ (gE k l s) p q) 0) * R') r c) 0 := by
    simp only [Matrix.mul_apply, Matrix.of_apply, (hd k l _ _).deriv]
    exact HasDerivAt.fun_sum fun b _ => HasDerivAt.mul_const
      (HasDerivAt.fun_sum fun a _ => (hd k l a b).const_mul (R r a)) _
  have h2 : HasDerivAt (fun s : ℂ => (R * φ (gE k l s) * R') r c)
      (fderiv ℂ (G r c) (vc 1) (vc (cjE h k l))) 0 :=
    (hline r c _).congr_of_eventuallyEq ((gE_ev k l).mono fun s hs => by
      simp only [hc, hGe]
      simp only [Units.val_mul, hs, cjE, mul_add, add_mul, mul_one, Units.mul_inv,
        Matrix.mul_smul, Matrix.smul_mul])
  rw [h1.unique h2, show vc (cjE h k l) = ∑ u, ∑ v, cjE h k l u v • vc (Matrix.single u v (1 : ℂ)) by
    funext x
    simp [vc, Matrix.single_apply, ite_and]]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, (hd _ _ r c).deriv]

theorem blockDiag_val_eq_reindex_fromBlocks {a b : ℕ} (A : GL (Fin a) ℂ) (B : GL (Fin b) ℂ) :
    (AutomorphicCohomology.blockDiagonalGL a b (A, B)).val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.val 0 0 B.val) := rfl

theorem conj_elementary_blockDiag_entry {a b : ℕ} (A : GL (Fin a) ℂ) (B : GL (Fin b) ℂ) (i : Fin a) (j : Fin b) (u v : Fin (a + b)) :
    cjE (AutomorphicCohomology.blockDiagonalGL a b (A, B)) (Fin.castAdd b i) (Fin.natAdd a j) u v =
      (AutomorphicCohomology.blockDiagonalGL a b (A, B)).val u (Fin.castAdd b i) * (AutomorphicCohomology.blockDiagonalGL a b (A⁻¹, B⁻¹)).val (Fin.natAdd a j) v := by
  rw [cjE, ← map_inv, Matrix.mul_apply, Finset.sum_eq_single (Fin.natAdd a j)]
  · rw [Matrix.mul_single_apply_same, mul_one]; rfl
  · intro x _ hx
    rw [Matrix.mul_single_apply_of_ne (hbj := hx), zero_mul]
  · simp

theorem Ebm_conj {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    (x : (E →+* ℂ) → GL (Fin a) ℂ) (y : (E →+* ℂ) → GL (Fin b) ℂ) (τ : E →+* ℂ) (i : Fin a) (j : Fin b) :
    lR l (fun σ => AutomorphicCohomology.blockDiagonalGL a b (x σ, y σ)) * Ebm l τ (Fin.castAdd b i) (Fin.natAdd a j) =
      (∑ i', ∑ j', ((x τ).val i' i * (y τ)⁻¹.val j j') • Ebm l τ (Fin.castAdd b i') (Fin.natAdd a j')) *
        lR l (fun σ => AutomorphicCohomology.blockDiagonalGL a b (x σ, y σ)) := by
  set X : (E →+* ℂ) → GL (Fin (a + b)) ℂ := fun σ => AutomorphicCohomology.blockDiagonalGL a b (x σ, y σ) with hX
  have hc : ∀ g, lR l X * lR l (Pi.mulSingle τ g) * lR l X⁻¹ =
      lR l (Pi.mulSingle τ (X τ * g * (X τ)⁻¹)) := fun g => by
    rw [← map_mul, ← map_mul]
    congr 1
    funext σ
    by_cases e : σ = τ
    · subst e; simp
    · simp [e]
  have h := conj_deriv (fun g => lR l (Pi.mulSingle τ g)) (fun p q => smooth_tensorRep_mulSingle_entry l τ p q) _ _ (X τ) hc
    (Fin.castAdd b i) (Fin.natAdd a j)
  change lR l X * Ebm l τ _ _ * lR l X⁻¹ = ∑ u, ∑ v, _ • Ebm l τ u v at h
  have e : (∑ u, ∑ v, cjE (X τ) (Fin.castAdd b i) (Fin.natAdd a j) u v • Ebm l τ u v) =
      ∑ i', ∑ j', ((x τ).val i' i * (y τ)⁻¹.val j j') • Ebm l τ (Fin.castAdd b i') (Fin.natAdd a j') := by
    simp [hX, conj_elementary_blockDiag_entry, blockDiag_val_eq_reindex_fromBlocks, Fin.sum_univ_add]
  rw [← e, ← h, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]

theorem one_kronecker_mul_koszulOperatorMatrix {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ] (R : Matrix δ δ ℂ)
    (F G : κ → Matrix δ δ ℂ) (h : ∀ j, R * F j = G j * R) :
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Finset κ) (Finset κ) ℂ) R * koszulOperatorMatrix F =
      koszulOperatorMatrix G * Matrix.kroneckerMap (· * ·) (1 : Matrix (Finset κ) (Finset κ) ℂ) R := by
  ext ⟨S, r⟩ ⟨T, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite,
    one_mul, zero_mul, mul_zero]
  rw [Finset.sum_eq_single S (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hx)) (by simp),
    Finset.sum_eq_single T (fun x _ hx => Finset.sum_eq_zero fun _ _ => if_neg hx) (by simp)]
  simp only [if_true, koszulOperatorMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hT : T = S.erase j
  · simp only [if_pos hT]
    have := congrFun (congrFun (h j) r) c
    simp only [Matrix.mul_apply] at this
    rw [Finset.sum_congr rfl fun x _ => show R r x * ((-1 : ℂ) ^ (S.filter (· < j)).card * F j x c) =
        (-1 : ℂ) ^ (S.filter (· < j)).card * (R r x * F j x c) by ring, ← Finset.mul_sum, this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · simp [if_neg hT]

theorem perm_conj_eq_submatrix {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ}
    (D : Matrix ((Fin a × Fin b) × (E →+* ℂ)) ((Fin a × Fin b) × (E →+* ℂ)) ℂ) :
    IndexPermutationMatrix₂ E a b * D * Pe' E a b = D.submatrix (complexCoordinateIndex E a b).symm (complexCoordinateIndex E a b).symm := by
  ext u v
  simp [IndexPermutationMatrix₂, Pe', Matrix.mul_apply, Matrix.one_apply]

theorem FM_cix_mk_eq_Ebm {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (i : Fin a) (j : Fin b)
    (τ : E →+* ℂ) : KoszulModelOperators l (complexCoordinateIndex E a b ((i, j), τ)) = Ebm l τ (Fin.castAdd b i) (Fin.natAdd a j) := by
  simp [KoszulModelOperators, blockOperatorAtRoot, complexCoordinateIndex]

theorem tensorRep_blockDiag_mul_rootOperator {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    (x : (E →+* ℂ) → GL (Fin a) ℂ) (y : (E →+* ℂ) → GL (Fin b) ℂ) (k : Fin (rE E * (a * b))) :
    lR l (fun σ => AutomorphicCohomology.blockDiagonalGL a b (x σ, y σ)) * KoszulModelOperators l k =
      (∑ c, (IndexPermutationMatrix₂ E a b * Dm x y * Pe' E a b) c k • KoszulModelOperators l c) * lR l (fun σ => AutomorphicCohomology.blockDiagonalGL a b (x σ, y σ)) := by
  obtain ⟨⟨⟨i, j⟩, τ⟩, rfl⟩ := (complexCoordinateIndex E a b).surjective k
  rw [FM_cix_mk_eq_Ebm, Ebm_conj, perm_conj_eq_submatrix]
  congr 1
  rw [← Equiv.sum_comp (complexCoordinateIndex E a b)]
  simp [Fintype.sum_prod_type, FM_cix_mk_eq_Ebm, Dm, Matrix.blockDiagonal_apply]

theorem rcComm_aux {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    (z : ((E →+* ℂ) → GL (Fin a) ℂ) × ((E →+* ℂ) → GL (Fin b) ℂ)) :
    RcM l z * koszulOperatorMatrix (KoszulModelOperators l) = koszulOperatorMatrix (KoszulModelOperators l) * RcM l z := by
  set R := lR l (fun σ => AutomorphicCohomology.blockDiagonalGL a b (z.1 σ, z.2 σ))
  set C := IndexPermutationMatrix₂ E a b * Dm z.1⁻¹ z.2⁻¹ * Pe' E a b
  set C' := IndexPermutationMatrix₂ E a b * Dm z.1 z.2 * Pe' E a b
  have hC : ∀ (u u' : (E →+* ℂ) → GL (Fin a) ℂ) (v v' : (E →+* ℂ) → GL (Fin b) ℂ), u * u' = 1 → v * v' = 1 →
      IndexPermutationMatrix₂ E a b * Dm u v * Pe' E a b * (IndexPermutationMatrix₂ E a b * Dm u' v' * Pe' E a b) = 1 := by
    intro u u' v v' hu hv
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Pe' E a b), inv_mul_indexPermutationMatrix, Matrix.one_mul, ← Matrix.mul_assoc (Dm u v), ← blockKroneckerAction_mul, hu, hv,
      blockKroneckerAction_one, Matrix.one_mul, Pe_mul_rightInverse]
  have hl : RcM l z = Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Cᵀ) R := rfl
  have e : Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Cᵀ) R = Matrix.kroneckerMap (· * ·) (MinorMatrix₂ Cᵀ) (1 : Matrix l.δ l.δ ℂ) *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Finset (Fin (rE E * (a * b)))) (Finset (Fin (rE E * (a * b)))) ℂ) R := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h1 := one_kronecker_mul_koszulOperatorMatrix R (KoszulModelOperators l) (fun j => ∑ c, C' c j • KoszulModelOperators l c) fun j => tensorRep_blockDiag_mul_rootOperator l z.1 z.2 j
  have h2 := koszulDifferentialChangeBasis_holds _ _ _ C' C (hC _ _ _ _ (mul_inv_cancel _) (mul_inv_cancel _))
    (hC _ _ _ _ (inv_mul_cancel _) (inv_mul_cancel _)) (KoszulModelOperators l)
  rw [hl, e, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]

end ArtinAllFieldsLemmas.KoszulActionCommutation

theorem ArtinAllFieldsProofs.P3_11.rcComm_holds : ArtinAllFieldsProofs.P3_11.RcComm := by
  unfold ArtinAllFieldsProofs.P3_11.RcComm
  intro _ E _ a b l z
  exact ArtinAllFieldsLemmas.KoszulActionCommutation.rcComm_aux l z
