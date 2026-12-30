import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.LeviDataDefs
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.MatrixModel
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwasawaCosets
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation ArtinAllFieldsProofs.P3_11
open scoped Kronecker
namespace ArtinAllFieldsLemmas.ParabolicMatrixModel

theorem line_deriv {κ : Type} [Fintype κ] [DecidableEq κ] (Q : MvPolynomial κ ℂ) (w : κ → ℂ) :
    HasDerivAt (fun t : ℂ => MvPolynomial.eval (t • w) Q)
      (∑ l, w l * MvPolynomial.eval 0 (MvPolynomial.pderiv l Q)) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]
    have h := hp.mul ((hasDerivAt_id (0 : ℂ)).mul_const (w i))
    refine h.congr_deriv ?_
    simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, mul_comm]

variable {c κ δ : Type} [Fintype c] [DecidableEq c] [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ] {a b : ℕ}

def blk (v : (Fin a × Fin b) × c → ℂ) (τ : c) : Matrix (Fin a) (Fin b) ℂ := Matrix.of fun i j => v ((i, j), τ)

def ComplexifiedTranslation (R : (c → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ) (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ) (w : κ → ℂ) :
    Matrix δ δ ℂ := R fun τ => nG (blk (Pn *ᵥ w) τ)

theorem blk_Dm_mulVec (x : c → GL (Fin a) ℂ) (y : c → GL (Fin b) ℂ) (v : (Fin a × Fin b) × c → ℂ) (τ : c) :
    blk (Dm x y *ᵥ v) τ = (x τ).val * blk v τ * ((y τ)⁻¹).val := by
  ext i j
  simp only [blk, Matrix.of_apply, Matrix.mulVec, dotProduct, Dm, Matrix.blockDiagonal_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem blockDiagonal_mul_GU (R : (c → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ) (Pm : Matrix κ ((Fin a × Fin b) × c) ℂ)
    (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ) (h : Pn * Pm = 1) (x : c → GL (Fin a) ℂ) (y : c → GL (Fin b) ℂ)
    (w : κ → ℂ) :
    R (fun τ => blockDiagonalGL a b (x τ, y τ)) * ComplexifiedTranslation R Pn w =
      ComplexifiedTranslation R Pn (complexifiedBlockAction Pm Pn x y *ᵥ w) * R (fun τ => blockDiagonalGL a b (x τ, y τ)) := by
  have e : Pn *ᵥ (complexifiedBlockAction Pm Pn x y *ᵥ w) = Dm x y *ᵥ (Pn *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, complexifiedBlockAction, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul,
      ← Matrix.mulVec_mulVec]
  rw [ComplexifiedTranslation, ComplexifiedTranslation, ← map_mul, ← map_mul, e]
  congr 1
  funext τ
  simp only [Pi.mul_apply]
  rw [blk_Dm_mulVec, blockDiagonalGL_mul_unipotentBlock]

theorem cAd_inv (Pm : Matrix κ ((Fin a × Fin b) × c) ℂ) (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ)
    (h : Pn * Pm = 1) (h' : Pm * Pn = 1) (x : c → GL (Fin a) ℂ) (y : c → GL (Fin b) ℂ) :
    complexifiedBlockAction Pm Pn x y * complexifiedBlockAction Pm Pn x⁻¹ y⁻¹ = 1 := by
  simp only [complexifiedBlockAction, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pn Pm, h, Matrix.one_mul, ← Matrix.mul_assoc (Dm x y), ← blockKroneckerAction_mul,
    mul_inv_cancel, mul_inv_cancel, blockKroneckerAction_one, Matrix.one_mul, h']

theorem exists_mvPolynomial_nG_entry (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ) (τ : c) (r s : Fin (a + b)) :
    ∃ L : MvPolynomial κ ℂ, ∀ w, (nG (blk (Pn *ᵥ w) τ)).val r s = MvPolynomial.eval w L := by
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  rcases r with i | i <;> rcases s with j | j
  · exact ⟨MvPolynomial.C ((1 : Matrix (Fin a) (Fin a) ℂ) i j), fun w => by rw [unipotentBlock_val, rx_finSumFinEquiv]; simp⟩
  · refine ⟨∑ k, MvPolynomial.C (Pn ((i, j), τ) k) * MvPolynomial.X k, fun w => ?_⟩
    rw [unipotentBlock_val, rx_finSumFinEquiv]
    simp [blk, Matrix.mulVec, dotProduct]
  · exact ⟨0, fun w => by rw [unipotentBlock_val, rx_finSumFinEquiv]; simp⟩
  · exact ⟨MvPolynomial.C ((1 : Matrix (Fin b) (Fin b) ℂ) i j), fun w => by rw [unipotentBlock_val, rx_finSumFinEquiv]; simp⟩

theorem exists_mvPolynomial_GU_entry (R : (c → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ) (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ)
    (e₀ : ℕ) (P : δ → δ → MvPolynomial (c × Fin (a + b) × Fin (a + b)) ℂ)
    (hR : ∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ e₀ = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q))
    (p q : δ) : ∃ Q : MvPolynomial κ ℂ, ∀ w, ComplexifiedTranslation R Pn w p q = MvPolynomial.eval w Q := by
  choose L hL using fun τ r s => exists_mvPolynomial_nG_entry Pn τ r s
  refine ⟨MvPolynomial.bind₁ (fun z : c × Fin (a + b) × Fin (a + b) => L z.1 z.2.1 z.2.2) (P p q), fun w => ?_⟩
  have h := hR (fun τ => nG (blk (Pn *ᵥ w) τ)) p q
  simp only [AutomorphicCohomology.UnipotentPolynomialAction.det_nG_eq_one, Finset.prod_const_one, one_pow, mul_one] at h
  have h2 : MvPolynomial.eval w (MvPolynomial.bind₁ (fun z : c × Fin (a + b) × Fin (a + b) => L z.1 z.2.1 z.2.2) (P p q)) =
      MvPolynomial.eval (fun z : c × Fin (a + b) × Fin (a + b) => MvPolynomial.eval w (L z.1 z.2.1 z.2.2)) (P p q) :=
    MvPolynomial.eval₂Hom_bind₁ _ _ _ _
  rw [h2, ComplexifiedTranslation, h]
  simp only [hL]

theorem intertwineC (U : (κ → ℝ) → Matrix δ δ ℂ) (G : (κ → ℂ) → Matrix δ δ ℂ)
    (hU : ∀ y, U y = G fun k => (y k : ℂ))
    (hp : ∀ p q, ∃ Q : MvPolynomial κ ℂ, ∀ w, G w p q = MvPolynomial.eval w Q)
    (Wm : Matrix δ δ ℂ) (A : Matrix κ κ ℂ) (h : ∀ w, Wm * G w = G (A *ᵥ w) * Wm) (j : κ) :
    Wm * KosQ.CoordinateDerivativeAtZero U j = ∑ l, A l j • (KosQ.CoordinateDerivativeAtZero U l * Wm) := by
  choose Q hQ using hp
  have hD : ∀ l p q, KosQ.CoordinateDerivativeAtZero U l p q = MvPolynomial.eval 0 (MvPolynomial.pderiv l (Q p q)) := by
    intro l p q
    have e : (fun s : ℝ => U (Pi.single l s) p q) =
        fun s : ℝ => MvPolynomial.eval ((s : ℂ) • (Pi.single l 1 : κ → ℂ)) (Q p q) := by
      funext s
      rw [hU, hQ]
      congr 2
      funext k
      by_cases hk : k = l
      · subst hk; simp
      · simp [hk]
    have hl := (line_deriv (Q p q) (Pi.single l 1))
    have hd := HasDerivAt.comp_ofReal (z := (0 : ℝ)) (by simpa using hl)
    simp only [KosQ.CoordinateDerivativeAtZero, Matrix.of_apply]
    rw [e, hd.deriv]
    simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq']
  ext r q
  have hL : HasDerivAt (fun t : ℂ => (Wm * G (t • Pi.single j 1)) r q) ((Wm * KosQ.CoordinateDerivativeAtZero U j) r q) 0 := by
    simp only [Matrix.mul_apply, hQ]
    refine HasDerivAt.fun_sum fun x _ => ((line_deriv (Q x q) (Pi.single j 1)).congr_deriv ?_).const_mul (Wm r x)
    simp [hD, Pi.single_apply, ite_mul, Finset.sum_ite_eq']
  have hR : HasDerivAt (fun t : ℂ => (Wm * G (t • Pi.single j 1)) r q)
      (∑ x, (∑ l, A l j * KosQ.CoordinateDerivativeAtZero U l r x) * Wm x q) 0 := by
    have e : (fun t : ℂ => (Wm * G (t • Pi.single j 1)) r q) =
        fun t : ℂ => ∑ x, MvPolynomial.eval (t • fun l => A l j) (Q r x) * Wm x q := by
      funext t
      rw [h, Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.mul_apply]
      simp only [hQ]
      rfl
    rw [e]
    refine HasDerivAt.fun_sum fun x _ => ((line_deriv (Q r x) fun l => A l j).congr_deriv ?_).mul_const (Wm x q)
    simp only [hD]
  rw [hL.unique hR]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem Rf_commute_koszulMatrix (U : (κ → ℝ) → Matrix δ δ ℂ) (R : (c → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ)
    (e₀ : ℕ) (P : δ → δ → MvPolynomial (c × Fin (a + b) × Fin (a + b)) ℂ)
    (hR : ∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ e₀ = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q))
    (Pm : Matrix κ ((Fin a × Fin b) × c) ℂ) (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ) (h : Pn * Pm = 1) (h' : Pm * Pn = 1)
    (hU : ∀ y, U y = ComplexifiedTranslation R Pn fun k => (y k : ℂ)) (z : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ)) :
    LeviExteriorRep R Pm Pn h h' z * KosQ.koszulDifferentialMatrix U = KosQ.koszulDifferentialMatrix U * LeviExteriorRep R Pm Pn h h' z :=
  commC U (R fun τ => blockDiagonalGL a b (z.1 τ, z.2 τ)) (complexifiedBlockAction Pm Pn z.1 z.2) (complexifiedBlockAction Pm Pn z.1⁻¹ z.2⁻¹) (cAd_inv Pm Pn h h' z.1 z.2)
    (intertwineC U (ComplexifiedTranslation R Pn) hU (exists_mvPolynomial_GU_entry R Pn e₀ P hR) _ _ (blockDiagonal_mul_GU R Pm Pn h z.1 z.2))

open scoped Classical in
theorem lR_alg {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) :
    ∃ (m : ℕ) (P : l.δ → l.δ → MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ), ∀ x p q,
      lR l x p q * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q) := by
  obtain ⟨m, P, e⟩ := TensorUniformDenominator.uni_den (F := fun p q x => lR l x p q) (fun p q =>
    TensorUniformDenominator.Rat.prod _ fun i _ => (TensorUniformDenominator.Rat.at (l.ξ i) (l.hw i).1 _ _ _).mul (TensorUniformDenominator.Rat.at (l.ξ' i) (l.hw' i).1 _ _ _))
  exact ⟨m, P, e⟩

theorem exists_mvPolynomial_mul_mul_entry {ι I J : Type} [Fintype J] (f : I → Matrix J J ℂ) (d : I → ℂ) (ev : I → ι → ℂ)
    (P : J → J → MvPolynomial ι ℂ) (hP : ∀ x p q, f x p q * d x = MvPolynomial.eval (ev x) (P p q))
    {r : ℕ} (Z : Matrix (Fin r) J ℂ) (S : Matrix J (Fin r) ℂ) :
    ∃ P' : Fin r → Fin r → MvPolynomial ι ℂ, ∀ x p q, (Z * f x * S) p q * d x = MvPolynomial.eval (ev x) (P' p q) := by
  refine ⟨fun p q => ∑ v, (∑ u, MvPolynomial.C (Z p u) * P u v) * MvPolynomial.C (S v q), fun x p q => ?_⟩
  simp only [map_sum, map_mul, MvPolynomial.eval_C, ← hP, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ArtinAllFieldsLemmas.ParabolicMatrixModel
