import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
section

open scoped Matrix Pointwise
open Polynomial

noncomputable section
namespace AutomorphyLifting.Q.FixedSquareZeroPerturbation

section Alg
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

theorem pow_mul_fixed (g e : A) (h1 : g * e = e) (n : ℕ) : g ^ n * e = e := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, h1, ih]

theorem add_nil_pow (g e : A) (h1 : g * e = e) (h2 : e * g = e) (h3 : e * e = 0) (n : ℕ) :
    (g + e) ^ n = g ^ n + (n : K) • e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_add, add_mul, add_mul, pow_mul_fixed g e h1, ← pow_succ,
      smul_mul_assoc, smul_mul_assoc, h2, h3, smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul]
    abel

theorem aeval_add_nil (g e : A) (h1 : g * e = e) (h2 : e * g = e) (h3 : e * e = 0) (f : K[X]) :
    aeval (g + e) f = aeval g f + (f.derivative.eval 1) • e := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, eval_add, add_smul]
    abel
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, add_nil_pow (K := K) g e h1 h2 h3, derivative_monomial,
      eval_monomial, one_pow, mul_one, mul_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_mul_assoc, one_mul, smul_smul]

theorem aeval_mul_fixed (g e : A) (h1 : g * e = e) (f : K[X]) :
    aeval g f * e = (f.eval 1) • e := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq, eval_add, add_smul]
  | monomial n a =>
    rw [aeval_monomial, mul_assoc, pow_mul_fixed g e h1, eval_monomial, one_pow, mul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem aeval_add_nil_ne (g e : A) (h1 : g * e = e) (h2 : e * g = e) (h3 : e * e = 0) (he : e ≠ 0)
    (hint : IsIntegral K g) (hsep : (minpoly K g).Separable) (f : K[X]) (hf : f ≠ 0)
    (hdeg : f.natDegree ≤ (minpoly K g).natDegree) : aeval (g + e) f ≠ 0 := by
  intro h0
  set m := minpoly K g with hm
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  have hmg : aeval g m = 0 := minpoly.aeval K g
  have hfe : aeval g f = -((f.derivative.eval 1) • e) := by
    rw [aeval_add_nil g e h1 h2 h3] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hsq : aeval g (f ^ 2) = 0 := by
    rw [map_pow, hfe, sq]
    simp [h3]
  have hdvd : m ∣ f := by
    have : m ∣ f ^ 2 := minpoly.dvd K g hsq
    exact (hsep.squarefree.dvd_pow_iff_dvd two_ne_zero).1 this
  obtain ⟨q, rfl⟩ := hdvd
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hf
  have hqd : q.natDegree = 0 := by
    have := natDegree_mul hm0 hq0
    omega
  obtain ⟨u, rfl⟩ : ∃ u, q = C u := ⟨_, eq_C_of_natDegree_eq_zero hqd⟩
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hq0
  have hm1 : m.eval 1 = 0 := by
    have := aeval_mul_fixed (K := K) g e h1 m
    rw [hmg, zero_mul] at this
    rcases smul_eq_zero.1 this.symm with h | h
    · exact h
    · exact absurd h he
  have hd1 : m.derivative.eval 1 ≠ 0 := by
    intro hd
    have h := hsep.aeval_derivative_ne_zero (S := K) (x := 1) (by simpa using hm1)
    apply h
    simpa using hd
  have hz : aeval g (m * C u) = 0 := by rw [map_mul, hmg, zero_mul]
  rw [hz] at hfe
  have hc : ((m * C u).derivative.eval 1) • e = 0 := neg_eq_zero.1 hfe.symm
  rcases smul_eq_zero.1 hc with h | h
  · rw [derivative_mul, derivative_C, mul_zero, add_zero, eval_mul] at h
    simp [hd1, hu] at h
  · exact he h

end Alg

section Lin
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem exists_dual_family {n : ℕ} (v : Fin n → V) (hv : LinearIndependent K v) :
    ∃ φ : V →ₗ[K] (Fin n → K), ∀ j, φ (v j) = Pi.single j 1 := by
  have hker : LinearMap.ker (Fintype.linearCombination K v) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc =>
      funext (Fintype.linearIndependent_iff.1 hv c (by simpa [Fintype.linearCombination_apply] using hc))
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨φ, fun j => ?_⟩
  have := LinearMap.congr_fun hφ (Pi.single j 1)
  simpa [Fintype.linearCombination_apply_single] using this

end Lin

section Semi
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

theorem aeval_conj_unit (u : Aˣ) (a : A) (f : K[X]) :
    aeval (u.val * a * u⁻¹.val) f = u.val * aeval a f * u⁻¹.val := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Units.conj_pow]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aeval_diag_matrix (d : ι → K) (f : K[X]) :
    aeval (Matrix.diagonal d) f = Matrix.diagonal fun i => f.eval (d i) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, eval_add, Matrix.diagonal_add]
  | monomial n c =>
    rw [aeval_monomial, Matrix.diagonal_pow, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp [eval_monomial]

theorem semis_separable {g : Matrix ι ι K} (h : IsDiagonalisableMatrix g) : (minpoly K g).Separable := by
  obtain ⟨P, d, rfl⟩ := h
  classical
  have hq : (∏ x ∈ Finset.univ.image d, (X - C x) : K[X]).Separable :=
    separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => h
  refine hq.of_dvd (minpoly.dvd K _ ?_)
  have hP : P⁻¹.val = (P⁻¹ : (Matrix ι ι K)ˣ).val := rfl
  rw [aeval_conj_unit (K := K) P, aeval_diag_matrix]
  have : (Matrix.diagonal fun i => (∏ x ∈ Finset.univ.image d, (X - C x) : K[X]).eval (d i)) = 0 := by
    rw [← Matrix.diagonal_zero]
    congr 1
    ext i
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
  rw [this]
  simp

theorem minpoly_natDegree_le (g : Matrix ι ι K) :
    (minpoly K g).natDegree ≤ Fintype.card ι := by
  have h := minpoly.min K g (Matrix.charpoly_monic g) (Matrix.aeval_self_charpoly g)
  have := natDegree_le_natDegree h
  rwa [Matrix.charpoly_natDegree_eq_dim] at this

end Semi

end AutomorphyLifting.Q.FixedSquareZeroPerturbation
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ZariskiClosureAffineTranslations

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

def substP (A : Matrix ι ι (MvPolynomial (ι × ι) K)) (P : MvPolynomial (ι × ι) K) :
    MvPolynomial (ι × ι) K := bind₁ (fun ij => A ij.1 ij.2) P

def evalPolyMatrix (x : Matrix ι ι K) (A : Matrix ι ι (MvPolynomial (ι × ι) K)) : Matrix ι ι K :=
  (eval fun ij => x ij.1 ij.2 : MvPolynomial (ι × ι) K →+* K).mapMatrix A

theorem evalAt_substP (x : Matrix ι ι K) (A : Matrix ι ι (MvPolynomial (ι × ι) K))
    (P : MvPolynomial (ι × ι) K) : evalAt x (substP A P) = evalAt (evalPolyMatrix x A) P := by
  unfold evalAt substP evalPolyMatrix
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [aeval_bind₁]
  congr 1

theorem evalPolyMatrix_mul (x : Matrix ι ι K) (A B : Matrix ι ι (MvPolynomial (ι × ι) K)) :
    evalPolyMatrix x (A * B) = evalPolyMatrix x A * evalPolyMatrix x B := by
  unfold evalPolyMatrix
  exact map_mul _ A B

theorem evalPolyMatrix_mvPolynomialX (x : Matrix ι ι K) : evalPolyMatrix x (Matrix.mvPolynomialX ι ι K) = x := by
  ext i j
  simp [evalPolyMatrix, Matrix.mvPolynomialX_apply]

theorem evalPolyMatrix_map_C (x s : Matrix ι ι K) : evalPolyMatrix x (s.map C) = s := by
  ext i j
  simp [evalPolyMatrix]

theorem evalPolyMatrix_adjugate (x : Matrix ι ι K) (A : Matrix ι ι (MvPolynomial (ι × ι) K)) :
    evalPolyMatrix x A.adjugate = (evalPolyMatrix x A).adjugate := by
  unfold evalPolyMatrix
  exact RingHom.map_adjugate _ A

theorem eval_det_eq_det_evalPolyMatrix (x : Matrix ι ι K) (A : Matrix ι ι (MvPolynomial (ι × ι) K)) :
    eval (fun ij => x ij.1 ij.2) A.det = (evalPolyMatrix x A).det := by
  unfold evalPolyMatrix
  exact RingHom.map_det _ A

theorem subset_zClosure₂ (S : Set (GL ι K)) : S ⊆ zClosure S := fun s hs _ hP => hP s hs

theorem zClosure_mono₂ {S T : Set (GL ι K)} (h : S ⊆ T) : zClosure S ⊆ zClosure T :=
  fun _ ha P hP => ha P fun s hs => hP s (h hs)

theorem zClosure_zClosure_subset {S : Set (GL ι K)} : zClosure (zClosure S) ⊆ zClosure S :=
  fun _ ha P hP => ha P fun _ hs => hs P hP

theorem map_mem_zClosure_of_polynomial {S T : Set (GL ι K)} {f : GL ι K → GL ι K}
    (A : Matrix ι ι (MvPolynomial (ι × ι) K))
    (hf : ∀ x ∈ zClosure S, (f x).val = evalPolyMatrix x.val A) (hST : ∀ s ∈ S, f s ∈ T) :
    ∀ a ∈ zClosure S, f a ∈ zClosure T := by
  intro a ha P hP
  rw [hf a ha, ← evalAt_substP]
  refine ha (substP A P) fun s hs => ?_
  rw [evalAt_substP, ← hf s (subset_zClosure₂ S hs)]
  exact hP _ (hST s hs)

theorem mul_left_mem_zClosure {S T : Set (GL ι K)} (s : GL ι K) (h : ∀ t ∈ T, s * t ∈ S) :
    ∀ b ∈ zClosure T, s * b ∈ zClosure S :=
  map_mem_zClosure_of_polynomial (f := fun x => s * x) (s.val.map C * Matrix.mvPolynomialX ι ι K)
    (fun x _ => by simp [evalPolyMatrix_mul, evalPolyMatrix_mvPolynomialX, evalPolyMatrix_map_C]) h

theorem mul_right_mem_zClosure {S T : Set (GL ι K)} (b : GL ι K) (h : ∀ t ∈ T, t * b ∈ S) :
    ∀ a ∈ zClosure T, a * b ∈ zClosure S :=
  map_mem_zClosure_of_polynomial (f := fun x => x * b) (Matrix.mvPolynomialX ι ι K * b.val.map C)
    (fun x _ => by simp [evalPolyMatrix_mul, evalPolyMatrix_mvPolynomialX, evalPolyMatrix_map_C]) h

theorem mul_mem_zClosure_mul {S T : Set (GL ι K)} :
    ∀ a ∈ zClosure S, ∀ b ∈ zClosure T, a * b ∈ zClosure (S * T) := by
  intro a ha b hb
  have h1 : ∀ s ∈ S, s * b ∈ zClosure (S * T) := fun s hs =>
    mul_left_mem_zClosure s (fun t ht => Set.mul_mem_mul hs ht) b hb
  exact zClosure_zClosure_subset (mul_right_mem_zClosure b h1 a ha)

theorem det_eq_one_of_mem_zClosure {S : Set (GL ι K)} (h : ∀ g ∈ S, g.val.det = 1) :
    ∀ a ∈ zClosure S, a.val.det = 1 := by
  intro a ha
  have key : ∀ x : Matrix ι ι K,
      evalAt x ((Matrix.mvPolynomialX ι ι K).det - 1) = x.det - 1 := by
    intro x
    unfold evalAt
    rw [map_sub, eval_det_eq_det_evalPolyMatrix, evalPolyMatrix_mvPolynomialX, map_one]
  have := ha ((Matrix.mvPolynomialX ι ι K).det - 1) fun s hs => by
    rw [key, h s hs, sub_self]
  rw [key] at this
  exact sub_eq_zero.mp this

theorem inv_val_adj {a : GL ι K} (h : a.val.det = 1) : a⁻¹.val = a.val.adjugate :=
  Units.inv_eq_of_mul_eq_one_right (by rw [Matrix.mul_adjugate, h, one_smul])

theorem inv_mem_zClosure_inv {S : Set (GL ι K)} (h : ∀ g ∈ S, g.val.det = 1) :
    ∀ a ∈ zClosure S, a⁻¹ ∈ zClosure S⁻¹ :=
  map_mem_zClosure_of_polynomial (f := fun x => x⁻¹) (Matrix.mvPolynomialX ι ι K).adjugate
    (fun x hx => by rw [evalPolyMatrix_adjugate, evalPolyMatrix_mvPolynomialX]; exact inv_val_adj (det_eq_one_of_mem_zClosure h x hx))
    (fun s hs => Set.inv_mem_inv.mpr hs)

theorem conj_mem_zClosure {S T : Set (GL ι K)} (h : ∀ g ∈ S, g.val.det = 1) (d : GL ι K)
    (hd : ∀ g ∈ S, g * d * g⁻¹ ∈ T) : ∀ a ∈ zClosure S, a * d * a⁻¹ ∈ zClosure T :=
  map_mem_zClosure_of_polynomial (f := fun x => x * d * x⁻¹)
    (Matrix.mvPolynomialX ι ι K * d.val.map C * (Matrix.mvPolynomialX ι ι K).adjugate)
    (fun x hx => by
      rw [evalPolyMatrix_mul, evalPolyMatrix_mul, evalPolyMatrix_adjugate, evalPolyMatrix_mvPolynomialX, evalPolyMatrix_map_C, Units.val_mul, Units.val_mul,
        inv_val_adj (det_eq_one_of_mem_zClosure h x hx)]) hd

theorem exists_subgroup_eq_zClosure (D : Subgroup (GL ι K)) (h : ∀ g ∈ D, g.val.det = 1) :
    ∃ D' : Subgroup (GL ι K), (D' : Set (GL ι K)) = zClosure (D : Set (GL ι K)) := by
  have hmul : ((D : Set (GL ι K)) * (D : Set (GL ι K))) ⊆ (D : Set (GL ι K)) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact D.mul_mem ha hb
  have hinv : ((D : Set (GL ι K))⁻¹) ⊆ (D : Set (GL ι K)) := fun a ha => by
    simpa using D.inv_mem (Set.mem_inv.mp ha)
  exact ⟨{ carrier := zClosure (D : Set (GL ι K))
           mul_mem' := fun ha hb => zClosure_mono₂ hmul (mul_mem_zClosure_mul _ ha _ hb)
           one_mem' := subset_zClosure₂ _ D.one_mem
           inv_mem' := fun ha => zClosure_mono₂ hinv (inv_mem_zClosure_inv h _ ha) }, rfl⟩

theorem normalisesSet_zClosure (G D : Subgroup (GL ι K)) (hG : ∀ g ∈ G, g.val.det = 1) (hDG : D ≤ G)
    (hN : NormalisesSet (G : Set (GL ι K)) (D : Set (GL ι K))) :
    NormalisesSet (zClosure (G : Set (GL ι K))) (zClosure (D : Set (GL ι K))) := by
  intro a ha h hh
  have h1 : ∀ d ∈ (D : Set (GL ι K)), a * d * a⁻¹ ∈ zClosure (D : Set (GL ι K)) := fun d hd =>
    conj_mem_zClosure hG d (fun g hg => hN g hg d hd) a ha
  have hdet : a.val.det = 1 := det_eq_one_of_mem_zClosure hG a ha
  refine zClosure_zClosure_subset (map_mem_zClosure_of_polynomial (S := (D : Set (GL ι K))) (f := fun x => a * x * a⁻¹)
    (a.val.map C * Matrix.mvPolynomialX ι ι K * a⁻¹.val.map C)
    (fun x _ => by
      rw [evalPolyMatrix_mul, evalPolyMatrix_mul, evalPolyMatrix_mvPolynomialX, evalPolyMatrix_map_C, evalPolyMatrix_map_C, Units.val_mul, Units.val_mul])
    h1 h hh)

end ZariskiClosureAffineTranslations

theorem propCl : PropCl := by
  intro ι K _ _ _
  exact ⟨fun S T => ZariskiClosureAffineTranslations.mul_mem_zClosure_mul, fun S h a ha => ⟨ZariskiClosureAffineTranslations.det_eq_one_of_mem_zClosure h a ha, ZariskiClosureAffineTranslations.inv_mem_zClosure_inv h a ha⟩,
    ZariskiClosureAffineTranslations.exists_subgroup_eq_zClosure, fun G D hG hDG hN => ZariskiClosureAffineTranslations.normalisesSet_zClosure G D hG hDG hN⟩

end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ZariskiClosureAffineTranslations

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

def firstColumnBlock (w : ι → K) : Matrix ι (Fin 2) K := Matrix.of fun i j => if j = 0 then w i else 0

theorem firstColumnBlock_zero : firstColumnBlock (0 : ι → K) = 0 := by
  ext i j; simp [firstColumnBlock]

theorem firstColumnBlock_add (a b : ι → K) : firstColumnBlock (a + b) = firstColumnBlock a + firstColumnBlock b := by
  ext i j; by_cases h : j = 0 <;> simp [firstColumnBlock, h]

theorem firstColumnBlock_smul (k : K) (a : ι → K) : firstColumnBlock (k • a) = k • firstColumnBlock a := by
  ext i j; by_cases h : j = 0 <;> simp [firstColumnBlock, h]

theorem firstColumnBlock_mul_diagonal (w : ι → K) (a : K) : firstColumnBlock w * Matrix.diagonal ![1, a] = firstColumnBlock w := by
  ext i j; fin_cases j <;> simp [firstColumnBlock, Matrix.mul_diagonal]

theorem mul_firstColumnBlock (g : Matrix ι ι K) (w : ι → K) : g * firstColumnBlock w = firstColumnBlock (g *ᵥ w) := by
  ext i j
  fin_cases j <;> simp [firstColumnBlock, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem affine_matrix_eq_fromBlocks_firstColumnBlock (g : Matrix ι ι K) (w : ι → K) :
    affineBlockMatrix g w = Matrix.fromBlocks g (firstColumnBlock w) 0 (Matrix.diagonal ![1, g.det⁻¹]) := rfl

theorem diag_mul (a b : K) : Matrix.diagonal ![(1 : K), a] * Matrix.diagonal ![1, b]
    = Matrix.diagonal ![1, a * b] := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i; fin_cases i <;> simp

theorem affine_matrix_mul (g g' : Matrix ι ι K) (w w' : ι → K) :
    affineBlockMatrix g w * affineBlockMatrix g' w' = affineBlockMatrix (g * g') (g *ᵥ w' + w) := by
  rw [affine_matrix_eq_fromBlocks_firstColumnBlock, affine_matrix_eq_fromBlocks_firstColumnBlock, affine_matrix_eq_fromBlocks_firstColumnBlock, Matrix.fromBlocks_multiply, diag_mul, Matrix.det_mul, mul_inv,
    mul_firstColumnBlock, firstColumnBlock_mul_diagonal, firstColumnBlock_add]
  simp

theorem affine_matrix_one : affineBlockMatrix (1 : Matrix ι ι K) 0 = 1 := by
  have h : Matrix.diagonal ![(1 : K), 1] = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext i; fin_cases i <;> simp
  rw [affine_matrix_eq_fromBlocks_firstColumnBlock, firstColumnBlock_zero, Matrix.det_one, inv_one, h, Matrix.fromBlocks_one]

def affineGL (g : GL ι K) (w : ι → K) : GL (ι ⊕ Fin 2) K where
  val := affineBlockMatrix g.val w
  inv := affineBlockMatrix g⁻¹.val (-(g⁻¹.val *ᵥ w))
  val_inv := by
    rw [affine_matrix_mul, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]
    simp [affine_matrix_one]
  inv_val := by
    rw [affine_matrix_mul, ← Units.val_mul, inv_mul_cancel]
    simp [affine_matrix_one]

theorem affineGL_val (g : GL ι K) (w : ι → K) : (affineGL g w).val = affineBlockMatrix g.val w := rfl

theorem affineGL_mul (g g' : GL ι K) (w w' : ι → K) :
    affineGL g w * affineGL g' w' = affineGL (g * g') (g.val *ᵥ w' + w) :=
  Units.ext (by simp only [Units.val_mul, affineGL_val, affine_matrix_mul])

theorem affineGL_one : affineGL (1 : GL ι K) 0 = 1 :=
  Units.ext (by simp [affineGL_val, affine_matrix_one])

theorem det_affineGL (g : GL ι K) (w : ι → K) : (affineGL g w).val.det = 1 := by
  have h : g.val.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det (Units.mul_inv g)
    rw [Matrix.det_mul, h0] at this
    simp at this
  rw [affineGL_val, affine_matrix_eq_fromBlocks_firstColumnBlock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
  simp [Fin.prod_univ_two, h]

theorem affineGL_mem_affSet {G : Set (GL ι K)} {c : GL ι K → ι → K} {Gh : Set (GL (ι ⊕ Fin 2) K)}
    (hGh : Gh = affSet G c) {g : GL ι K} (hg : g ∈ G) : affineGL g (c g) ∈ Gh := by
  rw [hGh]; exact ⟨g, hg, rfl⟩

theorem exists_eq_affineGL_of_mem_affSet {G : Set (GL ι K)} {c : GL ι K → ι → K} {Gh : Set (GL (ι ⊕ Fin 2) K)}
    (hGh : Gh = affSet G c) {h : GL (ι ⊕ Fin 2) K} (hh : h ∈ Gh) :
    ∃ g ∈ G, h = affineGL g (c g) := by
  rw [hGh] at hh
  obtain ⟨g, hg, e⟩ := hh
  exact ⟨g, hg, Units.ext e⟩

def nilColumnLinearMap : (ι → K) →ₗ[K] Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K where
  toFun w := Matrix.fromBlocks 0 (firstColumnBlock w) 0 0
  map_add' a b := by
    rw [firstColumnBlock_add, Matrix.fromBlocks_add]; simp
  map_smul' k a := by
    rw [firstColumnBlock_smul, Matrix.fromBlocks_smul]; simp

theorem nilColumnLinearMap_apply (w : ι → K) : nilColumnLinearMap w = Matrix.fromBlocks 0 (firstColumnBlock w) 0 0 := rfl

theorem nilColumnLinearMap_mul_self (w : ι → K) : nilColumnLinearMap w * nilColumnLinearMap w = 0 := by
  rw [nilColumnLinearMap_apply, Matrix.fromBlocks_multiply]; simp

theorem one_add_nilColumnLinearMap (w : ι → K) : 1 + nilColumnLinearMap w = affineBlockMatrix 1 w := by
  have h : Matrix.diagonal ![(1 : K), 1] = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext i; fin_cases i <;> simp
  rw [nilColumnLinearMap_apply, affine_matrix_eq_fromBlocks_firstColumnBlock, Matrix.det_one, inv_one, h, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_add]
  simp

theorem affine_matrix_mul_nilColumnLinearMap (g : Matrix ι ι K) (v w : ι → K) :
    affineBlockMatrix g v * nilColumnLinearMap w = nilColumnLinearMap (g *ᵥ w) := by
  rw [affine_matrix_eq_fromBlocks_firstColumnBlock, nilColumnLinearMap_apply, nilColumnLinearMap_apply, Matrix.fromBlocks_multiply, mul_firstColumnBlock]; simp

theorem nilColumnLinearMap_mul_affine_matrix (g : Matrix ι ι K) (v w : ι → K) :
    nilColumnLinearMap w * affineBlockMatrix g v = nilColumnLinearMap w := by
  rw [affine_matrix_eq_fromBlocks_firstColumnBlock, nilColumnLinearMap_apply, Matrix.fromBlocks_multiply, firstColumnBlock_mul_diagonal]; simp

theorem affineGL_conj_nilColumnLinearMap (g : GL ι K) (v w : ι → K) :
    (affineGL g v).val * nilColumnLinearMap w * (affineGL g v)⁻¹.val = nilColumnLinearMap (g.val *ᵥ w) := by
  have h1 : nilColumnLinearMap (g.val *ᵥ w) * (affineGL g v).val = nilColumnLinearMap (g.val *ᵥ w) :=
    nilColumnLinearMap_mul_affine_matrix _ _ _
  rw [affineGL_val, affine_matrix_mul_nilColumnLinearMap]
  calc nilColumnLinearMap (g.val *ᵥ w) * (affineGL g v)⁻¹.val
      = nilColumnLinearMap (g.val *ᵥ w) * (affineGL g v).val * (affineGL g v)⁻¹.val := by rw [h1]
    _ = nilColumnLinearMap (g.val *ᵥ w) := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp

def shapeM : Submodule K (Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) where
  carrier := {z | (∀ a j, z (Sum.inr a) j = 0) ∧ ∀ r, z r (Sum.inr 1) = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨fun x j => by simp [ha.1 x j, hb.1 x j], fun r => by simp [ha.2 r, hb.2 r]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := fun k a ha =>
    ⟨fun x j => by simp [ha.1 x j], fun r => by simp [ha.2 r]⟩

theorem mem_shapeM {z : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K} :
    z ∈ (shapeM : Submodule K _) ↔ (∀ a j, z (Sum.inr a) j = 0) ∧ ∀ r, z r (Sum.inr 1) = 0 :=
  Iff.rfl

theorem shapeM_mul {a b : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K} (ha : a ∈ (shapeM : Submodule K _))
    (hb : b ∈ (shapeM : Submodule K _)) : a * b ∈ (shapeM : Submodule K _) :=
  ⟨fun x j => by simp [Matrix.mul_apply, ha.1 x], fun r => by simp [Matrix.mul_apply, hb.2]⟩

theorem shapeM_pow {a : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K} (ha : a ∈ (shapeM : Submodule K _))
    (n : ℕ) : a ^ (n + 1) ∈ (shapeM : Submodule K _) := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [pow_succ]; exact shapeM_mul ih ha

theorem truncated_log_mem_shapeM {u : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K}
    (h : u - 1 ∈ (shapeM : Submodule K _)) : unipotentLog₃ u ∈ (shapeM : Submodule K _) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (shapeM_pow h j)

theorem row_pow (g : Matrix ι ι K) (w : ι → K) (n : ℕ) (j : ι ⊕ Fin 2) :
    ((affineBlockMatrix g w - 1) ^ n) (Sum.inr 1) j = if j = Sum.inr 1 then (g.det⁻¹ - 1) ^ n else 0 := by
  have hrow : ∀ j, (affineBlockMatrix g w - 1) (Sum.inr 1) j
      = if j = Sum.inr 1 then g.det⁻¹ - 1 else 0 := by
    intro j
    rcases j with i | a
    · simp [affine_matrix_eq_fromBlocks_firstColumnBlock]
    · fin_cases a <;> simp [affine_matrix_eq_fromBlocks_firstColumnBlock, Matrix.one_apply]
  induction n generalizing j with
  | zero =>
    by_cases h : j = Sum.inr 1
    · simp [h]
    · simp [h, Matrix.one_apply, Ne.symm h]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hrow]
    by_cases h : j = Sum.inr 1
    · simp [h, pow_succ]
    · simp [h]

theorem det_of_unip {g : Matrix ι ι K} {w : ι → K} (h : Unip (affineBlockMatrix g w)) : g.det⁻¹ = 1 := by
  obtain ⟨n, hn⟩ := h
  have := row_pow g w n (Sum.inr 1)
  rw [hn] at this
  simp only [Matrix.zero_apply, if_true] at this
  have hn0 : IsNilpotent (g.det⁻¹ - 1) := ⟨n, this.symm⟩
  exact sub_eq_zero.mp hn0.eq_zero

theorem sub_one_shapeM {g : Matrix ι ι K} {w : ι → K} (h : g.det⁻¹ = 1) :
    affineBlockMatrix g w - 1 ∈ (shapeM : Submodule K _) := by
  refine ⟨fun a j => ?_, fun r => ?_⟩
  · rcases j with i | b
    · simp [affine_matrix_eq_fromBlocks_firstColumnBlock]
    · fin_cases a <;> fin_cases b <;> simp [affine_matrix_eq_fromBlocks_firstColumnBlock, h, Matrix.one_apply]
  · rcases r with i | b
    · simp [affine_matrix_eq_fromBlocks_firstColumnBlock, firstColumnBlock]
    · fin_cases b <;> simp [affine_matrix_eq_fromBlocks_firstColumnBlock, h, Matrix.one_apply]

theorem noriLieAlgebra_shapeM {G : Set (GL ι K)} {c : GL ι K → ι → K} :
    noriLieAlgebra (affSet G c) ≤ (shapeM : Submodule K _) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, ⟨g, _, e⟩, hu, rfl⟩
  rw [e] at hu ⊢
  exact truncated_log_mem_shapeM (sub_one_shapeM (det_of_unip hu))

theorem eq_nilColumnLinearMap_of_pLin_eq_zero {y : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K} (hy : y ∈ (shapeM : Submodule K _))
    (hp : pLin y = 0) : y = nilColumnLinearMap fun i => y (Sum.inl i) (Sum.inr 0) := by
  have hp' : ∀ i i', y (Sum.inl i) (Sum.inl i') = 0 := fun i i' =>
    congrFun (congrFun hp i) i'
  ext r s
  rcases r with i | a
  · rcases s with i' | b
    · simp [nilColumnLinearMap_apply, hp']
    · fin_cases b
      · simp [nilColumnLinearMap_apply, firstColumnBlock]
      · simpa [nilColumnLinearMap_apply, firstColumnBlock] using hy.2 (Sum.inl i)
  · rw [hy.1 a s]
    rcases s with i' | b <;> simp [nilColumnLinearMap_apply]

end ZariskiClosureAffineTranslations
end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ZariskiClosureAffineTranslations

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem stable_all {G : Set (GL ι K)} (hs : SpanAll G) (V : Submodule K (ι → K))
    (hV : ∀ g ∈ G, ∀ v ∈ V, g.val *ᵥ v ∈ V) {w : ι → K} (hw : w ∈ V) (h0 : w ≠ 0) :
    ∀ v, v ∈ V := by
  have hm : ∀ m : Matrix ι ι K, ∀ v ∈ V, m *ᵥ v ∈ V := by
    intro m
    have : m ∈ Submodule.span K ((fun g : GL ι K => g.val) '' G) := by
      rw [show Submodule.span K ((fun g : GL ι K => g.val) '' G) = ⊤ from hs]; trivial
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      exact hV g hg
    | zero => intro v _; simp
    | add a b _ _ ha hb =>
      intro v hv; rw [Matrix.add_mulVec]; exact V.add_mem (ha v hv) (hb v hv)
    | smul k a _ ha =>
      intro v hv; rw [Matrix.smul_mulVec]; exact V.smul_mem k (ha v hv)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
  have hi' : w i ≠ 0 := hi
  intro v
  have : (Matrix.of fun a b => if b = i then v a * (w i)⁻¹ else 0) *ᵥ w = v := by
    ext a
    simp [Matrix.mulVec, dotProduct, hi']
  rw [← this]
  exact hm _ _ hw

theorem normalisesSet_singleton_of_mem (Gh : Subgroup (GL (ι ⊕ Fin 2) K)) {h : GL (ι ⊕ Fin 2) K} (hh : h ∈ Gh) :
    NormalisesSet {h} (Gh : Set (GL (ι ⊕ Fin 2) K)) := by
  intro g hg x hx
  rw [Set.mem_singleton_iff.mp hg]
  exact Gh.mul_mem (Gh.mul_mem hh hx) (Gh.inv_mem hh)

theorem coset_sub (Gh : Subgroup (GL (ι ⊕ Fin 2) K)) :
    cosetP 1 (Gh : Set (GL (ι ⊕ Fin 2) K)) ⊆ (Gh : Set (GL (ι ⊕ Fin 2) K)) := by
  rintro _ ⟨k, hk, rfl⟩
  have : unipotentGenerated (Gh : Set (GL (ι ⊕ Fin 2) K)) ≤ Gh :=
    (Subgroup.closure_le _).mpr fun u hu => hu.1
  simpa using this hk

theorem part_one [CharZero K] (h2 : PropE2) (h3 : PropE3) (G : Subgroup (GL ι K))
    (c : GL ι K → ι → K) (Gh : Subgroup (GL (ι ⊕ Fin 2) K))
    (hGh : (Gh : Set (GL (ι ⊕ Fin 2) K)) = affSet G c) (hs : SpanAll (G : Set (GL ι K)))
    (hy : ∃ y ∈ noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K)), y ≠ 0 ∧ pLin y = 0) :
    ∀ w, ∃ h ∈ zClosure (Gh : Set (GL (ι ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w := by
  obtain ⟨y, hyL, hy0, hyp⟩ := hy
  have hsh : y ∈ (shapeM : Submodule K _) := by
    have := hyL
    rw [hGh] at this
    exact noriLieAlgebra_shapeM this
  have hyw := eq_nilColumnLinearMap_of_pLin_eq_zero hsh hyp
  set w0 : ι → K := fun i => y (Sum.inl i) (Sum.inr 0) with hw0
  have hw0ne : w0 ≠ 0 := by
    intro h
    apply hy0
    rw [hyw, h, map_zero]
  let V : Submodule K (ι → K) := (noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K))).comap nilColumnLinearMap
  have hV : ∀ g ∈ (G : Set (GL ι K)), ∀ v ∈ V, g.val *ᵥ v ∈ V := by
    intro g hg v hv
    have hh := affineGL_mem_affSet hGh hg
    have := (h2 (ι ⊕ Fin 2) K Gh).2 _ (normalisesSet_singleton_of_mem Gh hh) _ hv
    rw [affineGL_conj_nilColumnLinearMap] at this
    exact this
  have hw0V : w0 ∈ V := by
    show nilColumnLinearMap w0 ∈ noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K))
    rw [← hyw]; exact hyL
  intro w
  have hwV : nilColumnLinearMap w ∈ noriLieAlgebra (Gh : Set (GL (ι ⊕ Fin 2) K)) := stable_all hs V hV hw0V hw0ne w
  have h1 : (1 : GL (ι ⊕ Fin 2) K) ∈ zClosure (cosetP 1 (Gh : Set (GL (ι ⊕ Fin 2) K))) :=
    subset_zClosure₂ _ ⟨1, (unipotentGenerated _).one_mem, mul_one _⟩
  obtain ⟨h, hh, e⟩ := (h3 (ι ⊕ Fin 2) K Gh 1 0 (fun _ _ => by simp [evalAt]) 1 h1 _ hwV).2
    (nilColumnLinearMap_mul_self w)
  refine ⟨h, zClosure_mono₂ (coset_sub Gh) hh, ?_⟩
  rw [e, Units.val_one, one_mul, one_add_nilColumnLinearMap]

def affineTranslation (w : ι → K) : GL (ι ⊕ Fin 2) K := affineGL 1 w

theorem affineTranslation_val (w : ι → K) : (affineTranslation w).val = affineBlockMatrix 1 w := rfl

theorem eq_affineTranslation {w : ι → K} {h : GL (ι ⊕ Fin 2) K} (e : h.val = affineBlockMatrix 1 w) : h = affineTranslation w :=
  Units.ext e

theorem affineTranslation_add (a b : ι → K) : affineTranslation (a + b) = affineTranslation a * affineTranslation b := by
  unfold affineTranslation
  rw [affineGL_mul]
  simp [add_comm]

theorem affineTranslation_zero : affineTranslation (0 : ι → K) = 1 := affineGL_one

theorem affineTranslation_neg (a : ι → K) : affineTranslation (-a) = (affineTranslation a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← affineTranslation_add]
  simp [affineTranslation_zero]

theorem conj_affineTranslation (g : GL ι K) (v w : ι → K) :
    affineGL g v * affineTranslation w * (affineGL g v)⁻¹ = affineTranslation (g.val *ᵥ w) := by
  rw [mul_inv_eq_iff_eq_mul]
  unfold affineTranslation
  rw [affineGL_mul, affineGL_mul]
  simp [add_comm]

theorem cocycle_one_eq_zero {G : Subgroup (GL ι K)} {c : GL ι K → ι → K}
    (hc : IsCoc (G : Set (GL ι K)) c) : c 1 = 0 := by
  have := hc 1 G.one_mem 1 G.one_mem
  simpa using this

theorem ne_mulVec {g : GL ι K} (hg : g ≠ 1) : ∃ w, g.val *ᵥ w - w ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hg
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  have := sub_eq_zero.mp (hcon (Pi.single i 1))
  rw [this]
  simp only [Units.val_one, Matrix.one_mulVec]

theorem part_two (G : Subgroup (GL ι K)) (c : GL ι K → ι → K) (Gh : Subgroup (GL (ι ⊕ Fin 2) K))
    (hc : IsCoc (G : Set (GL ι K)) c) (hGh : (Gh : Set (GL (ι ⊕ Fin 2) K)) = affSet G c)
    (hs : SpanAll (G : Set (GL ι K)))
    (ht : ∀ w, ∃ h ∈ zClosure (Gh : Set (GL (ι ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w)
    (D : Subgroup (GL (ι ⊕ Fin 2) K)) (hDG : D ≤ Gh)
    (hN : NormalisesSet (Gh : Set (GL (ι ⊕ Fin 2) K)) (D : Set (GL (ι ⊕ Fin 2) K))) (hne : D ≠ ⊥) :
    ∀ w, ∃ h ∈ zClosure (D : Set (GL (ι ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w := by
  have hdetG : ∀ g ∈ Gh, g.val.det = 1 := by
    intro h hh
    obtain ⟨g, _, rfl⟩ := exists_eq_affineGL_of_mem_affSet hGh hh
    exact det_affineGL _ _
  have hdetD : ∀ g ∈ D, g.val.det = 1 := fun g hg => hdetG g (hDG hg)
  obtain ⟨D', hD'⟩ := exists_subgroup_eq_zClosure D hdetD
  have hcl := normalisesSet_zClosure Gh D hdetG hDG hN
  have hD'm : ∀ x, x ∈ D' ↔ x ∈ zClosure (D : Set (GL (ι ⊕ Fin 2) K)) := fun x => by
    rw [← hD']; rfl
  have htG : ∀ w : ι → K, affineTranslation w ∈ zClosure (Gh : Set (GL (ι ⊕ Fin 2) K)) := fun w => by
    obtain ⟨h, hh, e⟩ := ht w
    rwa [← eq_affineTranslation e]
  let B : Submodule K (ι → K) :=
    { carrier := {w | ∀ k : K, affineTranslation (k • w) ∈ D'}
      add_mem' := fun {a b} ha hb k => by
        rw [smul_add, affineTranslation_add]; exact D'.mul_mem (ha k) (hb k)
      zero_mem' := fun k => by
        rw [smul_zero, affineTranslation_zero]; exact D'.one_mem
      smul_mem' := fun k' a ha k => by
        rw [smul_smul]; exact ha _ }
  have hB : ∀ g ∈ (G : Set (GL ι K)), ∀ v ∈ B, g.val *ᵥ v ∈ B := by
    intro g hg v hv k
    have hh := affineGL_mem_affSet hGh hg
    rw [← Matrix.mulVec_smul, ← conj_affineTranslation g (c g), hD'm]
    exact hcl _ (subset_zClosure₂ _ hh) _ ((hD'm _).mp (hv k))
  obtain ⟨⟨n, hnD⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hn1' : n ≠ 1 := fun h => hn1 (Subtype.ext h)
  obtain ⟨g, hg, rfl⟩ := exists_eq_affineGL_of_mem_affSet hGh (hDG hnD)
  have hg1 : g ≠ 1 := by
    rintro rfl
    apply hn1'
    rw [cocycle_one_eq_zero hc]
    exact affineGL_one
  obtain ⟨w0, hw0⟩ := ne_mulVec hg1
  have hw0B : g.val *ᵥ w0 - w0 ∈ B := by
    intro k
    have e : k • (g.val *ᵥ w0 - w0) = g.val *ᵥ (k • w0) + -(k • w0) := by
      rw [smul_sub, Matrix.mulVec_smul, sub_eq_add_neg]
    have h1 : affineTranslation (k • w0) * (affineGL g (c g))⁻¹ * (affineTranslation (k • w0))⁻¹ ∈ D' := by
      rw [hD'm]
      exact hcl _ (htG _) _ (subset_zClosure₂ _ (D.inv_mem hnD))
    have h2 := D'.mul_mem ((hD'm _).mpr (subset_zClosure₂ _ hnD)) h1
    have e2 : affineGL g (c g) * (affineTranslation (k • w0) * (affineGL g (c g))⁻¹ * (affineTranslation (k • w0))⁻¹)
        = affineTranslation (g.val *ᵥ (k • w0)) * (affineTranslation (k • w0))⁻¹ := by
      rw [← conj_affineTranslation g (c g)]
      group
    rw [e2] at h2
    rw [e, affineTranslation_add, affineTranslation_neg]
    exact h2
  intro w
  have := stable_all hs B hB hw0B hw0 w 1
  rw [one_smul, hD'm] at this
  exact ⟨_, this, affineTranslation_val w⟩

end ZariskiClosureAffineTranslations

theorem propT_of (h1 : PropE1) (h2 : PropE2) (h3 : PropE3) (hCl : PropCl) : PropT := by
  intro ι K _ _ _ _ _ G c Gh hc hGh hs
  exact ⟨ZariskiClosureAffineTranslations.part_one h2 h3 G c Gh hGh hs, fun ht D hDG hN hne =>
    ZariskiClosureAffineTranslations.part_two G c Gh hc hGh hs ht D hDG hN hne⟩

end AutomorphyLifting.Q

end
end
section

open scoped Matrix Pointwise

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.FixedSquareZeroPerturbation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

def firstColumnMatrix₂ (w : ι → K) : Matrix ι (Fin 2) K := Matrix.of fun i j => if j = 0 then w i else 0

theorem firstColumnMatrix_add (a b : ι → K) : firstColumnMatrix₂ (a + b) = firstColumnMatrix₂ a + firstColumnMatrix₂ b := by
  ext i j; by_cases h : j = 0 <;> simp [firstColumnMatrix₂, h]

theorem firstColumnMatrix_zero : firstColumnMatrix₂ (0 : ι → K) = 0 := by
  ext i j; simp [firstColumnMatrix₂]

theorem firstColumnMatrix_mul_diagonal (w : ι → K) (a : K) : firstColumnMatrix₂ w * Matrix.diagonal ![1, a] = firstColumnMatrix₂ w := by
  ext i j; fin_cases j <;> simp [firstColumnMatrix₂, Matrix.mul_diagonal]

theorem mul_firstColumnMatrix (g : Matrix ι ι K) (w : ι → K) : g * firstColumnMatrix₂ w = firstColumnMatrix₂ (g *ᵥ w) := by
  ext i j
  fin_cases j <;> simp [firstColumnMatrix₂, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem affine_matrix_eq_fromBlocks_firstColumnMatrix (g : Matrix ι ι K) (w : ι → K) :
    affineBlockMatrix g w = Matrix.fromBlocks g (firstColumnMatrix₂ w) 0 (Matrix.diagonal ![1, g.det⁻¹]) := rfl

theorem affine_matrix_upper_left_block (g : Matrix ι ι K) (w : ι → K) : (affineBlockMatrix g w).toBlocks₁₁ = g := by
  rw [affine_matrix_eq_fromBlocks_firstColumnMatrix, Matrix.toBlocks_fromBlocks₁₁]

theorem diag_two_mul (a b : K) : Matrix.diagonal ![(1 : K), a] * Matrix.diagonal ![1, b]
    = Matrix.diagonal ![1, a * b] := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i; fin_cases i <;> simp

theorem diag_two_one : Matrix.diagonal ![(1 : K), 1] = 1 := by
  rw [← Matrix.diagonal_one]
  congr 1
  ext i; fin_cases i <;> simp

theorem affine_matrix_mul_affine_matrix (g g' : Matrix ι ι K) (w w' : ι → K) :
    affineBlockMatrix g w * affineBlockMatrix g' w' = affineBlockMatrix (g * g') (g *ᵥ w' + w) := by
  rw [affine_matrix_eq_fromBlocks_firstColumnMatrix, affine_matrix_eq_fromBlocks_firstColumnMatrix, affine_matrix_eq_fromBlocks_firstColumnMatrix, Matrix.fromBlocks_multiply, diag_two_mul, Matrix.det_mul, mul_inv,
    mul_firstColumnMatrix, firstColumnMatrix_mul_diagonal, firstColumnMatrix_add]
  simp

theorem affine_matrix_one_zero : affineBlockMatrix (1 : Matrix ι ι K) 0 = 1 := by
  rw [affine_matrix_eq_fromBlocks_firstColumnMatrix, firstColumnMatrix_zero, Matrix.det_one, inv_one, diag_two_one, Matrix.fromBlocks_one]

def affineBlockGL (g : GL ι K) (w : ι → K) : GL (ι ⊕ Fin 2) K where
  val := affineBlockMatrix g.val w
  inv := affineBlockMatrix g⁻¹.val (-(g⁻¹.val *ᵥ w))
  val_inv := by
    rw [affine_matrix_mul_affine_matrix, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]
    simp [affine_matrix_one_zero]
  inv_val := by
    rw [affine_matrix_mul_affine_matrix, ← Units.val_mul, inv_mul_cancel]
    simp [affine_matrix_one_zero]

theorem affineBlockGL_val (g : GL ι K) (w : ι → K) : (affineBlockGL g w).val = affineBlockMatrix g.val w := rfl

theorem affineBlockGL_inv_val (g : GL ι K) (w : ι → K) :
    (affineBlockGL g w)⁻¹.val = affineBlockMatrix g⁻¹.val (-(g⁻¹.val *ᵥ w)) := rfl

theorem exists_eq_affineBlockGL_of_mem_affSet {G : Set (GL ι K)} {c : GL ι K → ι → K} {Gh : Set (GL (ι ⊕ Fin 2) K)}
    (hGh : Gh = affSet G c) {h : GL (ι ⊕ Fin 2) K} (hh : h ∈ Gh) :
    ∃ g ∈ G, h = affineBlockGL g (c g) := by
  rw [hGh] at hh
  obtain ⟨g, hg, e⟩ := hh
  exact ⟨g, hg, Units.ext e⟩

def nilColumnMatrix (w : ι → K) : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K := Matrix.fromBlocks 0 (firstColumnMatrix₂ w) 0 0

theorem nilColumnMatrix_mul_self (w : ι → K) : nilColumnMatrix w * nilColumnMatrix w = 0 := by
  rw [nilColumnMatrix, Matrix.fromBlocks_multiply]; simp

theorem one_add_nilColumnMatrix (w : ι → K) : 1 + nilColumnMatrix w = affineBlockMatrix 1 w := by
  rw [nilColumnMatrix, affine_matrix_eq_fromBlocks_firstColumnMatrix, Matrix.det_one, inv_one, diag_two_one, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_add]
  simp

theorem affine_matrix_mul_nilColumnMatrix (g : Matrix ι ι K) (v w : ι → K) :
    affineBlockMatrix g v * nilColumnMatrix w = nilColumnMatrix (g *ᵥ w) := by
  rw [affine_matrix_eq_fromBlocks_firstColumnMatrix, nilColumnMatrix, nilColumnMatrix, Matrix.fromBlocks_multiply, mul_firstColumnMatrix]; simp

theorem nilColumnMatrix_mul_affine_matrix (g : Matrix ι ι K) (v w : ι → K) :
    nilColumnMatrix w * affineBlockMatrix g v = nilColumnMatrix w := by
  rw [affine_matrix_eq_fromBlocks_firstColumnMatrix, nilColumnMatrix, Matrix.fromBlocks_multiply, firstColumnMatrix_mul_diagonal]; simp

theorem nilColumnMatrix_ne_zero {w : ι → K} (hw : w ≠ 0) : nilColumnMatrix w ≠ 0 := by
  intro h
  apply hw
  ext i
  have := congrFun (congrFun h (Sum.inl i)) (Sum.inr 0)
  simpa [nilColumnMatrix, firstColumnMatrix₂] using this

theorem exists_fixed_vector {a : Matrix ι ι K} (h : (a - 1).det = 0) : ∃ w : ι → K, w ≠ 0 ∧ a *ᵥ w = w := by
  obtain ⟨w, hw, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at e
  exact sub_eq_zero.1 e

theorem block_triangular_of_le_affSet {G : Set (GL ι K)} {c : GL ι K → ι → K} {Gh D : Subgroup (GL (ι ⊕ Fin 2) K)}
    (hGh : (Gh : Set (GL (ι ⊕ Fin 2) K)) = affSet G c) (hD : D ≤ Gh) :
    IsBlockTriangularInjective (D : Set (GL (ι ⊕ Fin 2) K)) := by
  constructor
  · intro g hg
    obtain ⟨a, _, e⟩ := exists_eq_affineBlockGL_of_mem_affSet hGh (hD hg)
    rw [e, affineBlockGL_val, affine_matrix_eq_fromBlocks_firstColumnMatrix, Matrix.toBlocks_fromBlocks₂₁]
  · intro g hg g' hg' h
    obtain ⟨a, _, rfl⟩ := exists_eq_affineBlockGL_of_mem_affSet hGh (hD hg)
    obtain ⟨b, _, rfl⟩ := exists_eq_affineBlockGL_of_mem_affSet hGh (hD hg')
    have hab : a = b := by
      apply Units.ext
      have h' : (affineBlockMatrix a.val (c a)).toBlocks₁₁ = (affineBlockMatrix b.val (c b)).toBlocks₁₁ := h
      rwa [affine_matrix_upper_left_block, affine_matrix_upper_left_block] at h'
    rw [hab]

theorem normalisesSet_pSet {G : Set (GL ι K)} {c : GL ι K → ι → K} {Gh D : Subgroup (GL (ι ⊕ Fin 2) K)}
    (hGh : (Gh : Set (GL (ι ⊕ Fin 2) K)) = affSet G c) (hD : D ≤ Gh)
    (hN : NormalisesSet (Gh : Set (GL (ι ⊕ Fin 2) K)) (D : Set (GL (ι ⊕ Fin 2) K))) :
    NormalisesSet G (pSet (D : Set (GL (ι ⊕ Fin 2) K))) := by
  rintro a ha h ⟨d, hd, e⟩
  obtain ⟨b, _, rfl⟩ := exists_eq_affineBlockGL_of_mem_affSet hGh (hD hd)
  have hA : affineBlockGL a (c a) ∈ (Gh : Set (GL (ι ⊕ Fin 2) K)) := by
    rw [hGh]; exact ⟨a, ha, rfl⟩
  refine ⟨_, hN _ hA _ hd, ?_⟩
  rw [affineBlockGL_val, affine_matrix_upper_left_block] at e
  simp only [Units.val_mul, affineBlockGL_inv_val, affineBlockGL_val, affine_matrix_mul_affine_matrix, affine_matrix_upper_left_block, e]

end AutomorphyLifting.Q.FixedSquareZeroPerturbation
end
end
section

open scoped Matrix Pointwise

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.AffineGroupTranslations
open FixedSquareZeroPerturbation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

theorem pLin_affine_gl_val (g : GL ι F) (w : ι → F) : pLin (affineBlockGL g w).val = g.val := affine_matrix_upper_left_block _ _

theorem affine_gl_mul_affine_gl (g h : GL ι F) (w v : ι → F) :
    affineBlockGL g w * affineBlockGL h v = affineBlockGL (g * h) (g.val *ᵥ v + w) :=
  Units.ext (affine_matrix_mul_affine_matrix _ _ _ _)

theorem affine_gl_inv (g : GL ι F) (w : ι → F) :
    (affineBlockGL g w)⁻¹ = affineBlockGL g⁻¹ (-(g⁻¹.val *ᵥ w)) := Units.ext (affineBlockGL_inv_val g w)

theorem affine_gl_one_zero : affineBlockGL (1 : GL ι F) 0 = 1 := Units.ext affine_matrix_one_zero

theorem p_inj {g h : GL ι F} {w v : ι → F} (e : pLin (affineBlockGL g w).val = pLin (affineBlockGL h v).val) :
    g = h := by
  rw [pLin_affine_gl_val, pLin_affine_gl_val] at e
  exact Units.ext e

theorem isCoc_zero (S : Set (GL ι F)) : IsCoc S (0 : GL ι F → ι → F) := by
  intro g _ h _
  simp

def cocycleGraphHom (S : Subgroup (GL ι F)) (c : GL ι F → ι → F) (hc : IsCoc (S : Set (GL ι F)) c) :
    S →* GL (ι ⊕ Fin 2) F :=
  MonoidHom.mk' (fun g => affineBlockGL g.1 (c g.1)) fun a b => by
    rw [affine_gl_mul_affine_gl, Subgroup.coe_mul, hc _ a.2 _ b.2, add_comm]

theorem phi_inj (S : Subgroup (GL ι F)) (c : GL ι F → ι → F) (hc : IsCoc (S : Set (GL ι F)) c) :
    Function.Injective (cocycleGraphHom S c hc) := fun _ _ e =>
  Subtype.ext (p_inj (congrArg (fun h : GL (ι ⊕ Fin 2) F => pLin h.val) e))

def graphS (S : Subgroup (GL ι F)) (c : GL ι F → ι → F) (hc : IsCoc (S : Set (GL ι F)) c) :
    Subgroup (GL (ι ⊕ Fin 2) F) := (cocycleGraphHom S c hc).range

theorem coe_graphS (S : Subgroup (GL ι F)) (c : GL ι F → ι → F) (hc : IsCoc (S : Set (GL ι F)) c) :
    (graphS S c hc : Set (GL (ι ⊕ Fin 2) F)) = affSet (S : Set (GL ι F)) c := by
  ext h
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, e⟩
    exact ⟨⟨g, hg⟩, Units.ext e.symm⟩

theorem card_graphS (S : Subgroup (GL ι F)) (c : GL ι F → ι → F) (hc : IsCoc (S : Set (GL ι F)) c) :
    Nat.card (graphS S c hc) = Nat.card S :=
  Nat.card_congr (MonoidHom.ofInjective (phi_inj S c hc)).toEquiv.symm

theorem finite_graphS (S : Subgroup (GL ι F)) (c : GL ι F → ι → F) (hc : IsCoc (S : Set (GL ι F)) c)
    [Finite S] : Finite (graphS S c hc) := by
  exact Finite.of_surjective (cocycleGraphHom S c hc).rangeRestrict (cocycleGraphHom S c hc).rangeRestrict_surjective

theorem det_graphS (S : Subgroup (GL ι F)) (c : GL ι F → ι → F) (hc : IsCoc (S : Set (GL ι F)) c) :
    ∀ g ∈ graphS S c hc, g.val.det = 1 := by
  rintro _ ⟨g, rfl⟩
  have hd : g.1.val.det ≠ 0 := (Matrix.isUnits_det_units g.1).ne_zero
  show (affineBlockMatrix _ _).det = 1
  simp [affineBlockMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Fin.prod_univ_two, hd]

theorem order_graphS (S : Subgroup (GL ι F)) (c : GL ι F → ι → F) (hc : IsCoc (S : Set (GL ι F)) c)
    {g : GL ι F} (hg : g ∈ S) : affineBlockGL g (c g) ∈ graphS S c hc ∧ orderOf (affineBlockGL g (c g)) = orderOf g := by
  refine ⟨⟨⟨g, hg⟩, rfl⟩, ?_⟩
  have := orderOf_injective (cocycleGraphHom S c hc) (phi_inj S c hc) ⟨g, hg⟩
  rw [Subgroup.orderOf_mk] at this
  exact this

theorem cob_avg (S : Subgroup (GL ι F)) [Finite S] {c : GL ι F → ι → F}
    (hc : IsCoc (S : Set (GL ι F)) c) (hN : (Nat.card S : F) ≠ 0) :
    IsCob (S : Set (GL ι F)) c := by
  classical
  have := Fintype.ofFinite S
  set s : ι → F := ∑ h : S, c h.1 with hs
  refine ⟨-((Nat.card S : F)⁻¹ • s), fun g hg => ?_⟩
  have key : g.val *ᵥ s = s - (Nat.card S : F) • c g := by
    have h1 : g.val *ᵥ s = ∑ h : S, g.val *ᵥ c h.1 := by
      rw [hs, ← Matrix.mulVecLin_apply, map_sum]
      rfl
    have h2 : ∀ h : S, g.val *ᵥ c h.1 = c (g * h.1) - c g := fun h => by
      rw [hc g hg _ h.2]
      abel
    have h3 : ∑ h : S, c (g * h.1) = s :=
      Equiv.sum_comp (Equiv.mulLeft (⟨g, hg⟩ : S)) fun h : S => c h.1
    rw [h1, Finset.sum_congr rfl fun h _ => h2 h, Finset.sum_sub_distrib, h3]
    simp [Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  rw [Matrix.mulVec_neg, Matrix.mulVec_smul, key, smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
  abel

section Lift
variable {S : Subgroup (GL ι F)} {c : GL ι F → ι → F}
  {Gh L0 L : Subgroup (GL (ι ⊕ Fin 2) F)}

theorem of_L0 (h0 : (L0 : Set (GL (ι ⊕ Fin 2) F)) = affSet (S : Set (GL ι F)) 0)
    {x : GL (ι ⊕ Fin 2) F} (hx : x ∈ L0) : ∃ g ∈ S, x = affineBlockGL g 0 :=
  exists_eq_affineBlockGL_of_mem_affSet h0 hx

theorem lift_form (h1 : (Gh : Set (GL (ι ⊕ Fin 2) F)) = affSet (S : Set (GL ι F)) c)
    (h0 : (L0 : Set (GL (ι ⊕ Fin 2) F)) = affSet (S : Set (GL ι F)) 0) (hL : L ≤ L0)
    {h x : GL (ι ⊕ Fin 2) F} (hh : h ∈ Gh) (hx : x ∈ L) (e : pLin x.val = pLin h.val) :
    ∃ g ∈ S, h = affineBlockGL g (c g) ∧ x = affineBlockGL g 0 := by
  obtain ⟨g, hg, rfl⟩ := exists_eq_affineBlockGL_of_mem_affSet h1 hh
  obtain ⟨a, _, rfl⟩ := of_L0 h0 (hL hx)
  obtain rfl := p_inj e
  exact ⟨a, hg, rfl, rfl⟩

theorem exists_lift (h1 : (Gh : Set (GL (ι ⊕ Fin 2) F)) = affSet (S : Set (GL ι F)) c)
    (h0 : (L0 : Set (GL (ι ⊕ Fin 2) F)) = affSet (S : Set (GL ι F)) 0) (hL : L ≤ L0) :
    ∃ Lh : Subgroup (GL (ι ⊕ Fin 2) F), (Lh : Set (GL (ι ⊕ Fin 2) F)) =
      {h | h ∈ Gh ∧ ∃ x ∈ L, pLin x.val = pLin h.val} := by
  refine ⟨{ carrier := {h | h ∈ Gh ∧ ∃ x ∈ L, pLin x.val = pLin h.val}
            mul_mem' := ?_, one_mem' := ⟨Gh.one_mem, 1, L.one_mem, rfl⟩, inv_mem' := ?_ }, rfl⟩
  · rintro a b ⟨ha, x, hx, ex⟩ ⟨hb, y, hy, ey⟩
    obtain ⟨g, _, rfl, rfl⟩ := lift_form h1 h0 hL ha hx ex
    obtain ⟨g', _, rfl, rfl⟩ := lift_form h1 h0 hL hb hy ey
    refine ⟨Gh.mul_mem ha hb, _, L.mul_mem hx hy, ?_⟩
    rw [affine_gl_mul_affine_gl, affine_gl_mul_affine_gl, pLin_affine_gl_val, pLin_affine_gl_val]
  · rintro a ⟨ha, x, hx, ex⟩
    obtain ⟨g, _, rfl, rfl⟩ := lift_form h1 h0 hL ha hx ex
    refine ⟨Gh.inv_mem ha, _, L.inv_mem hx, ?_⟩
    rw [affine_gl_inv, affine_gl_inv, pLin_affine_gl_val, pLin_affine_gl_val]

theorem normalisesSet_lift (h1 : (Gh : Set (GL (ι ⊕ Fin 2) F)) = affSet (S : Set (GL ι F)) c)
    (h0 : (L0 : Set (GL (ι ⊕ Fin 2) F)) = affSet (S : Set (GL ι F)) 0) (hL : L ≤ L0)
    (hn : NormalisesSet (L0 : Set (GL (ι ⊕ Fin 2) F)) (L : Set (GL (ι ⊕ Fin 2) F)))
    {Lh : Subgroup (GL (ι ⊕ Fin 2) F)} (e : (Lh : Set (GL (ι ⊕ Fin 2) F)) =
      {h | h ∈ Gh ∧ ∃ x ∈ L, pLin x.val = pLin h.val}) :
    NormalisesSet (Gh : Set (GL (ι ⊕ Fin 2) F)) (Lh : Set (GL (ι ⊕ Fin 2) F)) := by
  intro a ha b hb
  rw [e] at hb ⊢
  obtain ⟨hbG, x, hx, ex⟩ := hb
  obtain ⟨t, _, rfl, rfl⟩ := lift_form h1 h0 hL hbG hx ex
  have haG : a ∈ Gh := ha
  obtain ⟨s, hs, rfl⟩ := exists_eq_affineBlockGL_of_mem_affSet h1 ha
  have hy : affineBlockGL s 0 ∈ L0 := by
    have : affineBlockGL s 0 ∈ (L0 : Set (GL (ι ⊕ Fin 2) F)) := by
      rw [h0]
      exact ⟨s, hs, rfl⟩
    exact this
  refine ⟨Gh.mul_mem (Gh.mul_mem haG hbG) (Gh.inv_mem haG), _, hn _ hy _ hx, ?_⟩
  simp only [affine_gl_inv, affine_gl_mul_affine_gl, pLin_affine_gl_val]

end Lift
end AutomorphyLifting.Q.AffineGroupTranslations
end
end
section

open scoped Matrix Pointwise
open Polynomial

noncomputable section
namespace AutomorphyLifting.Q.FixedSquareZeroPerturbation

section Poly
variable {N K : Type} [Fintype N] [DecidableEq N] [Field K]

theorem exists_det_poly {n : ℕ} (φ : Matrix N N K →ₗ[K] (Fin n → K)) :
    ∃ P : MvPolynomial (N × N) K, ∀ x : Matrix N N K,
      evalAt x P = (Matrix.of fun i j : Fin n => φ (x ^ (j : ℕ)) i).det := by
  let Xm : Matrix N N (MvPolynomial (N × N) K) := Matrix.of fun a b => MvPolynomial.X (a, b)
  let Q : Matrix (Fin n) (Fin n) (MvPolynomial (N × N) K) := Matrix.of fun i j =>
    ∑ a, ∑ b, MvPolynomial.C (φ (Matrix.single a b 1) i) * (Xm ^ (j : ℕ)) a b
  refine ⟨Q.det, fun x => ?_⟩
  let ev : MvPolynomial (N × N) K →+* K := MvPolynomial.eval (fun ij => x ij.1 ij.2)
  have hX : ev.mapMatrix Xm = x := by
    ext a b
    simp [Xm, ev]
  have hpow : ∀ (m : ℕ) (a b : N), ev ((Xm ^ m) a b) = (x ^ m) a b := by
    intro m a b
    have h := map_pow ev.mapMatrix Xm m
    rw [hX] at h
    rw [← h]
    rfl
  change ev Q.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  have hx : φ (x ^ (j : ℕ)) i = ∑ a, ∑ b, φ (Matrix.single a b 1) i * (x ^ (j : ℕ)) a b := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (x ^ (j : ℕ))]
    simp only [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : Matrix.single a b ((x ^ (j : ℕ)) a b) = ((x ^ (j : ℕ)) a b) • Matrix.single a b (1 : K) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Q, map_sum, map_mul, hpow, hx]
  simp [ev]

theorem zClosure_mono {S T : Set (GL N K)} (h : S ⊆ T) : zClosure S ⊆ zClosure T :=
  fun _ hg P hP => hg P fun s hs => hP s (h hs)

theorem subset_zClosure (S : Set (GL N K)) : S ⊆ zClosure S :=
  fun g hg _ hP => hP g hg

theorem semis_one : IsDiagonalisableMatrix (1 : Matrix N N K) :=
  ⟨1, fun _ => 1, by simp⟩

theorem exists_max_semis (D : Subgroup (GL N K)) : ∃ g ∈ D, IsDiagonalisableMatrix g.val ∧
    ∀ s ∈ D, IsDiagonalisableMatrix s.val → (minpoly K s.val).natDegree ≤ (minpoly K g.val).natDegree := by
  let A : Set ℕ := {n | ∃ s ∈ D, IsDiagonalisableMatrix s.val ∧ (minpoly K s.val).natDegree = n}
  have hne : A.Nonempty := ⟨_, 1, D.one_mem, semis_one, rfl⟩
  have hbd : BddAbove A := ⟨Fintype.card N, by
    rintro n ⟨s, _, _, rfl⟩
    exact minpoly_natDegree_le s.val⟩
  obtain ⟨g, hg, hS, e⟩ := Nat.sSup_mem hne hbd
  refine ⟨g, hg, hS, fun s hs hSs => ?_⟩
  rw [e]
  exact le_csSup hbd ⟨s, hs, hSs, rfl⟩

theorem no_nil_in_closure (D : Subgroup (GL N K))
    (hdense : (D : Set (GL N K)) ⊆ zClosure {g | g ∈ D ∧ IsDiagonalisableMatrix g.val})
    (g : GL N K) (hgS : IsDiagonalisableMatrix g.val)
    (hmax : ∀ s ∈ D, IsDiagonalisableMatrix s.val → (minpoly K s.val).natDegree ≤ (minpoly K g.val).natDegree)
    (e : Matrix N N K) (h1 : g.val * e = e) (h2 : e * g.val = e) (h3 : e * e = 0) (he : e ≠ 0)
    (h : GL N K) (hh : h ∈ zClosure (D : Set (GL N K))) (hval : h.val = g.val + e) : False := by
  set k := (minpoly K g.val).natDegree with hk
  have hv : LinearIndependent K (fun j : Fin (k + 1) => h.val ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    let f : K[X] := ∑ j : Fin (k + 1), C (c j) * X ^ (j : ℕ)
    have hcoef : f.coeff i = c i := by
      simp only [f, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
        simp [this]
      · simp
    have hf : f ≠ 0 := by
      intro h0
      rw [h0] at hcoef
      exact hci (by simpa using hcoef.symm)
    have hdeg : f.natDegree ≤ k := by
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)
    refine aeval_add_nil_ne g.val e h1 h2 h3 he (IsIntegral.of_finite K _) (semis_separable hgS) f hf hdeg ?_
    rw [← hval]
    simp only [f, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact hc
  obtain ⟨φ, hφ⟩ := exists_dual_family _ hv
  obtain ⟨P, hP⟩ := exists_det_poly φ
  have hsemi : ∀ s ∈ {g : GL N K | g ∈ D ∧ IsDiagonalisableMatrix g.val}, evalAt s.val P = 0 := by
    rintro s ⟨hsD, hsS⟩
    rw [hP, ← Matrix.exists_mulVec_eq_zero_iff]
    have hdeg : (minpoly K s.val).natDegree < k + 1 := Nat.lt_succ_iff.2 (hmax s hsD hsS)
    have hmon : (minpoly K s.val).Monic := minpoly.monic (IsIntegral.of_finite K _)
    refine ⟨fun j => (minpoly K s.val).coeff j, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨_, hdeg⟩
      have h1 : (minpoly K s.val).coeff (minpoly K s.val).natDegree = 1 := hmon.coeff_natDegree
      simp [h1] at this
    · have hsum := aeval_eq_sum_range' hdeg s.val
      rw [minpoly.aeval, ← Fin.sum_univ_eq_sum_range (fun j => (minpoly K s.val).coeff j • s.val ^ j)] at hsum
      ext i
      have := congrFun (congrArg φ hsum) i
      simp only [map_zero, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hD : ∀ d ∈ (D : Set (GL N K)), evalAt d.val P = 0 := fun d hd => hdense hd P hsemi
  have h0 := hh P hD
  rw [hP] at h0
  have hone : (Matrix.of fun i j : Fin (k + 1) => φ (h.val ^ (j : ℕ)) i) = 1 := by
    ext i j
    rw [Matrix.of_apply, hφ j, Matrix.one_apply, Pi.single_apply]
  rw [hone, Matrix.det_one] at h0
  exact one_ne_zero h0

end Poly

end AutomorphyLifting.Q.FixedSquareZeroPerturbation

namespace AutomorphyLifting.Q
open AutomorphyLifting.Q.FixedSquareZeroPerturbation

theorem propCaseI_of (h1b : JordanDecompositionUnipotents) (hS : SemisimpleElementsDense) (hCl : PropCl) : PropCaseI := by
  intro ι K _ _ _ _ _ G c Gh D _ hGh hspan hDG hN hJ hT hdet
  have hdense := hS ι (Fin 2) K D (G : Set (GL ι K)) (block_triangular_of_le_affSet hGh hDG) hJ
    (normalisesSet_pSet hGh hDG hN) hspan
  obtain ⟨g, hgD, hgS, hmax⟩ := exists_max_semis D
  obtain ⟨a, _, hga⟩ := exists_eq_affineBlockGL_of_mem_affSet hGh (hDG hgD)
  have hd := hdet g hgD
  have hp : pLin g.val = a.val := by
    rw [hga, affineBlockGL_val]
    exact affine_matrix_upper_left_block _ _
  rw [hp] at hd
  obtain ⟨w, hw, haw⟩ := exists_fixed_vector hd
  obtain ⟨t, ht, htv⟩ := hT w
  have hgt : g * t ∈ zClosure (D : Set (GL (ι ⊕ Fin 2) K)) := by
    refine zClosure_mono ?_ ((hCl (ι ⊕ Fin 2) K).1 _ _ g (subset_zClosure _ hgD) t ht)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact D.mul_mem hx hy
  have h1 : g.val * nilColumnMatrix w = nilColumnMatrix w := by
    rw [hga, affineBlockGL_val, affine_matrix_mul_nilColumnMatrix, haw]
  have h2 : nilColumnMatrix w * g.val = nilColumnMatrix w := by
    rw [hga, affineBlockGL_val, nilColumnMatrix_mul_affine_matrix]
  refine no_nil_in_closure D hdense g hgS hmax (nilColumnMatrix w) h1 h2 (nilColumnMatrix_mul_self w) (nilColumnMatrix_ne_zero hw) _ hgt ?_
  rw [Units.val_mul, htv, ← one_add_nilColumnMatrix, mul_add, mul_one, h1]

end AutomorphyLifting.Q

end
end
