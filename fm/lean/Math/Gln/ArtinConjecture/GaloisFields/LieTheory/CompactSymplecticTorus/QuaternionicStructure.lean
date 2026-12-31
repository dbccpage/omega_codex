import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
import Gln.ArtinConjecture.GaloisFields.LieTheory.CompactSymplecticTorus.EigenvectorPairs
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SymplecticDiagonalization
open ArtinGalois.AW

variable {n : ℕ}

def rv (i : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  ⟨if i.val = 0 then 0 else 2 * n + 1 - i.val, by split_ifs <;> omega⟩

def sg (i : Fin (2 * n + 1)) : ℂ := if i.val = 0 then 0 else if i.val ≤ n then 1 else -1

lemma indexInvolution_val₂ (i : Fin (2 * n + 1)) : (rv i).val = if i.val = 0 then 0 else 2 * n + 1 - i.val := rfl

lemma indexInvolution_indexInvolution (i : Fin (2 * n + 1)) : rv (rv i) = i := by
  ext; have := i.isLt; simp only [indexInvolution_val₂]; split_ifs <;> omega

lemma rv_val_eq_zero_iff (i : Fin (2 * n + 1)) : (rv i).val = 0 ↔ i.val = 0 := by
  have := i.isLt; rw [indexInvolution_val₂]; split_ifs <;> omega

lemma sg_eq_zero (i : Fin (2 * n + 1)) (h : i.val = 0) : sg i = 0 := by simp [sg, h]

lemma sg_rv_eq_neg (i : Fin (2 * n + 1)) : sg (rv i) = - sg i := by
  have := i.isLt
  by_cases h0 : i.val = 0
  · rw [sg_eq_zero i h0, sg_eq_zero _ ((rv_val_eq_zero_iff i).mpr h0), neg_zero]
  · have hr : (rv i).val = 2 * n + 1 - i.val := by rw [indexInvolution_val₂, if_neg h0]
    unfold sg
    rw [hr, if_neg h0, if_neg (by omega)]
    by_cases hle : i.val ≤ n
    · rw [if_neg (by omega), if_pos hle]
    · rw [if_pos (by omega), if_neg hle, neg_neg]

lemma conj_indexSign (i : Fin (2 * n + 1)) : conj (sg i) = sg i := by
  unfold sg; split_ifs <;> simp

lemma sg_mul_self₅ (i : Fin (2 * n + 1)) (h : i.val ≠ 0) : sg i * sg i = 1 := by
  unfold sg; rw [if_neg h]; split_ifs <;> norm_num

lemma structureMatrix_apply (i k : Fin (2 * n + 1)) : DegenerateAlternatingMatrix n i k = if k = rv i then sg i else 0 := by
  have := i.isLt; have := k.isLt
  simp only [DegenerateAlternatingMatrix, of_apply, sg]
  by_cases h : i.val + k.val = 2 * n + 1
  · have hi0 : i.val ≠ 0 := by omega
    have hk : k = rv i := Fin.ext (by rw [indexInvolution_val₂, if_neg hi0]; omega)
    rw [if_pos h, if_pos hk, if_neg hi0]
    by_cases hle : i.val ≤ n
    · rw [if_pos (by rw [Fin.lt_def]; omega), if_pos hle]
    · rw [if_neg (by rw [Fin.lt_def]; omega), if_neg hle]
  · rw [if_neg h]
    by_cases hk : k = rv i
    · rw [if_pos hk]
      have : k.val = if i.val = 0 then 0 else 2 * n + 1 - i.val := by rw [hk, indexInvolution_val₂]
      split_ifs at this ⊢ <;> first | rfl | omega
    · rw [if_neg hk]

lemma Jm_mulVec_apply (w : Fin (2 * n + 1) → ℂ) (i : Fin (2 * n + 1)) :
    (DegenerateAlternatingMatrix n *ᵥ w) i = sg i * w (rv i) := by
  simp only [mulVec, dotProduct, structureMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]


abbrev OddEuclideanSpace (n : ℕ) := EuclideanSpace ℂ (Fin (2 * n + 1))

def quaternionicStructureMap (x : OddEuclideanSpace n) : OddEuclideanSpace n := WithLp.toLp 2 (DegenerateAlternatingMatrix n *ᵥ star (WithLp.ofLp x))

lemma jv_apply_eq_sg_mul_conj (x : OddEuclideanSpace n) (i : Fin (2 * n + 1)) : quaternionicStructureMap x i = sg i * conj (x (rv i)) := by
  simp [quaternionicStructureMap, Jm_mulVec_apply]

lemma inner_sum (x y : OddEuclideanSpace n) : ⟪x, y⟫_ℂ = ∑ i, conj (x i) * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

def e0 : OddEuclideanSpace n := EuclideanSpace.single 0 1

def OrthogonalComplementFirstVector (n : ℕ) : Submodule ℂ (OddEuclideanSpace n) := (ℂ ∙ (e0 : OddEuclideanSpace n))ᗮ

lemma mem_orthogonalComplementFirstVector (x : OddEuclideanSpace n) : x ∈ OrthogonalComplementFirstVector n ↔ x 0 = 0 := by
  rw [OrthogonalComplementFirstVector, Submodule.mem_orthogonal_singleton_iff_inner_right, e0, EuclideanSpace.inner_single_left]
  simp

lemma jv_mem_orthogonalComplementFirstVector (x : OddEuclideanSpace n) : quaternionicStructureMap x ∈ OrthogonalComplementFirstVector n := by
  rw [mem_orthogonalComplementFirstVector, jv_apply_eq_sg_mul_conj, sg_eq_zero _ rfl, zero_mul]

lemma jv_smul_eq_conj_smul (c : ℂ) (x : OddEuclideanSpace n) : quaternionicStructureMap (c • x) = conj c • quaternionicStructureMap x := by
  ext i; simp only [jv_apply_eq_sg_mul_conj, PiLp.smul_apply, smul_eq_mul, map_mul]; ring

lemma jv_jv_eq_neg (x : OddEuclideanSpace n) (hx : x ∈ OrthogonalComplementFirstVector n) : quaternionicStructureMap (quaternionicStructureMap x) = -x := by
  rw [mem_orthogonalComplementFirstVector] at hx
  ext i
  rw [jv_apply_eq_sg_mul_conj, jv_apply_eq_sg_mul_conj, indexInvolution_indexInvolution, map_mul, conj_indexSign, Complex.conj_conj, sg_rv_eq_neg, PiLp.neg_apply]
  by_cases h0 : i.val = 0
  · have : i = 0 := Fin.ext h0
    subst this; rw [hx]; simp
  · linear_combination (-(x i)) * sg_mul_self₅ i h0

lemma sum_comp_rv (F : Fin (2 * n + 1) → ℂ) : ∑ i, F (rv i) = ∑ i, F i :=
  Equiv.sum_comp (Function.Involutive.toPerm rv indexInvolution_indexInvolution) F

lemma inner_jv_jv (x y : OddEuclideanSpace n) (hx : x ∈ OrthogonalComplementFirstVector n) : ⟪quaternionicStructureMap x, quaternionicStructureMap y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [mem_orthogonalComplementFirstVector] at hx
  rw [inner_sum, inner_sum, ← sum_comp_rv (fun i => conj (y i) * x i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jv_apply_eq_sg_mul_conj, jv_apply_eq_sg_mul_conj, map_mul, conj_indexSign, Complex.conj_conj]
  by_cases h0 : i.val = 0
  · have h1 : rv i = 0 := Fin.ext ((rv_val_eq_zero_iff i).mpr h0)
    rw [sg_eq_zero i h0, h1, hx]; ring
  · linear_combination (x (rv i) * conj (y (rv i))) * sg_mul_self₅ i h0

lemma form_eq (x y : OddEuclideanSpace n) : (WithLp.ofLp x) ⬝ᵥ (DegenerateAlternatingMatrix n *ᵥ WithLp.ofLp y) = - ⟪quaternionicStructureMap x, y⟫_ℂ := by
  rw [inner_sum, ← sum_comp_rv]
  simp only [dotProduct, Jm_mulVec_apply, jv_apply_eq_sg_mul_conj, indexInvolution_indexInvolution, sg_rv_eq_neg, map_mul, map_neg, conj_indexSign,
    Complex.conj_conj]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def gl (G : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) : OddEuclideanSpace n →ₗ[ℂ] OddEuclideanSpace n := Matrix.toEuclideanLin G

lemma gl_ofLp (G : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (x : OddEuclideanSpace n) :
    WithLp.ofLp (gl G x) = G *ᵥ WithLp.ofLp x := rfl

lemma gl_isom (G : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hG : star G * G = 1) (x y : OddEuclideanSpace n) :
    ⟪gl G x, gl G y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, gl_ofLp,
    gl_ofLp, star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec,
    ← star_eq_conjTranspose, hG, one_mulVec, dotProduct_comm]


section GroupFacts₂
variable (G : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)

lemma star_structureMatrix_apply (i k : Fin (2 * n + 1)) : star (DegenerateAlternatingMatrix n i k) = DegenerateAlternatingMatrix n i k := by
  rw [structureMatrix_apply]; split_ifs
  · exact conj_indexSign i
  · simp

lemma star_mulVec' (v : Fin (2 * n + 1) → ℂ) : star (G *ᵥ v) = G.map star *ᵥ star v := by
  ext i; simp [mulVec, dotProduct, star_sum]

lemma conj_mul_tr (hU : G * star G = 1) : G.map star * Gᵀ = 1 := by
  ext i k
  have h := congrFun (congrFun hU k) i
  simp only [mul_apply, star_apply, one_apply, map_apply, transpose_apply] at h ⊢
  have e : (if i = k then (1 : ℂ) else 0) = if k = i then 1 else 0 := by
    by_cases hik : i = k <;> simp [hik, eq_comm]
  rw [e, ← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

lemma mul_Jm_eq_Jm_mul_map_star (hU : G * star G = 1) (hS : Gᵀ * DegenerateAlternatingMatrix n * G = DegenerateAlternatingMatrix n) : G * DegenerateAlternatingMatrix n = DegenerateAlternatingMatrix n * G.map star := by
  have h2 : DegenerateAlternatingMatrix n * G = G.map star * DegenerateAlternatingMatrix n := by
    calc DegenerateAlternatingMatrix n * G = (G.map star * Gᵀ) * DegenerateAlternatingMatrix n * G := by rw [conj_mul_tr G hU, one_mul]
      _ = G.map star * (Gᵀ * DegenerateAlternatingMatrix n * G) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS]
  ext i k
  have h := congrArg star (congrFun (congrFun h2 i) k)
  simp only [mul_apply, star_sum, star_mul', map_apply, star_structureMatrix_apply, star_star] at h ⊢
  rw [← h]

lemma action_quaternionicStructureMap_comm (hU : G * star G = 1) (hS : Gᵀ * DegenerateAlternatingMatrix n * G = DegenerateAlternatingMatrix n) (x : OddEuclideanSpace n) :
    gl G (quaternionicStructureMap x) = quaternionicStructureMap (gl G x) := by
  apply WithLp.ofLp_injective
  rw [gl_ofLp]
  simp only [quaternionicStructureMap, WithLp.ofLp_toLp]
  rw [gl_ofLp, star_mulVec', mulVec_mulVec, mul_Jm_eq_Jm_mul_map_star G hU hS, ← mulVec_mulVec]

lemma gl_e0 (he : G *ᵥ Pi.single 0 1 = Pi.single 0 1) : gl G e0 = e0 := by
  apply WithLp.ofLp_injective
  rw [gl_ofLp]
  simpa [e0] using he

lemma gl_mem_orthogonalComplementFirstVector (hU : star G * G = 1) (he : G *ᵥ Pi.single 0 1 = Pi.single 0 1) (x : OddEuclideanSpace n)
    (hx : x ∈ OrthogonalComplementFirstVector n) : gl G x ∈ OrthogonalComplementFirstVector n := by
  rw [OrthogonalComplementFirstVector, Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
  rw [← gl_e0 G he, gl_isom G hU, hx]

def dat (hU : star G * G = 1) (hU' : G * star G = 1) (hS : Gᵀ * DegenerateAlternatingMatrix n * G = DegenerateAlternatingMatrix n) : Dat (OddEuclideanSpace n) where
  g := gl G
  j := quaternionicStructureMap
  V := OrthogonalComplementFirstVector n
  hg := gl_isom G hU
  hjj := jv_jv_eq_neg
  hji := fun x hx y _ => inner_jv_jv x y hx
  hjs := jv_smul_eq_conj_smul
  hgj := action_quaternionicStructureMap_comm G hU' hS

end GroupFacts₂

section entries
variable (f : Fin (2 * n + 1) → OddEuclideanSpace n)

def cols : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ := Matrix.of fun i a => f a i

lemma cols_conj (Q : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (a b : Fin (2 * n + 1)) :
    (star (cols f) * Q * cols f) a b = ⟪f a, gl Q (f b)⟫_ℂ := by
  rw [inner_sum]
  simp only [mul_apply, star_apply, cols, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (gl Q (f b)) i = ∑ k, Q i k * f b k := rfl
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.star_def]; ring

lemma cols_star (a b : Fin (2 * n + 1)) : (star (cols f) * cols f) a b = ⟪f a, f b⟫_ℂ := by
  rw [inner_sum]
  simp only [mul_apply, star_apply, cols, of_apply, RCLike.star_def]

lemma cols_form (a b : Fin (2 * n + 1)) :
    ((cols f)ᵀ * DegenerateAlternatingMatrix n * cols f) a b = (WithLp.ofLp (f a)) ⬝ᵥ (DegenerateAlternatingMatrix n *ᵥ WithLp.ofLp (f b)) := by
  simp only [mul_apply, transpose_apply, cols, of_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma cols_single : cols f *ᵥ Pi.single 0 1 = WithLp.ofLp (f 0) := by
  ext i; simp [cols, mulVec, dotProduct, Pi.single_apply]

end entries

end ArtinGaloisProofs.SymplecticDiagonalization
end
