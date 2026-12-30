import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Discriminant.Stable

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Matrix Submodule Set Family ProP.Count
open LinearMap (BilinForm)
open scoped Kronecker

namespace Discriminant

section matrices
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J] {H S : Matrix ι ι ℝ}

def traceForm (ι : Type) [Fintype ι] : BilinForm ℝ (Matrix ι ι ℝ) :=
  (LinearMap.mul ℝ _).compr₂ (traceLinearMap ι ℝ ℝ)

theorem traceForm_apply (a b : Matrix ι ι ℝ) : traceForm ι a b = (a * b).trace := rfl

def hilbertSchmidt (H S : Matrix ι ι ℝ) : BilinForm ℝ (Matrix ι ι ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => ((a * S)ᵀ * H * (b * S)).trace) (by simp [add_mul]) (by simp)
    (by simp [add_mul, mul_add]) (by simp)

theorem hilbertSchmidt_apply (a b : Matrix ι ι ℝ) :
    hilbertSchmidt H S a b = ((a * S)ᵀ * H * (b * S)).trace := rfl

theorem hilbertSchmidt_eq_sum (a b : Matrix ι ι ℝ) :
    hilbertSchmidt H S a b = ∑ c, (a * S)ᵀ c ⬝ᵥ H *ᵥ (b * S)ᵀ c := by
  rw [hilbertSchmidt_apply, mul_assoc]
  rfl

theorem dotProduct_blockDiagonal (K : J → Matrix ι ι ℝ) (x y : ι × J → ℝ) :
    x ⬝ᵥ blockDiagonal K *ᵥ y = ∑ j, (fun p => x (p, j)) ⬝ᵥ K j *ᵥ fun p => y (p, j) := by
  rw [dotProduct, Fintype.sum_prod_type_right]
  simp [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagonal_apply]

def tensorSquares (M : J → Matrix ι ι ℝ) : Matrix ((ι × ι) × J) ((ι × ι) × J) ℝ :=
  blockDiagonal fun j => M j ⊗ₖ M j

theorem tensorSquares_mul (M N : J → Matrix ι ι ℝ) :
    tensorSquares M * tensorSquares N = tensorSquares fun j => M j * N j := by
  simp only [tensorSquares, mul_kronecker_mul, blockDiagonal_mul]

omit [Fintype ι] [Fintype J] in
theorem transpose_tensorSquares (M : J → Matrix ι ι ℝ) :
    (tensorSquares M)ᵀ = tensorSquares fun j => (M j)ᵀ := blockDiagonal_transpose _

theorem posDef_tensorSquares {M : J → Matrix ι ι ℝ} (h : ∀ j, (M j).PosDef) :
    (tensorSquares M).PosDef := by
  refine .of_dotProduct_mulVec_pos
    ((transpose_tensorSquares M).trans (congrArg _ (funext fun j => (h j).1))) fun x hx => ?_
  obtain ⟨⟨p, j⟩, hp⟩ := Function.ne_iff.1 hx
  rw [tensorSquares, dotProduct_blockDiagonal]
  exact Finset.sum_pos' (fun j _ => ((h j).kronecker (h j)).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨j, Finset.mem_univ j, ((h j).kronecker (h j)).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p, hp⟩)⟩

variable [DecidableEq ι]

theorem isEuclidean_hilbertSchmidt (hH : H.PosDef) (hS : IsUnit S) :
    IsEuclidean (hilbertSchmidt H S) where
  symm a b := by
    rw [hilbertSchmidt_apply, hilbertSchmidt_apply, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, mul_assoc, show Hᵀ = H from hH.1]
  pos a ha := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (transpose_eq_zero.not.2 (hS.mul_left_eq_zero.not.2 ha))
    rw [hilbertSchmidt_eq_sum]
    exact Finset.sum_pos' (fun c _ => hH.posSemidef.dotProduct_mulVec_nonneg _)
      ⟨c, Finset.mem_univ c, hH.dotProduct_mulVec_pos hc⟩

theorem abs_traceForm_le (hS : Sᵀ * H * S = 1) (a : Matrix ι ι ℝ) :
    |traceForm ι a a| ≤ hilbertSchmidt H S a a := by
  have hS' : S * (Sᵀ * H) = 1 := mul_eq_one_comm.1 hS
  obtain ⟨b, hb⟩ : ∃ b, a * S = S * b := ⟨Sᵀ * H * (a * S), by rw [← mul_assoc, hS', one_mul]⟩
  have h₁ : traceForm ι a a = (b * b).trace := by
    rw [traceForm_apply, ← mul_one (a * a), ← hS', ← mul_assoc, mul_assoc a, hb, ← mul_assoc a, hb,
      trace_mul_comm, ← mul_assoc, ← mul_assoc, hS, one_mul]
  have h₂ : hilbertSchmidt H S a a = (bᵀ * (Sᵀ * H * S) * b).trace := by
    rw [hilbertSchmidt_apply, hb]
    simp only [transpose_mul, mul_assoc]
  have h (c : Matrix ι ι ℝ) : 0 ≤ (cᵀ * c).trace := (posSemidef_conjTranspose_mul_self c).trace_nonneg
  have h₃ := h (b + bᵀ)
  have h₄ := h (b - bᵀ)
  simp only [transpose_add, transpose_sub, transpose_transpose, add_mul, mul_add, sub_mul, mul_sub,
    trace_add, trace_sub, trace_transpose_mul, trace_mul_comm b bᵀ] at h₃ h₄
  rw [h₁, h₂, hS, mul_one, abs_le]
  constructor <;> linarith

theorem exists_gramDet_eq {r : ℕ} {S : Matrix (ι × J) (ι × J) ℝ} (hS : IsUnit S)
    {v : Fin r → Matrix (ι × J) (ι × J) ℝ} (hv : LinearIndependent ℝ v) :
    ∃ M : Matrix (ι × (ι × J) × J) (Fin r) ℝ, Function.Injective M.mulVec ∧ ∀ K : J → Matrix ι ι ℝ,
      gramDet (hilbertSchmidt (blockDiagonal K) S) v =
        (Mᵀ * blockDiagonal (fun j : (ι × J) × J => K j.2) * M).det := by
  let M : Matrix (ι × (ι × J) × J) (Fin r) ℝ := of fun p t => (v t * S) (p.1, p.2.2) p.2.1
  have h (K : J → Matrix ι ι ℝ) : gramMatrix (hilbertSchmidt (blockDiagonal K) S) v =
      Mᵀ * blockDiagonal (fun j : (ι × J) × J => K j.2) * M := by
    ext s t
    rw [gramMatrix_apply, hilbertSchmidt_eq_sum, Matrix.mul_assoc]
    change _ = Mᵀ s ⬝ᵥ blockDiagonal (fun j : (ι × J) × J => K j.2) *ᵥ Mᵀ t
    simp only [dotProduct_blockDiagonal]
    rw [Fintype.sum_prod_type (α₁ := ι × J)]
    rfl
  refine ⟨M, fun x y e => ?_, fun K => congrArg det (h K)⟩
  refine mulVec_injective_of_isUnit ((isEuclidean_hilbertSchmidt .one hS).posDef hv).isUnit ?_
  rw [← blockDiagonal_one, h, ← mulVec_mulVec, e, mulVec_mulVec]

end matrices

variable {g n : ℕ} {Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)}

abbrev TensorIndex (g n : ℕ) := (Fin (g + g) × Fin (g + g)) × Fin n

variable (Γ) in
def tensorRep : Γ →* Matrix (TensorIndex g n) (TensorIndex g n) ℝ where
  toFun γ := tensorSquares fun i => (γ.val i).val.map Int.cast
  map_one' := by simp [tensorSquares, ← Pi.one_def]
  map_mul' γ δ := by
    rw [tensorSquares_mul]
    exact congrArg _ (funext fun i => Matrix.map_mul (f := Int.castRingHom ℝ))

theorem tensorRep_apply (γ : Γ) :
    tensorRep Γ γ = tensorSquares fun i => (γ.val i).val.map Int.cast := rfl

variable (Γ) in
def order : Submodule ℤ (Matrix (TensorIndex g n) (TensorIndex g n) ℝ) := span ℤ (range (tensorRep Γ))

theorem exists_int_of_mem_order {a} (ha : a ∈ order Γ) :
    ∃ m : Matrix (TensorIndex g n) (TensorIndex g n) ℤ, m.map Int.cast = a := by
  refine (span_le (p := LinearMap.range (Int.castAddHom ℝ).mapMatrix.toIntLinearMap)).2
    (range_subset_iff.2 fun γ => ⟨blockDiagonal fun i => (γ.val i).val ⊗ₖ (γ.val i).val, ?_⟩) ha
  ext p q
  simp [tensorRep_apply, tensorSquares, blockDiagonal_apply]

theorem isIntegralOn_traceForm : IsIntegralOn (traceForm _) (order Γ) := fun a ha b hb => by
  obtain ⟨a, rfl⟩ := exists_int_of_mem_order ha
  obtain ⟨b, rfl⟩ := exists_int_of_mem_order hb
  exact ⟨(a * b).trace, by simp [traceForm_apply, trace, Matrix.mul_apply]⟩

theorem isIntegralLattice_order : IsIntegralLattice (order Γ) := by
  refine ⟨_, isEuclidean_hilbertSchmidt .one isUnit_one, fun a ha b hb => ?_⟩
  obtain ⟨a, rfl⟩ := exists_int_of_mem_order ha
  obtain ⟨b, rfl⟩ := exists_int_of_mem_order hb
  exact ⟨(aᵀ * b).trace, by simp [hilbertSchmidt_apply, trace, Matrix.mul_apply]⟩

theorem tensorRep_mul_mem (γ : Γ) {a} (ha : a ∈ order Γ) : tensorRep Γ γ * a ∈ order Γ :=
  (span_le (p := (order Γ).comap (AddMonoidHom.mulLeft (tensorRep Γ γ)).toIntLinearMap)).2
    (range_subset_iff.2 fun δ => subset_span ⟨γ * δ, map_mul _ _ _⟩) ha

theorem trace_inv {γ : GL (Fin (g + g)) ℤ} (h : γ.valᵀ * riemannForm ℤ g * γ.val = riemannForm ℤ g) :
    γ⁻¹.val.trace = γ.val.trace := by
  have hJ : riemannForm ℤ g * (riemannForm ℤ g)ᵀ = 1 := by
    simp [riemannForm, fromBlocks_transpose, fromBlocks_multiply]
  rw [Units.inv_eq_of_mul_eq_one_left (a := (riemannForm ℤ g)ᵀ * (γ.valᵀ * riemannForm ℤ g))
    (by rw [mul_assoc, h, mul_eq_one_comm.1 hJ]), trace_mul_comm, mul_assoc, hJ, mul_one,
    trace_transpose]

theorem traceForm_tensorRep
    (h : ∀ γ ∈ Γ, ∀ i, (γ i).valᵀ * riemannForm ℤ g * (γ i).val = riemannForm ℤ g) (γ δ : Γ) :
    traceForm _ (tensorRep Γ γ) (tensorRep Γ δ) = adjointTrace (γ.val * δ.val) := by
  rw [traceForm_apply, ← map_mul, ← Subgroup.coe_mul]
  generalize γ * δ = α
  simp only [adjointTrace, trace_inv (h _ α.2 _), tensorRep_apply, tensorSquares,
    trace_blockDiagonal, trace_kronecker]
  simp [trace]

end Discriminant

open Discriminant in
theorem discriminantBound_of :
    ThickPartConnected → HarnackInequality → HodgeFormLaws → GramSuperharmonic → DiscriminantBound := by
  intro hT hH hodge gram g n
  obtain ⟨ε, L, hε, gram⟩ := gram g (TensorIndex g n × Fin n)
  obtain ⟨C, hC⟩ := exists_stable_sublattice (Matrix (TensorIndex g n) (TensorIndex g n) ℝ) hT hH hε L
    (Fintype.card (TensorIndex g n))
  refine ⟨C, fun D Γ X _ _ V hD => ?_⟩
  obtain ⟨x₀, hx₀⟩ := (hT D Γ X V.toCovering).nonempty
  let H (x : X) := tensorSquares fun i => hodgeForm (V.period x i)
  have hpos (x : X) : (H x).PosDef := posDef_tensorSquares fun i => (hodge g _ (V.isPeriodMatrix x i)).1
  have hact (γ : Γ) (x : X) : (tensorRep Γ γ)ᵀ * H (γ • x) * tensorRep Γ γ = H x := by
    rw [tensorRep_apply, transpose_tensorSquares, tensorSquares_mul, tensorSquares_mul]
    exact congrArg _ (funext fun i => ((hodge g _ (V.isPeriodMatrix x i)).2.2 _
      (V.isPeriodMatrix _ i)).2 _ (V.symplectic γ γ.2 i) (V.isHom γ x i))
  obtain ⟨S, hS⟩ := exists_orthonormal (hpos x₀)
  have hunit : IsUnit S := .of_mul_eq_one_right _ hS
  let F : MetricFamily V.toCovering (order Γ) ε L :=
    { form x := hilbertSchmidt (H x) S
      act γ := LinearMap.mulLeft ℝ (tensorRep Γ γ)
      isIntegralLattice := isIntegralLattice_order
      isEuclidean x := isEuclidean_hilbertSchmidt (hpos x) hunit
      act_mem γ _ := tensorRep_mul_mem γ
      form_act γ x a b := by
        rw [← hact γ x]
        simp only [hilbertSchmidt_apply, LinearMap.mulLeft_apply, transpose_mul, mul_assoc]
      superharmonic r v hv z R s hs := by
        obtain ⟨M, hM, e⟩ := exists_gramDet_eq hunit hv
        simp only [H, tensorSquares, e]
        exact gram z R (fun w j => V.period (s w) j.2) r M hs.1 (fun _ _ _ => V.isPeriodMatrix _ _)
          (fun j => V.differentiableOn z R s hs j.2) hM }
  obtain ⟨v, hv, hK⟩ := hC F hD x₀ hx₀ 1 (subset_span ⟨1, map_one _⟩)
    (by rw [hilbertSchmidt_apply, one_mul, hS, trace_one])
  replace hv (γ : Γ) : tensorRep Γ γ ∈ v.subspace := mul_one (tensorRep Γ γ) ▸ hv γ
  obtain ⟨b, a, c, hb, hbD, hc⟩ := v.exists_discriminant (T := traceForm _) (F.isEuclidean x₀)
    trace_mul_comm (abs_traceForm_le hS) isIntegralOn_traceForm hK
  obtain ⟨d, hd⟩ := exists_finsupp (traceForm _) a.mem c
  refine ⟨b, hb, mod_cast hbD, d, fun γ hγ δ hδ => ?_⟩
  have := (hc _ (hv ⟨γ, hγ⟩) _ (hv ⟨δ, hδ⟩)).trans (hd _ _)
  simp only [traceForm_tensorRep V.symplectic, Finsupp.sum] at this ⊢
  exact mod_cast this

end MainClauses.AnabelianReciprocity.ProP.Index
