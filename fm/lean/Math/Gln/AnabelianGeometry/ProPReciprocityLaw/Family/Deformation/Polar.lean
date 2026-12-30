import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Blocks

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Deformation
open Finset

variable {g : ℕ} {k : Type} [Field k]

def square (θ : Level g 16 → k) (a b : Level g 16) : k := θ a * θ b

def symmetricProduct (q θ : Level g 16 → k) (a b : Level g 16) : k := q a * θ b + θ a * q b

def wedge (q θ : Level g 16 → k) (a b : Level g 16) : k := q a * θ b - θ a * q b

def hadamardSum (T T' : Level g 16 → Level g 16 → k) (b c d m : Level g 16) : k :=
  pairSum T T' ![m, m - c - d, m - b - d, m - b - c]

structure IsPolar (θ q : Level g 16 → k) (B : Level g 16 → Level g 16 → k) : Prop where
  comm : ∀ a b, B a b = B b a
  odd : ∀ a b, B a (-b) = -B a b
  identity : ∀ a b c d m, a + b + c + d = m + m →
    pairSum B (square θ) ![a, c, b, d] + pairSum B (square θ) ![b, c, a, d] +
      pairSum B (square θ) ![a, d, b, c] + pairSum B (square θ) ![b, d, a, c] =
        2 * hadamardSum (wedge q θ) (square θ) b c d m

structure IsLift (θ : Level g 16 → k) (u : Level g (2 * 16) → k) : Prop where
  even : ∀ c χ s, classPart u c χ (-s) = classPart u c χ s
  exists_ne_zero : ∀ c χ, ∃ s, classPart u c χ s ≠ 0
  block_eq : ∀ c χ s t, block (square θ) c χ s t = classPart u c χ s * classPart u c χ t

variable {θ q : Level g 16 → k} {u : Level g (2 * 16) → k} {M : Level g 16 → Level g 16 → k}

theorem exists_isLift [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (hθ : IsNull θ) (hn : IsNondegenerate θ) :
    ∃ u, IsLift θ u := by
  obtain ⟨u, hu, h⟩ := nullsLift g 16 k θ (by decide) (by decide) h2 hθ
  refine ⟨u, fun c χ s => ?_, isNondegenerate_iff.1 (hn.ascend (by decide) h),
    block_eq_mul (by decide) h⟩
  rw [classPart_neg (hn := by decide), funext hu.even]

theorem pairSum_apply (T T' : Level g 16 → Level g 16 → k) (a b c d : Level g 16) :
    pairSum T T' ![a, b, c, d] = ∑ η, T (a + shift 16 8 η) (b + shift 16 8 η) *
      T' (c + shift 16 8 η) (d + shift 16 8 η) := rfl

theorem neg_add_shift (a : Level g 16) (η : Fin g → ZMod 2) :
    -a + shift 16 8 η = -(a + shift 16 8 η) := by
  rw [neg_add, neg_shift (n := 16) (k := 8) rfl]

theorem pairSum_symmetricProduct_left : pairSum (symmetricProduct q θ) (square θ) =
    riemannSum ![q, θ, θ, θ] + riemannSum ![θ, q, θ, θ] := by
  ext a
  simp only [riemannSum_eq_pairSum, Pi.add_apply, pairSum, symmetricProduct, square, add_mul,
    sum_add_distrib]

theorem pairSum_symmetricProduct_right : pairSum (square θ) (symmetricProduct q θ) =
    riemannSum ![θ, θ, q, θ] + riemannSum ![θ, θ, θ, q] := by
  ext a
  simp only [riemannSum_eq_pairSum, Pi.add_apply, pairSum, symmetricProduct, square, mul_add,
    sum_add_distrib]

theorem symmetricProduct_comm (a b : Level g 16) :
    symmetricProduct q θ a b = symmetricProduct q θ b a := by
  unfold symmetricProduct
  ring

theorem IsLift.isHadamardPair (hu : IsLift θ u) (h2 : (2 : k) ≠ 0)
    (h : ∀ c χ s t t', block M c χ s t * classPart u c χ t' = block M c χ s t' * classPart u c χ t) :
    IsHadamardPair (pairSum M (square θ)) (pairSum (square θ) M) := by
  have H := isHadamardPair_iff_block (ι := Unit) h2.isUnit (fun _ => M) (fun _ => square θ)
    (fun _ => square θ) fun _ => M
  simp only [Fintype.sum_unique, hu.block_eq, hu.even] at H
  refine H.2 fun c χ s t s' t' => ?_
  have := h c χ s t (-t')
  rw [hu.even] at this
  linear_combination classPart u c χ s' * this

theorem IsLift.exists_block_eq (hu : IsLift θ u) (h2 : (2 : k) ≠ 0) (hθ : ∀ a, θ (-a) = θ a)
    (hq : IsDeformation θ q) : ∃ w, ∀ c χ s t, block (symmetricProduct q θ) c χ s t =
      classPart w c χ s * classPart u c χ t + classPart w c χ t * classPart u c χ s := by
  have H := hq.2
  rw [add_assoc (_ + _), ← pairSum_symmetricProduct_left, ← pairSum_symmetricProduct_right] at H
  set P := symmetricProduct q θ with hP
  have hneg (c χ s t) : block P c χ s (-t) = block P c χ s t := by
    rw [block_neg_right, funext₂ fun a b => symmetricProduct_comm b a]
  have hswap (c χ s t) : block P c χ t s = block P c χ s t := by
    rw [block_swap (hn := by decide)]
    congr 1
    simp only [funext_iff, hP, symmetricProduct, hθ, hq.1, implies_true]
  have key := isHadamardPair_iff_block h2.isUnit ![P, square θ] ![square θ, P] ![P, square θ]
    ![square θ, P]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hu.block_eq, hu.even,
    hneg] at key
  choose r hr using hu.exists_ne_zero
  obtain ⟨w, hw⟩ := exists_classPart_eq h2.isUnit (n := 2 * 16)
    (f := fun c χ s => block P c χ s (r c χ) / classPart u c χ (r c χ) -
      block P c χ (r c χ) (r c χ) * classPart u c χ s / (2 * classPart u c χ (r c χ) ^ 2))
    (by decide)
    (fun c χ s hs => by
      have : classPart u c χ s = 0 := ite_eq_right hs
      rw [block_eq_zero (h := fun h => hs h.1), this]
      ring)
    (fun c χ η s => by
      rw [classPart_add_shift (hn := by decide), show 2 * 16 / 2 = 16 from rfl,
        block_add_shift (hn := by decide)]
      ring)
  refine ⟨w, fun c χ s t => ?_⟩
  have h := key.1 H c χ s t (r c χ) (r c χ)
  rw [hswap c χ t (r c χ)] at h
  have := hr c χ
  simp only [hw]
  field_simp
  linear_combination 2 * h

theorem IsLift.exists_parallelogram (hu : IsLift θ u) (h2 : (2 : k) ≠ 0) (hθ : ∀ a, θ (-a) = θ a)
    (hq : IsDeformation θ q) : ∃ M : Level g 16 → Level g 16 → k, (∀ a b, M a b = M b a) ∧
      (∀ a b, M a b + M a (-b) = symmetricProduct q θ a b) ∧
      IsHadamardPair (pairSum M (square θ)) (pairSum (square θ) M) := by
  obtain ⟨w, hw⟩ := hu.exists_block_eq h2 hθ hq
  choose l hl using toLevel_surjective (g := g) 16
  obtain ⟨M, hM⟩ : ∃ M : Level g 16 → Level g 16 → k,
      ∀ c χ s t, block M c χ s t = classPart w c χ s * classPart u c χ t :=
    ⟨fun a b => productSum 16 w u (l a) (l b),
      block_eq_mul (by decide) fun a b => productSum_congr (hl _) (hl _)⟩
  have hcomm : M = fun a b => M b a := eq_of_block_eq h2.isUnit <| by
    ext c χ s t
    rw [← block_neg_right (T := M), hM, hM, hu.even]
  have hsum : M + (fun a b => M a (-b)) = symmetricProduct q θ := eq_of_block_eq h2.isUnit <| by
    ext c χ s t
    rw [block_add, ← block_swap (T := M) (hn := by decide), hM, hM, hw]
  exact ⟨M, congrFun₂ hcomm, congrFun₂ hsum, hu.isHadamardPair h2 fun c χ s t t' => by
    rw [hM, hM, mul_right_comm]⟩

theorem parallelogram_hadamard (hθ : ∀ a, θ (-a) = θ a)
    (hsum : ∀ a b, M a b + M a (-b) = symmetricProduct q θ a b)
    (hM : IsHadamardPair (pairSum M (square θ)) (pairSum (square θ) M))
    (a b c d m x y z : Level g 16) (h : a + b + c + d = m + m) (hx : x = m - c - d)
    (hy : y = m - b - d) (hz : z = m - b - c) :
    pairSum M (square θ) ![a, b, c, d] + pairSum M (square θ) ![c, d, a, b] =
      pairSum (symmetricProduct q θ) (square θ) ![m, x, y, z] := by
  have key (a b c d : Level g 16) (h : a + b + c + d = m + m) :
      pairSum M (square θ) ![a, b, -c, d] =
        pairSum (square θ) M ![m - c - a, m - c - b, m - c - -c, m - c - d] :=
    hM ![a, b, -c, d] (m - c) <| by
      rw [Fin.sum_univ_four]
      change a + b + -c + d = _
      linear_combination h
  have h₁ := key a b c d h
  have h₂ := key c d a b (by linear_combination h)
  rw [show m - c - a = -y by linear_combination hy - h, show m - c - b = z by linear_combination -hz,
    ← hx] at h₁
  rw [show m - a - c = -y by linear_combination hy - h,
    show m - a - d = -z by linear_combination hz - h,
    show m - a - b = -x by linear_combination hx - h] at h₂
  simp only [pairSum_apply, square, neg_add_shift, hθ, sub_neg_eq_add, sub_add_cancel] at h₁ h₂ ⊢
  rw [h₁, h₂, ← sum_add_distrib]
  exact sum_congr rfl fun η _ => by rw [← hsum]; ring

theorem IsLift.exists_isPolar (hu : IsLift θ u) (h2 : (2 : k) ≠ 0) (hθ : ∀ a, θ (-a) = θ a)
    (hq : IsDeformation θ q) : ∃ B, IsPolar θ q B := by
  obtain ⟨M, hcomm, hsum, hM⟩ := hu.exists_parallelogram h2 hθ hq
  refine ⟨fun a b => M a b - M a (-b), fun a b => ?_, fun a b => by simp, fun a b c d m h => ?_⟩
  · linear_combination 2 * hcomm a b - hsum a b + hsum b a -
      symmetricProduct_comm (q := q) (θ := θ) a b
  have key := parallelogram_hadamard hθ hsum hM
  have h₁ := key a c b d m (m - b - d) (m - c - d) (m - b - c) (by linear_combination h) rfl rfl
    (by ring)
  have h₂ := key a d b c m (m - b - c) (m - c - d) (m - b - d) (by linear_combination h) rfl
    (by ring) (by ring)
  have h₃ := key a (-c) b (-d) (m - c - d) (m - b - c) m (m - b - d) (by linear_combination h)
    (by ring) (by ring) (by ring)
  have h₄ := key a (-d) b (-c) (m - c - d) (m - b - d) m (m - b - c) (by linear_combination h)
    (by ring) (by ring) (by ring)
  linear_combination (norm := skip) h₁ + h₂ - h₃ - h₄
  simp only [hadamardSum, pairSum_apply, square, symmetricProduct, wedge, neg_add_shift, hθ, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_eq_zero fun η _ => by ring

variable (θ) in
def polarPairs : Submodule k ((Level g 16 → k) × (Level g 16 → Level g 16 → k)) where
  carrier := {x | IsPolar θ x.1 x.2}
  zero_mem' := ⟨by simp, by simp, by simp [hadamardSum, pairSum, wedge]⟩
  add_mem' {x y} hx hy := by
    refine ⟨fun a b => congrArg₂ (· + ·) (hx.comm a b) (hy.comm a b),
      fun a b => by simp [hx.odd, hy.odd, add_comm], fun a b c d m h => ?_⟩
    linear_combination (norm := skip) hx.identity a b c d m h + hy.identity a b c d m h
    simp only [hadamardSum, pairSum_apply, wedge, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_eq_zero fun η _ => by ring
  smul_mem' r x hx := by
    refine ⟨fun a b => congrArg (r * ·) (hx.comm a b), fun a b => by simp [hx.odd],
      fun a b c d m h => ?_⟩
    linear_combination (norm := skip) r * hx.identity a b c d m h
    simp only [hadamardSum, pairSum_apply, wedge, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_eq_zero fun η _ => by ring

end MainClauses.AnabelianReciprocity.ProP.Family.Deformation
