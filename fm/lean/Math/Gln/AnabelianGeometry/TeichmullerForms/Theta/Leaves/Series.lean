import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Lattices
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Gaussian

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
open Holomorphic Matrix MeasureTheory Siegel Siegel.Theta
open scoped Kronecker NNReal

variable {m : Type} [Fintype m] {τ τ' : Matrix m m ℂ}

def halfForm (τ : Matrix m m ℂ) (a : m → ℝ) : ℂ := ∑ i, ∑ j, a i * (τ i j * a j) / 2

def term (τ : Matrix m m ℂ) (x : m ⊕ m → ℝ) (v : m → ℝ) : ℂ :=
  e (halfForm τ (fun i => v i - x (.inr i)) + (∑ i, (v i - x (.inr i) / 2) * x (.inl i) : ℝ))

theorem realTheta_eq_tsum_term (τ : Matrix m m ℂ) (x : m ⊕ m → ℝ) : realTheta τ x = ∑' k : m → ℤ, term τ x (k ·) := by
  refine tsum_congr fun k => congrArg e (congrArg₂ (· + ·) ?_ ?_)
  · simp [halfForm, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  · push_cast
    exact Finset.sum_congr rfl fun i _ => by ring

theorem hasSum_term (hτ : τ ∈ upperHalfSpace m) (x : m ⊕ m → ℝ) : HasSum (fun k : m → ℤ => term τ x (k ·)) (realTheta τ x) := by
  classical
  rw [realTheta_eq_tsum_term]
  refine (Summable.of_norm ((summable_gaussian hτ fun i => -x (.inr i)).congr fun k => ?_)).hasSum
  rw [term, e_add, norm_mul, norm_e_ofReal]
  simp [halfForm, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div, sub_eq_add_neg]

theorem constant_term_eq_zero {c : (m → ℤ) → ℂ} (h : ∀ b : m → ℝ, HasSum (fun k => c k * e (∑ i, k i * b i : ℝ)) 0) :
    c 0 = 0 := by
  let μ : Measure (m → ℝ) := .pi fun _ => volume.restrict (.Ioc 0 1)
  have h1 (k : ℤ) : ∫ t : ℝ in .Ioc 0 1, e (k * t) = if k = 0 then 1 else 0 := by
    split_ifs with hk
    · simp [hk]
    simp only [← intervalIntegral.integral_of_le zero_le_one, e, ← mul_assoc]
    rw [integral_exp_mul_complex (by simp [hk])]
    simp [← e.eq_1]
  have := hasSum_integral_of_dominated_convergence (μ := μ) (fun k _ => ‖c k‖)
    (F := fun k b => c k * e (∑ i, k i * b i : ℝ)) (fun k => Continuous.aestronglyMeasurable (by fun_prop))
    (fun k => .of_forall fun b => by rw [norm_mul, norm_e_ofReal, mul_one])
    (.of_forall fun _ => by simpa using (h 0).summable.norm) (integrable_const _) (.of_forall h)
  have h2 (k : m → ℤ) : ∫ b, e (∑ i, k i * b i : ℝ) ∂μ = if k = 0 then 1 else 0 := by
    push_cast [Half.e_finset_sum]
    rw [integral_fintype_prod_eq_prod fun i (t : ℝ) => e (k i * t)]
    simp [h1, Fintype.prod_boole, funext_iff]
  simp only [integral_const_mul, h2] at this
  simpa using this.tsum_eq

open MvPolynomial in
theorem exists_injOn_halfForm (s : Finset (upperHalfSpace m)) : ∃ a, Set.InjOn (fun τ : upperHalfSpace m => halfForm τ.1 a) s := by
  classical
  let P (τ : upperHalfSpace m) : MvPolynomial m ℂ := ∑ i, ∑ j, X i * (C (τ.1 i j) * X j)
  have hP : P.Injective := fun τ τ' h => Subtype.ext <| Matrix.ext fun i j => by
    have h1 (i) : τ.1 i i = τ'.1 i i := by simpa [P, Pi.single_apply] using congrArg (eval (Pi.single i 1)) h
    have := congrArg (eval (Pi.single i 1 + Pi.single j 1)) h
    simp [P, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib] at this
    linear_combination (this - h1 i - h1 j - τ.2.1.apply i j + τ'.2.1.apply i j) / 2
  by_contra! h
  have : ∏ t ∈ s.offDiag, (P t.1 - P t.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 (hP.ne (Finset.mem_offDiag.1 ht).2.2)
  refine this (funext_set _ (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun z hz => ?_)
  choose a ha using fun i => hz i trivial
  simp only [Set.InjOn, not_forall] at h
  obtain ⟨τ, hτ, τ', hτ', e, hne⟩ := h a
  rw [map_prod, map_zero]
  refine Finset.prod_eq_zero (i := (τ, τ')) (Finset.mem_offDiag.2 ⟨hτ, hτ', hne⟩) ?_
  simpa [halfForm, ← Finset.sum_div, P, sub_eq_zero, ha] using e

theorem linearIndependent_e : LinearIndependent ℂ fun (z : ℂ) (t : Multiplicative ℝ≥0) => e ((t.toAdd : ℝ) * z) := by
  refine (linearIndependent_monoidHom (Multiplicative ℝ≥0) ℂ).comp
    (fun z => ⟨⟨fun t => e ((t.toAdd : ℝ) * z), by simp⟩, by simp [add_mul, e_add]⟩) fun z w h => ?_
  by_contra hne
  have (t : ℝ≥0) : ∃ k : ℤ, (t : ℝ) * (z - w) = k := by
    rw [← e_eq_one_iff, ← mul_eq_right₀ (e_ne_zero ((t : ℝ) * w)), ← e_add, ← mul_add, sub_add_cancel]
    exact DFunLike.congr_fun h (.ofAdd t)
  obtain ⟨k, hk⟩ := this (2⁻¹ * ‖z - w‖₊⁻¹)
  have : 2⁻¹ = |(k : ℝ)| := by simpa [sub_eq_zero, hne] using congrArg norm hk
  have : 2 * |k| = 1 := Int.cast_injective (α := ℝ) (by simp [← this])
  omega

theorem linearIndepOn_realTheta : LinearIndepOn ℂ realTheta (upperHalfSpace m) := by
  refine linearIndependent_iff'.2 fun s c h => ?_
  have key (a : m → ℝ) : ∑ τ ∈ s, c τ * e (halfForm τ.1 a) = 0 := by
    refine .trans (by simp) (constant_term_eq_zero
      (c := fun k : m → ℤ => ∑ τ ∈ s, c τ * e (halfForm τ.1 fun i => k i + a i)) fun b => ?_)
    have := hasSum_sum (s := s) fun τ _ => (hasSum_term τ.2 (Sum.elim b (-a))).mul_left (c τ)
    rw [show ∑ τ ∈ s, c τ * realTheta τ.1 (Sum.elim b (-a)) = 0 by simpa using congrFun h _] at this
    rw [← hasSum_mul_right_iff (e_ne_zero (∑ i, a i / 2 * b i : ℝ))]
    simpa [term, neg_div, add_mul, Finset.sum_add_distrib, e_add, Finset.sum_mul, mul_assoc] using this
  obtain ⟨a, ha⟩ := exists_injOn_halfForm s
  refine linearIndepOn_finset_iff.1 ((linearIndependent_e.linearIndepOn _).comp_of_image ha) c (funext fun t => ?_)
  have (τ : Matrix m m ℂ) (u : ℝ) : halfForm τ (fun i => u * a i) = (u ^ 2 : ℝ) * halfForm τ a := by
    push_cast [halfForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simpa [this, -Complex.ofReal_pow] using key fun i => √t.toAdd * a i

def signedPerm (σ : Equiv.Perm m) (ε : m → ℤˣ) (τ : Matrix m m ℂ) : Matrix m m ℂ :=
  of fun i j => (ε i : ℤ) * τ (σ i) (σ j) * (ε j : ℤ)

theorem signedPerm_mem (σ : Equiv.Perm m) (ε : m → ℤˣ) (hτ : τ ∈ upperHalfSpace m) : signedPerm σ ε τ ∈ upperHalfSpace m := by
  classical
  refine ⟨.ext fun i j => by simp only [signedPerm, of_apply, hτ.1.apply (σ i)]; ring, ?_⟩
  convert (hτ.2.submatrix σ.injective).conjTranspose_mul_mul_same (B := diagonal fun i => ((ε i : ℤ) : ℝ))
    fun x y h => funext fun i => by simpa [mulVec_diagonal] using congrFun h i
  ext i j
  simp [signedPerm]

theorem realTheta_signedPerm (σ : Equiv.Perm m) (ε : m → ℤˣ) (τ : Matrix m m ℂ) (x : m ⊕ m → ℝ) :
    realTheta (signedPerm σ ε τ) (Sum.elim (fun i => (ε i : ℤ) * x (.inl (σ i))) fun i => (ε i : ℤ) * x (.inr (σ i))) =
      realTheta τ x := by
  rw [realTheta_eq_tsum_term, realTheta_eq_tsum_term,
    ← ((σ.symm.arrowCongr (.refl ℤ)).trans (.piCongrRight fun i => (ε i).mulLeft)).tsum_eq]
  refine tsum_congr fun k => congrArg e (congrArg₂ (· + ·) ?_ (congrArg _ ?_))
  · refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => ?_
    obtain hi | hi := Int.units_eq_one_or (ε i) <;> obtain hj | hj := Int.units_eq_one_or (ε j) <;>
      simp [signedPerm, hi, hj] <;> ring
  · refine Fintype.sum_equiv σ _ _ fun i => ?_
    obtain hi | hi := Int.units_eq_one_or (ε i) <;> simp [hi]
    ring

section copies
variable {d r : Type} [Fintype d] [Fintype r] [DecidableEq r]

def IsSymmetric (f : (d × r ⊕ d × r → ℝ) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm r) (ε : r → ℤˣ) x, f (glue fun l => ((ε l : ℤ) : ℝ) • x (σ l)) = f (glue x)

theorem IsSymmetric.comp [DecidableEq d] {f : (d × r ⊕ d × r → ℝ) → ℂ} (h : IsSymmetric f) (β : symplecticGroup d ℚ) :
    IsSymmetric (f ∘ ratAct (diagonalHom r β)) := fun σ ε x => by
  simpa only [Function.comp_apply, ratAct_glue, map_smul] using h σ ε fun l => ratAct β (x l)

theorem isSymmetric_realTheta (τ : Matrix d d ℂ) : IsSymmetric (realTheta (τ ⊗ₖ (1 : Matrix r r ℂ))) := by
  intro σ ε x
  rw [← realTheta_signedPerm (.prodCongr (.refl d) σ) (ε ·.2) _ (glue x)]
  refine congrArg₂ _ (Matrix.ext fun ⟨i, k⟩ ⟨j, l⟩ => ?_) rfl
  obtain rfl | h := eq_or_ne k l
  · obtain h | h := Int.units_eq_one_or (ε k) <;> simp [signedPerm, h, Prod.map]
  · simp [signedPerm, h]

theorem IsSymmetric.exists_eq_kronecker {τ : Matrix (d × r) (d × r) ℂ} (h : IsSymmetric (realTheta τ))
    (hτ : τ ∈ upperHalfSpace _) (o : r) : ∃ τ₀ ∈ upperHalfSpace d, τ = τ₀ ⊗ₖ 1 := by
  have key (σ : Equiv.Perm r) (ε : r → ℤˣ) : signedPerm (.prodCongr (.refl d) σ) (ε ·.2) τ = τ := by
    refine linearIndepOn_realTheta.injOn (signedPerm_mem _ _ hτ) hτ (funext (glue_surjective.forall.2 fun y => ?_))
    obtain ⟨x, rfl⟩ : ∃ x : r → d ⊕ d → ℝ, y = fun l => ((ε l : ℤ) : ℝ) • x (σ l) :=
      ⟨fun l => ((ε (σ.symm l) : ℤ) : ℝ)⁻¹ • y (σ.symm l), by simp⟩
    rw [h, ← realTheta_signedPerm (.prodCongr (.refl d) σ) (ε ·.2) τ (glue x)]
    rfl
  refine ⟨τ.submatrix (·, o) (·, o), ⟨hτ.1.submatrix _, hτ.2.submatrix (Prod.mk_left_injective o)⟩, ?_⟩
  ext ⟨i, k⟩ ⟨j, l⟩
  obtain rfl | hne := eq_or_ne k l
  · simpa [signedPerm] using congrFun₂ (key (.swap o k) 1) (i, o) (j, o)
  · simpa [signedPerm, hne, CharZero.neg_eq_self_iff] using congrFun₂ (key 1 (Pi.mulSingle l (-1))) (i, k) (j, l)

end copies

def HasAdditionFormula {X : Type} [AddCommGroup X] (f g : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A B : I → X → ℂ), ∀ x y, f (x + y) * g (x - y) = ∑ i, A i x * B i y

theorem term_add_mul_term_sub (τ : Matrix m m ℂ) (x y : m ⊕ m → ℝ) (v w : m → ℝ) :
    term τ (x + y) (v + w) * term τ (x - y) (v - w) = term τ x v ^ 2 * term τ y w ^ 2 := by
  simp only [term, sq, ← e_add]
  congr 1
  have (a b c d : ℂ) (a' b' c' d' : ℝ) (h : a + b = c + c + d + d) (h' : a' + b' = c' + c' + d' + d') :
      a + a' + (b + b') = c + c' + (c + c') + (d + d' + (d + d')) := by
    linear_combination (norm := (push_cast; ring)) h + congrArg Complex.ofReal h'
  apply this <;> simp only [halfForm, ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem hasAdditionFormula_realTheta (hτ : τ ∈ upperHalfSpace m) : HasAdditionFormula (realTheta τ) (realTheta τ) := by
  classical
  let t (ε : m → Fin 2) (x : m ⊕ m → ℝ) (k : m → ℤ) := term τ x (fun i => k i + (ε i : ℕ) / 2) ^ 2
  refine ⟨m → Fin 2, inferInstance, fun ε x => ∑' k, t ε x k, fun ε x => ∑' k, t ε x k, fun x y => ?_⟩
  let σ : (m → Fin 2) × (m → ℤ) × (m → ℤ) ≃ (m → ℤ) × (m → ℤ) :=
    { toFun q := (fun i => q.2.1 i + q.2.2 i + (q.1 i : ℕ), fun i => q.2.1 i - q.2.2 i)
      invFun q := (fun i => ⟨((q.1 i + q.2 i) % 2).toNat, by omega⟩, fun i => (q.1 i + q.2 i) / 2,
        fun i => (q.1 i - q.2 i) / 2)
      left_inv q := by ext <;> dsimp only <;> omega
      right_inv q := by ext <;> dsimp only <;> omega }
  have h0 := Half.hasSum_mul (hasSum_term hτ (x + y)) (hasSum_term hτ (x - y))
  rw [← σ.hasSum_iff] at h0
  have h := h0.congr_fun (g := fun q => t q.1 x q.2.1 * t q.1 y q.2.2) fun q => by
    simp only [t, ← term_add_mul_term_sub, Function.comp_apply]
    congr 2 <;> ext i <;> simp [σ]
    ring
  rw [← h.tsum_eq, h.summable.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [(h.summable.prod_factor ε).tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]

theorem hasAdditionFormula_of_mem (hτ : τ ∈ upperHalfSpace m) {f : (m ⊕ m → ℝ) → ℂ} (hf : f ∈ thetaSpan τ) :
    HasAdditionFormula f f := by
  classical
  obtain ⟨I, _, A, B, h⟩ := hasAdditionFormula_realTheta hτ
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 hf
  have (k : _) : ∃ a, weylReal a (realTheta τ) = g k := let ⟨_, h⟩ := (g k).2; ⟨_, h⟩
  choose a ha using this
  refine ⟨Fin n × Fin n × I, inferInstance,
    fun (k, l, i) x => c k * e (-pairing x (a k) / 2 : ℝ) * e (-pairing x (a l) / 2 : ℝ) * A i (x + (2⁻¹ : ℝ) • (a k + a l)),
    fun (k, l, i) y => c l * e (-pairing y (a k) / 2 : ℝ) * e (pairing y (a l) / 2 : ℝ) * B i (y + (2⁻¹ : ℝ) • (a k - a l)),
    fun x y => ?_⟩
  simp only [Finset.sum_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_mul_mul_comm _ (A _ _), ← Finset.mul_sum, ← h]
  rw [show x + (2⁻¹ : ℝ) • (a k + a l) + (y + (2⁻¹ : ℝ) • (a k - a l)) = x + y + a k by module,
    show x + (2⁻¹ : ℝ) • (a k + a l) - (y + (2⁻¹ : ℝ) • (a k - a l)) = x - y + a l by module]
  simp only [← ha, Pi.smul_apply, smul_eq_mul, weylReal, pairing_add_left, pairing_sub_left, neg_add, neg_sub',
    sub_neg_eq_add, add_div, Complex.ofReal_add, e_add]
  ring

end MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
