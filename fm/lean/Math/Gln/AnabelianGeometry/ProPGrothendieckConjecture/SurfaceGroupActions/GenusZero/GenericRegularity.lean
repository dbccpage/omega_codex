import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw dw_generator freeAlgebraDerivation_mul freeAlgebraDerivation_one)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {F : Type} [Field F] (B : Type) [Ring B] [Algebra F B]
def polynomialFunctionAlgebra₂ : Subalgebra F (F → B) := (AlgHom.pi fun t => eval₂AlgHom (.id F B) (algebraMap F B t) fun a => (Algebra.commutes t a).symm).range
variable {B}
theorem const_mem_polynomialFunctions (a : B) : (fun _ : F => a) ∈ polynomialFunctionAlgebra₂ B := ⟨C a, funext fun _ => eval₂_C _ _⟩
theorem smul_mem_polynomialFunctions {f : F → B} (h : f ∈ polynomialFunctionAlgebra₂ B) : (fun t => t • f t) ∈ polynomialFunctionAlgebra₂ B := by
  have : (fun t : F => algebraMap F B t) ∈ polynomialFunctionAlgebra₂ B := ⟨X, funext fun _ => eval₂_X _ _⟩
  simp only [Algebra.smul_def]; exact mul_mem this h
theorem exists_eq_smul_of_polynomialFunction_zero {f : F → B} (h : f ∈ polynomialFunctionAlgebra₂ B) (h0 : f 0 = 0) : ∃ g ∈ polynomialFunctionAlgebra₂ B, ∀ t, f t = t • g t := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨_, ⟨P.divX, rfl⟩, fun t => ?_⟩
  have : P.coeff 0 = 0 := by simpa using h0
  conv_lhs => rw [← P.divX_mul_X_add, this, C_0, add_zero]
  rw [map_mul, Algebra.smul_def, Algebra.commutes]
  exact congrArg _ (eval₂_X _ _)
theorem exists_polynomial_eval_eq_linear {f : F → B} (h : f ∈ polynomialFunctionAlgebra₂ B) (l : B →ₗ[F] F) : ∃ q : F[X], ∀ t, q.eval t = l (f t) := by
  obtain ⟨P, rfl⟩ := h
  induction P using Polynomial.induction_on' with
  | add p q hp hq => obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; exact ⟨a + b, fun t => by simp [ha, hb]⟩
  | monomial m a => exact ⟨monomial m (l a), fun t => .trans (by simp [← map_pow, ← Algebra.commutes, ← Algebra.smul_def, mul_comm]) (congrArg l (eval₂_monomial _ _)).symm⟩
theorem lift_mem_polynomialFunctionAlgebra {I : Type} {y : F → I → B} (h : ∀ c, (y · c) ∈ polynomialFunctionAlgebra₂ B) (a) : (fun t => FreeAlgebra.lift F (y t) a) ∈ polynomialFunctionAlgebra₂ B := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa using const_mem_polynomialFunctions _
  | grade1 c => simpa using h c
  | mul a b ha hb => simp only [map_mul]; exact mul_mem ha hb
  | add a b ha hb => simp only [map_add]; exact add_mem ha hb
theorem exists_natCast_ne_zero_eval_ne_zero [CharZero F] {d : F[X]} (h : d ≠ 0) : ∃ m : ℕ, (m : F) ≠ 0 ∧ d.eval (m : F) ≠ 0 := by
  by_contra! H
  refine mul_ne_zero X_ne_zero h (eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_))
  rintro _ ⟨m, rfl⟩
  simpa [or_iff_not_imp_left] using H m
theorem polynomial_eq_zero_of_eval_eq_zero_off_zero [CharZero F] {d : F[X]} (h : ∀ t ≠ 0, d.eval t = 0) : d = 0 := by
  by_contra H
  obtain ⟨m, a, b⟩ := exists_natCast_ne_zero_eval_ne_zero H
  exact b (h _ a)
theorem generic_common_zero_mem_submodule [CharZero F] (hX : ExactnessIsOpenCondition) {V T : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] (W : Submodule F V) (G : F → T → V →ₗ[F] F) (hq : ∀ t x, ∃ q : F[X], ∀ τ, q.eval τ = G τ t x)
    (hW : ∀ τ ≠ 0, ∀ t, ∀ x ∈ W, G τ t x = 0) (h0 : ∀ x, (∀ t, G 0 t x = 0) → x ∈ W) : ∃ d : F[X], d ≠ 0 ∧ ∀ τ, d.eval τ ≠ 0 → ∀ x, (∀ t, G τ t x = 0) → x ∈ W := by
  choose q hq using hq
  let b := Module.finBasis F V
  have e : ∀ τ t x, (evalRingHom τ ∘ fun j => q t (b j)) ⬝ᵥ b.equivFun x = G τ t x := fun τ t x => by
    conv_rhs => rw [← b.sum_equivFun x, map_sum]
    simp [dotProduct, hq, mul_comm]
  have e' : ∀ τ, (fun s : W => evalRingHom τ ∘ fun j => C (b.equivFun s j)) = fun s : W => b.equivFun s := fun τ => by ext; simp
  obtain ⟨h1, h2⟩ := hX F[X] _ W T (fun s j => C (b.equivFun s j)) (fun t j => q t (b j)) fun s t => polynomial_eq_zero_of_eval_eq_zero_off_zero fun τ h => by
    rw [← hW τ h t _ s.2, ← e]; simp [dotProduct, eval_finsetSum]
  obtain ⟨d, hd, H⟩ := h2 (h1 F (evalRingHom 0) fun x hx => ⟨1, one_ne_zero, by
    obtain ⟨x, rfl⟩ := b.equivFun.surjective x
    rw [e', one_smul]
    exact Submodule.subset_span ⟨⟨x, h0 x fun t => by rw [← e]; exact hx t⟩, rfl⟩⟩)
  refine ⟨d, hd, fun τ h x hx => ?_⟩
  obtain ⟨s, hs, m⟩ := H F (evalRingHom τ) h (b.equivFun x) fun t => by rw [← hx t, ← e]
  rw [e'] at m
  have := (Submodule.span_le (p := W.map b.equivFun.toLinearMap)).2 (by rintro _ ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩) m
  simpa [Submodule.smul_mem_iff _ hs] using this
variable {k : ℕ} (o : Fin k)
theorem map_dw_eq_zero_of_map_eq_zero (f : FreeAlgebra F (Fin k) →ₐ[F] B) {δ} (h : ∀ d, f (δ d) = 0) (a) : f (dw δ a) = 0 := by
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [Algebra.algebraMap_eq_smul_one, map_smul, freeAlgebraDerivation_one]; simp
  | grade1 c => rw [dw_generator, h]
  | mul a b ha hb => simp [freeAlgebraDerivation_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]
theorem map_word_mul_eq_neg_lie (f : FreeAlgebra F (Fin k) →ₐ[F] B) (h : f (.ι F o) = 0) {v w} (hv : ∀ c ≠ o, f (sz1 o v c) = 0) (hw : ∀ c ≠ o, f (sz1 o w c) = 0) (c) :
    f (sz1 o (v * w) c) = -⁅f (sz1 o v c), f (sz1 o w c)⁆ := by
  have : ∀ v, (∀ c ≠ o, f (sz1 o v c) = 0) → ∀ d, f (sz1 o v d * .ι F d - .ι F d * sz1 o v d) = 0 := fun v hv d => by
    by_cases e : d = o <;> simp [*]
  show f (_ - _ - _) = _
  simp [map_dw_eq_zero_of_map_eq_zero f (this v hv), map_dw_eq_zero_of_map_eq_zero f (this w hw), Ring.lie_def]
theorem map_word_eq_zero_of_ne (f : FreeAlgebra F (Fin k) →ₐ[F] B) (h : f (.ι F o) = 0) (v) : ∀ c ≠ o, f (sz1 o v c) = 0 := by
  induction v using FreeMagma.recOnMul with
  | ih1 a => intro c hc; unfold sz1; split_ifs <;> simp [*]
  | ih2 v w hv hw => intro c hc; rw [map_word_mul_eq_neg_lie o f h hv hw, hv c hc]; simp
theorem trace_word_mul_eq_zero_of_vanishing {v w} (c) (H : ∀ u, u = v ∨ u = w → ∀ l : FreeAlgebra F (Fin k) →ₗ[F] F, (∀ a b, l (a * b) = l (b * a)) → (∀ d, l (.ι F d) = 0) → l (sz1 o u c) = 0)
    (l : FreeAlgebra F (Fin k) →ₗ[F] F) (h : ∀ a b, l (a * b) = l (b * a)) : l (sz1 o (v * w) c) = 0 := by
  have : ∀ u, u = v ∨ u = w → ∀ z : Fin k → _, l (dw (fun d => z d * .ι F d - .ι F d * z d) (sz1 o u c)) = 0 := fun u hu z =>
    H u hu (l ∘ₗ dw _) (fun a b => by simp [freeAlgebraDerivation_mul, h a, h b, add_comm]) fun d => by simp [dw_generator, h (z d)]
  show l (_ - _ - _) = _
  simp [this, h (sz1 o v c)]
theorem trace_word_mul_eq_zero (v w c) (l : FreeAlgebra F (Fin k) →ₗ[F] F) (h : ∀ a b, l (a * b) = l (b * a)) : l (sz1 o (v * w) c) = 0 := by
  refine trace_word_mul_eq_zero_of_vanishing o c (fun u _ => ?_) l h
  clear * -
  induction u using FreeMagma.recOnMul with
  | ih1 a => intro l _ h; unfold sz1; split_ifs <;> simp [*]
  | ih2 v w hv hw => exact fun l h _ => trace_word_mul_eq_zero_of_vanishing o c (by rintro _ (rfl | rfl) <;> assumption) l h
variable {n : Type} [Fintype n] [DecidableEq n]
def tupleTraceForm : LinearMap.BilinForm F (Fin k → Matrix n n F) := LinearMap.mk₂ F (fun x u => ∑ c, (x c * u c).trace)
  (by simp [add_mul, Finset.sum_add_distrib]) (by simp [Finset.mul_sum]) (by simp [mul_add, Finset.sum_add_distrib]) (by simp [Finset.mul_sum])
theorem tupleTraceForm_apply (x u : Fin k → Matrix n n F) : tupleTraceForm x u = ∑ c, (x c * u c).trace := rfl
theorem tupleTraceForm_comm (x u : Fin k → Matrix n n F) : tupleTraceForm x u = tupleTraceForm u x := by simp only [tupleTraceForm_apply, trace_mul_comm (x _)]
theorem tupleTraceForm_nondegenerate {u : Fin k → Matrix n n F} (h : ∀ x, tupleTraceForm x u = 0) : u = 0 := by
  ext c i j
  simpa [tupleTraceForm_apply, Pi.single_apply, apply_ite trace, trace_single_mul] using h (Pi.single c (single j i 1))
theorem mem_of_tupleTraceForm_orthogonal_orthogonal (W : Submodule F (Fin k → Matrix n n F)) (x) (h : ∀ η, (∀ w ∈ W, tupleTraceForm w η = 0) → tupleTraceForm η x = 0) : x ∈ W := by
  rw [← LinearMap.BilinForm.orthogonal_orthogonal (B := tupleTraceForm) ⟨fun u h => tupleTraceForm_nondegenerate fun x => by rw [tupleTraceForm_comm, h], fun u h => tupleTraceForm_nondegenerate h⟩ (fun x y h => by rw [tupleTraceForm_comm, h]) W]
  exact h
theorem tupleTraceForm_lie_eq_neg (z Y u : Fin k → Matrix n n F) : tupleTraceForm (fun c => ⁅z c, Y c⁆) u = -tupleTraceForm z fun c => ⁅u c, Y c⁆ := by
  simp [tupleTraceForm_apply, Ring.lie_def, sub_mul, mul_sub, mul_assoc, trace_mul_comm (Y _)]
theorem tupleTraceForm_lie_eq_zero (Z : Matrix n n F) {Y u : Fin k → Matrix n n F} (h : ∑ c, ⁅u c, Y c⁆ = 0) : tupleTraceForm (fun c => ⁅Z, Y c⁆) u = 0 := by
  rw [tupleTraceForm_lie_eq_neg, tupleTraceForm_apply, ← trace_sum, ← Finset.mul_sum, h]; simp
theorem Ry_add_smul_generic (hC : RegularMatrixCommutant) {A : Matrix n n F} (h : HasIndependentPowers A) (J : Matrix n n F) : ∃ d : F[X], d ≠ 0 ∧ ∀ t, d.eval t ≠ 0 → HasIndependentPowers (A + t • J) := by
  have e : ∀ t, (A.map C + (X : F[X]) • J.map C).map (evalRingHom t) = A + t • J := fun t => by ext; simp; ring
  obtain ⟨h1, h2⟩ := hC F[X] n (A.map C + (X : F[X]) • J.map C)
  obtain ⟨d, hd, H⟩ := (h1 (h2 F (evalRingHom 0) (by rwa [e, zero_smul, add_zero]))).2.2.2
  exact ⟨d, hd, fun t ht => e t ▸ H F _ ht⟩
end
end ProPGrothendieck.SurfaceGroupOuterActions.K
