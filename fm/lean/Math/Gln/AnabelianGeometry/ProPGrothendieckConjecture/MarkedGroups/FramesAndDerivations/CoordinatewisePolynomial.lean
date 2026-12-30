import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.SymplecticAlgebraAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.GenericRegularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FractionFieldExactness

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
open Polynomial hiding funext
open scoped Pointwise
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw dw_generator freeAlgebraDerivation_mul freeAlgebraDerivation_one)
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {F : Type} [Field F] {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
def isCoordinatewisePolynomial (f : F → V) : Prop := ∀ l : V →ₗ[F] F, ∃ q : F[X], ∀ t, q.eval t = l (f t)
theorem isCoordinatewisePolynomial_pi {B I : Type} [Ring B] [Algebra F B] [Fintype I] {f : F → I → B} (h : ∀ i, (f · i) ∈ polynomialFunctionAlgebra₂ B) : isCoordinatewisePolynomial f := fun l => by
  classical
  choose q hq using fun i => exists_polynomial_eval_eq_linear (h i) (l ∘ₗ LinearMap.single F (fun _ => B) i)
  refine ⟨∑ i, q i, fun t => ?_⟩
  rw [eval_finsetSum, ← Finset.univ_sum_single (f t), map_sum]
  simp [hq]
theorem exists_polynomial_ker_le_span_of_eval_ne_zero [CharZero F] [Module.Finite F V] (E : F → Set V) (G : F → V →ₗ[F] V') (o : F) (hE : ∀ x ∈ E o, ∃ f, isCoordinatewisePolynomial f ∧ f o = x ∧ ∀ τ, f τ ∈ E τ) (hG : ∀ x, isCoordinatewisePolynomial (G · x))
    (z : ∀ τ, ∀ x ∈ E τ, G τ x = 0) (h0 : ∀ x, G o x = 0 → x ∈ Submodule.span F (E o)) : ∃ d : F[X], d ≠ 0 ∧ ∀ τ, d.eval τ ≠ 0 → ∀ x, G τ x = 0 → x ∈ Submodule.span F (E τ) := by
  choose q hq using fun (t : V' →ₗ[F] F) x => hG x t
  choose f fp fo fe using fun s : E o => hE s s.2
  let b := Module.finBasis F V
  choose u hu using fun s j => fp s (b.coord j)
  have e : ∀ τ t x, (evalRingHom τ ∘ fun j => q t (b j)) ⬝ᵥ b.equivFun x = t (G τ x) := fun τ t x => by
    conv_rhs => rw [← b.sum_equivFun x, map_sum, map_sum]
    simp [dotProduct, hq, mul_comm]
  have e' : ∀ τ, (fun s => evalRingHom τ ∘ u s) = fun s => b.equivFun (f s τ) := fun τ => by ext; simp [hu]
  obtain ⟨h1, h2⟩ := genusZero_XC_holds F[X] _ (E o) _ u (fun t j => q t (b j)) fun s t => polynomial_eq_zero_of_eval_eq_zero_off_zero fun τ _ => by
    rw [← map_zero t, ← z τ _ (fe s τ), ← e, ← congrFun (e' τ) s]; simp [dotProduct, eval_finsetSum]
  obtain ⟨d, hd, H⟩ := h2 (h1 F (evalRingHom o) fun x hx => ⟨1, one_ne_zero, by
    obtain ⟨x, rfl⟩ := b.equivFun.surjective x
    rw [e', one_smul]
    have := h0 x ((Module.forall_dual_apply_eq_zero_iff F _).1 fun t => by rw [← e]; exact hx t)
    exact (Submodule.span_le (p := (Submodule.span F (Set.range fun s => b.equivFun (f s o))).comap b.equivFun.toLinearMap)).2 (fun y hy => Submodule.subset_span ⟨⟨y, hy⟩, by simp [fo]⟩) this⟩)
  refine ⟨d, hd, fun τ h x hx => ?_⟩
  obtain ⟨s, hs, m⟩ := H F (evalRingHom τ) h (b.equivFun x) fun t => by rw [← map_zero t, ← hx, ← e]
  rw [e'] at m
  have := (Submodule.span_le (p := (Submodule.span F (E τ)).map b.equivFun.toLinearMap)).2 (by rintro _ ⟨x, rfl⟩; exact ⟨_, Submodule.subset_span (fe x τ), rfl⟩) m
  simpa [Submodule.smul_mem_iff _ hs] using this
variable {n I : Type} [Fintype n] [DecidableEq n]
theorem mem_of_scalar_mem_of_lie_mem [CharZero F] [Fintype I] (W : Submodule F (I → Matrix n n F)) (s : ∀ x, (∀ c, ∃ s, x c = scalar n s) → x ∈ W) (h : ∀ x y : I → Matrix n n F, ⁅x, y⁆ ∈ W) (x) : x ∈ W := by
  classical
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun c _ => ?_
  let U := W.comap (LinearMap.single F (fun _ => Matrix n n F) c)
  have h' : ∀ a b : Matrix n n F, a * b - b * a ∈ U := fun a b => by
    simpa [U, Ring.lie_def, Pi.single_sub, Pi.single_mul] using h (Pi.single c a) (Pi.single c b)
  show x c ∈ U
  rw [matrix_eq_sum_single (x c)]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  generalize x c i j = a
  by_cases e : j = i
  · subst e
    have : Nonempty n := ⟨j⟩
    have k : (Fintype.card n : F) • single j j a = ∑ l, (single j l a * single l j 1 - single l j 1 * single j l a) + scalar n a := by
      simp [Finset.sum_sub_distrib, sum_single_eq_diagonal, Nat.cast_smul_eq_nsmul, -smul_single]
    rw [← U.smul_mem_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card n : F) ≠ 0), k]
    exact add_mem (sum_mem fun l _ => h' _ _) (s _ fun d => ⟨if d = c then a else 0, by by_cases q : d = c <;> simp [q]⟩)
  · have := h' (single i i 1) (single i j a)
    rwa [single_mul_single_of_ne (h := e), single_mul_single_same, one_mul, sub_zero] at this
end
variable {p : ℕ} [Fact p.Prime] {g k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
theorem freeAlgebra_lift_mem_polynomialFunctionAlgebra {y : ℂ_[p] → HandleIndex g → Matrix n n ℂ_[p]} (h : ∀ c, (y · c) ∈ polynomialFunctionAlgebra₂ _) (a) : (fun t => FreeAlgebra.lift ℚ_[p] (y t) a) ∈ polynomialFunctionAlgebra₂ (Matrix n n ℂ_[p]) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa using const_mem_polynomialFunctions _
  | grade1 c => simpa using h c
  | mul a b ha hb => simp only [map_mul]; exact mul_mem ha hb
  | add a b ha hb => simp only [map_add]; exact add_mem ha hb
theorem derivation_lie_generators_eq_lie (u a : HandleFreeAlgebra p g) : dw (fun i => ⁅u, ia i⁆) a = ⁅u, a⁆ := by
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [Algebra.algebraMap_eq_smul_one, map_smul, freeAlgebraDerivation_one]; simp [Ring.lie_def]
  | grade1 c => rw [dw_generator]
  | mul a b ha hb => rw [freeAlgebraDerivation_mul, ha, hb]; simp [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  | add a b ha hb => simp [ha, hb]
theorem exists_eq_smul_lie_of_mem_lieSpan_degree_two {x : HandleFreeAlgebra p 1} (hx : x ∈ GeneratorSpanPower 2) (hl : x ∈ LieSubalgebra.lieSpan ℚ_[p] _ (Set.range ia)) : ∃ a : ℚ_[p], x = a • ⁅ia (p := p) (g := 1) (.inl 0), ia (.inr 0)⁆ := by
  have t := fun v : HandleIndex 1 → ℂ_[p] => cot_tr (m := 0) (Y := fun j => scalar Unit (v j)) hx hl
  rw [GeneratorSpanPower, pow_two, Submodule.span_mul_span, show Set.range ia * Set.range ia = Set.range fun j : HandleIndex 1 × HandleIndex 1 => ia (p := p) j.1 * ia j.2 by
    ext; simp [Set.mem_mul], Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  have a := t (Sum.elim 1 0)
  have b := t (Sum.elim 0 1)
  have d := t 1
  simp [Fintype.sum_prod_type] at a b d
  rw [a, b, zero_smul, zero_add, add_zero, ← add_smul, smul_eq_zero_iff_left one_ne_zero, add_eq_zero_iff_neg_eq] at d
  exact ⟨c (.inl 0, .inr 0), by simp [Fintype.sum_prod_type, a, b, ← d, Ring.lie_def, smul_sub, sub_eq_add_neg]⟩
theorem symplectic_derivation_genus_one_eq_zero {δ : HandleIndex 1 → HandleFreeAlgebra p 1} (h : ∀ i, δ i ∈ GeneratorSpanPower 2 ∧ δ i ∈ LieSubalgebra.lieSpan ℚ_[p] _ (Set.range ia)) (e : mu δ ia + mu ia δ = 0) : δ = 0 := by
  choose a ha using fun i => exists_eq_smul_lie_of_mem_lieSpan_degree_two (h i).1 (h i).2
  have := congrArg (FreeAlgebra.lift ℚ_[p] (Sum.elim (fun _ => !![0, 1; 0, 0]) fun _ => !![0, 0; 1, 0] : HandleIndex 1 → Matrix (Fin 2) (Fin 2) ℚ_[p])) e
  simp [mu, ha, Ring.lie_def] at this
  have u := congrFun (congrFun this 0) 1
  have v := congrFun (congrFun this 1) 0
  simp at u v
  funext i
  rcases i with i | i <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;> rw [ha]
  · simp [v]
  · simp [u]
variable {𝔖 : ℕ → Set (Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g)} {Z : HandleIndex g → Matrix n n ℂ_[p]}
def innerTupleValuesAndScalars (𝒵 : Set (Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g)) (Z : HandleIndex g → Matrix n n ℂ_[p]) : Set (Fin k → Matrix n n ℂ_[p]) :=
  {x | (∀ c, ∃ s, x c = scalar n s) ∨ ∃ u : Fin (k + 1) → HandleFreeAlgebra p g, u 0 = 0 ∧ (fun c i => ⁅u c, ia i⁆) ∈ 𝒵 ∧ x = fun c => FreeAlgebra.lift ℚ_[p] Z (u c.succ)}
theorem span_innerTupleValuesAndScalars_mono {𝒵 𝒵'} (h : 𝒵 ⊆ 𝒵') : Submodule.span ℂ_[p] (innerTupleValuesAndScalars (k := k) 𝒵 Z) ≤ Submodule.span ℂ_[p] (innerTupleValuesAndScalars 𝒵' Z) :=
  Submodule.span_mono fun _ o => o.imp_right fun ⟨u, a, b, c⟩ => ⟨u, a, h b, c⟩
theorem lie_eq_zero_of_forall_scalar {x : Fin k → Matrix n n ℂ_[p]} (h : ∀ c, ∃ s, x c = scalar n s) (y : Fin k → Matrix n n ℂ_[p]) : ⁅x, y⁆ = 0 := funext fun c => by
  obtain ⟨s, e⟩ := h c
  simp only [Ring.lie_def, Pi.sub_apply, Pi.mul_apply, e, (scalar_commute s (fun _ => .all _ _) (y c)).eq, sub_self, Pi.zero_apply]
theorem lie_mem_span_innerTupleValuesAndScalars {m m' x y} (a : x ∈ Submodule.span ℂ_[p] (innerTupleValuesAndScalars {ζ | ∃ l, m ≤ l ∧ ζ ∈ 𝔖 l} Z)) (b : y ∈ Submodule.span ℂ_[p] (innerTupleValuesAndScalars {ζ | ∃ l, m' ≤ l ∧ ζ ∈ 𝔖 l} Z)) :
    ⁅x, y⁆ ∈ Submodule.span ℂ_[p] (innerTupleValuesAndScalars (Br 𝔖 (m + m')) Z) := by
  induction a using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ u v => rw [add_lie]; exact add_mem u v
  | smul r _ _ u => rw [smul_lie]; exact Submodule.smul_mem _ _ u
  | mem x a =>
    induction b using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ u v => rw [lie_add]; exact add_mem u v
    | smul r _ _ u => rw [lie_smul]; exact Submodule.smul_mem _ _ u
    | mem y b =>
      obtain a | ⟨u, u0, ⟨l, hl, a⟩, rfl⟩ := a
      · rw [lie_eq_zero_of_forall_scalar a]; exact zero_mem _
      obtain b | ⟨v, v0, ⟨l', hl', b⟩, rfl⟩ := b
      · rw [← lie_skew, lie_eq_zero_of_forall_scalar b, neg_zero]; exact zero_mem _
      refine Submodule.subset_span (.inr ⟨fun c => ⁅u c, v c⁆, by simp [u0], ⟨l, l', by omega, _, a, _, b, ?_⟩, by funext c; simp [Ring.lie_def]⟩)
      funext c i
      simp only [br, derivation_lie_generators_eq_lie, lie_lie]
theorem exists_span_innerTupleValuesAndScalars_eq_top (vg : TwoGeneratorsForProduct) {𝔖 : ℕ → Set (Fin (k + 1) → HandleIndex 1 → HandleFreeAlgebra p 1)} (sa : IsGradedDerivationTupleAlgebra 𝔖) (la : HasDistinctInnerShifts 𝔖) (n3 : 3 ≤ Fintype.card n) (i : ℕ) :
    ∃ Z : HandleIndex 1 → Matrix n n ℂ_[p], ∀ x, x ∈ Submodule.span ℂ_[p] (innerTupleValuesAndScalars (Br 𝔖 i) Z) := by
  obtain ⟨l, li, l0, hl⟩ := la
  have j := (algebraMap ℚ_[p] ℂ_[p]).injective
  obtain ⟨A, B, h⟩ := vg ℂ_[p] n (Fin k) (fun c => algebraMap ℚ_[p] ℂ_[p] (l c.succ)) n3 (j.comp (li.comp (Fin.succ_injective k)))
    fun c e => Fin.succ_ne_zero c (li (j (by rw [e, l0, map_zero])))
  obtain ⟨Z, rfl, rfl⟩ : ∃ Z : HandleIndex 1 → Matrix n n ℂ_[p], Z (.inl 0) = A ∧ Z (.inr 0) = B := ⟨Sum.elim (fun _ => A) fun _ => B, rfl, rfl⟩
  let P := fun m => Submodule.span ℂ_[p] (innerTupleValuesAndScalars {ζ | ∃ l, m ≤ l ∧ ζ ∈ 𝔖 l} Z)
  have q : ∀ m m', m ≤ m' → Submodule.span ℂ_[p] (innerTupleValuesAndScalars (Br 𝔖 m') Z) ≤ P m := fun m m' e => span_innerTupleValuesAndScalars_mono fun _ o => exists_degree_mem_of_mem_bracketsOfDegreeGe sa (cot_mono e o)
  have gen : ∀ j, (fun c : Fin k => algebraMap ℚ_[p] ℂ_[p] (l c.succ) • Z j) ∈ P 1 := fun j => by
    obtain ⟨σ, s, e⟩ := hl j
    have t := (sa.2 1).2 σ s
    have z := symplectic_derivation_genus_one_eq_zero (t.2.2.2 0).2 t.2.2.1
    refine Submodule.subset_span (.inr ⟨fun c => l c • ia j, by simp [l0], ⟨1, le_rfl, ?_⟩, by funext c; simp⟩)
    convert s using 1; funext c i
    simp [e c, z]
  have one : ∀ x, x ∈ P 1 := mem_of_scalar_mem_of_lie_mem _ (fun x s => Submodule.subset_span (.inl s)) fun x y => by
    have := h ⁅x, y⁆ fun c => by simp [Ring.lie_def, trace_mul_comm (x c)]
    generalize ⁅x, y⁆ = z at this
    induction this using LieSubalgebra.lieSpan_induction with
    | mem _ a => rcases a with rfl | rfl; exacts [gen _, gen _]
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul r _ _ a => exact Submodule.smul_mem _ _ a
    | lie _ _ _ _ a b => exact q 1 (1 + 1) (by omega) (lie_mem_span_innerTupleValuesAndScalars a b)
  have st : ∀ m, (∀ x, x ∈ P m) → ∀ x, x ∈ Submodule.span ℂ_[p] (innerTupleValuesAndScalars (Br 𝔖 (m + 1)) Z) := fun m o =>
    mem_of_scalar_mem_of_lie_mem _ (fun x s => Submodule.subset_span (.inl s)) fun x y => lie_mem_span_innerTupleValuesAndScalars (o x) (one y)
  have all : ∀ m x, x ∈ P (m + 1) := fun m => by
    induction m with
    | zero => exact one
    | succ m ih => exact fun x => q _ _ le_rfl (st _ ih x)
  exact ⟨Z, fun x => span_innerTupleValuesAndScalars_mono (cot_mono (by omega)) (st _ (all i) x)⟩
theorem isGoodConePoint_bracketsOfDegreeGe (sa : IsGradedDerivationTupleAlgebra 𝔖) {i : ℕ} (s : ScalarCommutantNonzeroTrace Z) (h : TangentSpannedByHigherDegree (fun m => (· 0) '' (𝔖 m ∩ Br 𝔖 m)) Z i) (t : ∀ x, x ∈ Submodule.span ℂ_[p] (innerTupleValuesAndScalars (Br 𝔖 i) Z)) : IsGoodConePoint Z (Br 𝔖 i) True := by
  refine ⟨s, fun ξ U e u => ?_⟩
  set W := Submodule.span ℂ_[p] {ζ : Fin (k + 1) → HandleIndex g → Matrix n n ℂ_[p] | (True ∧ ∀ j, ∃ s, ∀ c, ζ c j = scalar n s) ∨ ∃ σ ∈ Br 𝔖 i, ζ = fun c j => FreeAlgebra.lift ℚ_[p] Z (σ c j)}
  have v : ∀ x : Fin k → Matrix n n ℂ_[p], (Fin.cons 0 fun c j => ⁅x c, Z j⁆) ∈ W := fun x => by
    induction t x using Submodule.span_induction with
    | zero => convert W.zero_mem using 1; funext c; cases c using Fin.cases <;> ext1 <;> simp
    | add _ _ _ _ a b => convert W.add_mem a b using 1; funext c; cases c using Fin.cases <;> ext1 <;> simp
    | smul r _ _ a => convert W.smul_mem r a using 1; funext c; cases c using Fin.cases <;> ext1 <;> simp
    | mem x a =>
      obtain a | ⟨u, u0, a, rfl⟩ := a
      · convert W.zero_mem using 1; funext c
        cases c using Fin.cases with
        | zero => rfl
        | succ c => exact funext fun j => congrFun (lie_eq_zero_of_forall_scalar a fun _ => Z j) c
      · refine Submodule.subset_span (.inr ⟨_, a, funext fun c => ?_⟩)
        cases c using Fin.cases <;> ext1 <;> simp [u0, Ring.lie_def]
  have w : (fun _ => ξ) ∈ W := by
    refine (Submodule.span_le (p := W.comap (LinearMap.pi fun _ => .id))).2 ?_ (h ξ e)
    rintro ζ (a | ⟨m, l, _, ⟨σ, ⟨a, b⟩, rfl⟩, rfl⟩)
    · exact Submodule.subset_span (.inl ⟨trivial, fun j => (a j).imp fun _ e _ => e⟩)
    choose y _ hy using fun c => (((sa.2 m).2 σ a).2.2.2 c).1
    have := W.sub_mem (Submodule.subset_span (.inr ⟨σ, cot_mono l.le b, rfl⟩)) (v fun c => FreeAlgebra.lift ℚ_[p] Z (y c.succ))
    show (fun _ => _) ∈ W
    convert this using 1; funext c
    cases c using Fin.cases with
    | zero => ext1; simp
    | succ c => ext1 j; simp [hy c.succ, Ring.lie_def]
  convert W.add_mem w (v fun c => U c.succ) using 1; funext c
  cases c using Fin.cases <;> ext1 <;> simp [u]
theorem v1_of (vg : TwoGeneratorsForProduct) : V1 := by
  rintro p _ _ k 𝔖 sa rfl la n _ _ Y i n3 ⟨sc, j, tr⟩ hz
  obtain ⟨Z, hZ⟩ := exists_span_innerTupleValuesAndScalars_eq_top vg sa la n3 i
  let y : ℂ_[p] → HandleIndex 1 → Matrix n n ℂ_[p] := fun t => Y + t • (Z - Y)
  have y0 : y 0 = Y := by simp [y]
  have y1 : y 1 = Z := by simp [y]
  have yp : ∀ c, (y · c) ∈ polynomialFunctionAlgebra₂ _ := fun c => add_mem (const_mem_polynomialFunctions (Y c)) (smul_mem_polynomialFunctions (const_mem_polynomialFunctions ((Z - Y) c)))
  clear_value y
  obtain ⟨d₀, h₀⟩ := exists_polynomial_eval_eq_linear (yp j) (traceLinearMap n ℂ_[p] ℂ_[p])
  have n₀ : d₀ ≠ 0 := fun e => tr (by simpa [e, y0, eq_comm] using h₀ 0)
  obtain ⟨d₁, n₁, h₁⟩ := exists_polynomial_ker_le_span_of_eval_ne_zero (fun _ => {(1 : Matrix n n ℂ_[p])}) (fun t => LinearMap.pi fun c => LinearMap.mulRight ℂ_[p] (y t c) - LinearMap.mulLeft ℂ_[p] (y t c)) 0
    (fun x e => ⟨fun _ => x, exists_polynomial_eval_eq_linear (const_mem_polynomialFunctions x), rfl, fun _ => e⟩) (fun x => isCoordinatewisePolynomial_pi fun c => sub_mem (mul_mem (const_mem_polynomialFunctions x) (yp c)) (mul_mem (yp c) (const_mem_polynomialFunctions x)))
    (by rintro t _ rfl; ext1; simp) fun x e => by
      obtain ⟨s, rfl⟩ := sc x fun c => sub_eq_zero.1 (y0 ▸ congrFun e c)
      exact Submodule.mem_span_singleton.2 ⟨s, by simp [smul_one_eq_diagonal]⟩
  let G : ℂ_[p] → (HandleIndex 1 → Matrix n n ℂ_[p]) →ₗ[ℂ_[p]] Matrix n n ℂ_[p] := fun t =>
    ⟨⟨fun ξ => mu (y t) ξ + mu ξ (y t), fun a b => by simp [mu, mul_add, add_mul]; abel⟩, fun a b => by simp [mu, smul_sub]⟩
  obtain ⟨d₂, n₂, h₂⟩ := exists_polynomial_ker_le_span_of_eval_ne_zero (fun t => {ζ | (∀ j, ∃ s, ζ j = scalar n s) ∨ ∃ m > i, ∃ δ ∈ (· 0) '' (𝔖 m ∩ Br 𝔖 m), ζ = FreeAlgebra.lift ℚ_[p] (y t) ∘ δ}) G 0
    (by
      rintro x (e | ⟨m, l, δ, a, rfl⟩)
      exacts [⟨fun _ => x, exists_polynomial_eval_eq_linear (const_mem_polynomialFunctions x), rfl, fun _ => .inl e⟩, ⟨fun t => FreeAlgebra.lift ℚ_[p] (y t) ∘ δ, isCoordinatewisePolynomial_pi fun c => freeAlgebra_lift_mem_polynomialFunctionAlgebra yp _, rfl, fun _ => .inr ⟨m, l, δ, a, rfl⟩⟩])
    (fun x => exists_polynomial_eval_eq_linear (by
      simpa [G, mu, Pi.add_def, Pi.sub_def, Pi.mul_def] using add_mem (sub_mem (mul_mem (yp (.inl 0)) (const_mem_polynomialFunctions (x (.inr 0)))) (mul_mem (yp (.inr 0)) (const_mem_polynomialFunctions (x (.inl 0)))))
        (sub_mem (mul_mem (const_mem_polynomialFunctions (x (.inl 0))) (yp (.inr 0))) (mul_mem (const_mem_polynomialFunctions (x (.inr 0))) (yp (.inl 0))))))
    (by
      rintro t x (e | ⟨m, l, _, ⟨σ, ⟨a, -⟩, rfl⟩, rfl⟩)
      · choose s e using e
        simp [G, mu, e, ← smul_one_eq_diagonal]
      · simpa [G, mu] using congrArg (FreeAlgebra.lift ℚ_[p] (y t)) ((add_comm _ _).trans ((sa.2 m).2 σ a).2.2.1))
    fun x e => y0 ▸ hz x (y0 ▸ e)
  obtain ⟨d₃, n₃, h₃⟩ := exists_polynomial_ker_le_span_of_eval_ne_zero (V' := ℂ_[p]) (fun t => innerTupleValuesAndScalars (Br 𝔖 i) (y t)) (fun _ => 0) 1
    (by
      rintro x (e | ⟨u, a, b, rfl⟩)
      exacts [⟨fun _ => x, exists_polynomial_eval_eq_linear (const_mem_polynomialFunctions x), rfl, fun _ => .inl e⟩, ⟨fun t c => FreeAlgebra.lift ℚ_[p] (y t) (u c.succ), isCoordinatewisePolynomial_pi fun c => freeAlgebra_lift_mem_polynomialFunctionAlgebra yp _, rfl, fun _ => .inr ⟨u, a, b, rfl⟩⟩])
    (fun x => exists_polynomial_eval_eq_linear (const_mem_polynomialFunctions 0)) (fun _ _ _ => rfl) fun x _ => y1 ▸ hZ x
  obtain ⟨m, -, e⟩ := exists_natCast_ne_zero_eval_ne_zero (mul_ne_zero (mul_ne_zero n₀ n₁) (mul_ne_zero n₂ n₃))
  simp only [eval_mul, mul_ne_zero_iff] at e
  refine ⟨y m, isGoodConePoint_bracketsOfDegreeGe sa ⟨fun x a => ?_, j, fun z => e.1.1 ((h₀ m).trans z)⟩ (h₂ m e.2.1) fun x => h₃ m e.2.2 x rfl⟩
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (h₁ m e.1.2 x (funext fun c => sub_eq_zero.2 (a c)))
  exact ⟨s, by simp [smul_one_eq_diagonal]⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
