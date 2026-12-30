import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Defs
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

structure Small (r : S →ₐ[C] C) (μ : S →ₐ[C] Matrix n n C) (μ' : S →ₐ[C] Matrix n' n' C) (x : n → C) (y : Matrix n' n C) : Prop where
  left : ∀ s, μ s *ᵥ x = r s • x
  right : ∀ s, y * μ s = μ' s * y
  ne : x ≠ 0
  exact : ∀ v, y *ᵥ v = 0 ↔ ∃ a : C, a • x = v
  surj : Function.Surjective y.mulVec

variable (ν) in
def inc (x : n → C) : Matrix (ν × n) ν C := .of fun i j => if i.1 = j then x i.2 else 0
variable (ν) in
def prj (y : Matrix n' n C) : Matrix (ν × n') (ν × n) C := .of fun i j => if i.1 = j.1 then y i.2 j.2 else 0

namespace LinearDevissage
open Matrix
variable {V : ContinuousWeilRep K C ν} {U : ContinuousWeilRep K C n} {U' : ContinuousWeilRep K C n'} {X : Matrix n ν C} {Y : Matrix n' n C} {P : (Kˣ →ₜ* Cˣ) → Prop}

def Hom (X : Matrix n ν C) (V : ContinuousWeilRep K C ν) (U : ContinuousWeilRep K C n) : Prop := ∀ w, X * V w = U w * X

theorem Hom.twist (h : Hom X V U) (δ) : Hom X (twist V δ) (twist U δ) := fun w => by simp [h w]
theorem fst (s : IsShortExactSequence V U U' X Y) : Hom X V U := s.left
theorem snd (s : IsShortExactSequence V U U' X Y) : Hom Y U U' := s.right

theorem comp_zero (s : IsShortExactSequence V U U' X Y) : Y * X = 0 := ext_iff_mulVec.2 fun v => by simpa using s.exact.apply_apply_eq_zero v

theorem split (s : IsShortExactSequence V U U' X Y) : ∃ (X' : Matrix ν n C) (Y' : Matrix n n' C), X' * X = 1 ∧ Y * Y' = 1 ∧ X' * Y' = 0 ∧ X * X' + Y' * Y = 1 := by
  obtain ⟨Y', hY⟩ := mulVec_surjective_iff_exists_right_inverse.1 s.surj
  obtain ⟨X', hX⟩ : ∃ X' : Matrix ν n C, X * X' = 1 - Y' * Y := by
    have : Y * (1 - Y' * Y) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hY]
    choose v hv using fun j => (s.exact fun i => (1 - Y' * Y : Matrix n n C) i j).1 (funext fun i => congrFun₂ this i j)
    exact ⟨.of fun i j => v j i, Matrix.ext fun i j => congrFun (hv j) i⟩
  refine ⟨X', Y', ?_, hY, ?_, by simp [hX]⟩ <;> refine ext_iff_mulVec.2 fun v => s.inj ?_ <;>
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hX] <;> simp [Matrix.sub_mul, Matrix.mul_assoc, comp_zero s, hY]

theorem card (s : IsShortExactSequence V U U' X Y) : Fintype.card n = Fintype.card n' + Fintype.card ν := by
  have := Y.mulVecLin.finrank_range_add_finrank_ker
  rw [(LinearMap.exact_iff (f := X.mulVecLin) (g := Y.mulVecLin)).1 s.exact, LinearMap.finrank_range_of_inj (f := X.mulVecLin) s.inj,
    (LinearMap.range_eq_top (f := Y.mulVecLin)).2 s.surj] at this
  simpa using this.symm

theorem exact_map (s : IsShortExactSequence V U U' X Y) {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (f : C →+* A) :
    Topology.IsEmbedding (X.map f).mulVec ∧ Function.Exact (X.map f).mulVec (Y.map f).mulVec ∧ Function.Surjective (Y.map f).mulVec := by
  obtain ⟨X', Y', a, b, -, d⟩ := split s
  refine ⟨Function.LeftInverse.isEmbedding (f := (X'.map f).mulVec) (fun v => ?_) (continuous_const.matrix_mulVec continuous_id)
    (continuous_const.matrix_mulVec continuous_id), fun v => ⟨fun h => ⟨X'.map f *ᵥ v, ?_⟩, ?_⟩, fun v => ⟨Y'.map f *ᵥ v, ?_⟩⟩
  · rw [mulVec_mulVec, ← Matrix.map_mul, a]; simp
  · have := congrArg (·.map f *ᵥ v) d
    simp only [Matrix.map_add _ f.map_add, Matrix.map_mul, add_mulVec, ← mulVec_mulVec, h] at this
    simpa using this
  · rintro ⟨v, rfl⟩; rw [mulVec_mulVec, ← Matrix.map_mul, comp_zero s]; simp
  · rw [mulVec_mulVec, ← Matrix.map_mul, b]; simp

theorem solv_of (e : n ≃ ι) (A : Matrix ι n C) (B : Matrix n ι C) (h : A * B = 1) (b : ι ↪ ℤ) (t : ∀ w, (A * U w * B).BlockTriangular b)
    (d : ∀ i, ∃ δ, P δ ∧ ∀ w, (A * U w * B) i i = δ (recip w)) : Solv U P := by
  have h1 : A.submatrix e id * B.submatrix id e = 1 := (congrArg (·.submatrix e e) h).trans (submatrix_one_equiv e)
  obtain ⟨u, hu⟩ : ∃ u : (Matrix n n C)ˣ, ∀ w, u.1 * U w * u⁻¹.1 = (A * U w * B).submatrix e e :=
    ⟨⟨_, _, h1, mul_eq_one_comm.1 h1⟩, fun _ => rfl⟩
  let W : ContinuousWeilRep K C n :=
    { toFun w := u.1 * U w * u⁻¹.1
      map_one' := by simp only [_root_.map_one, mul_one, Units.mul_inv]
      map_mul' _ _ := by simp only [_root_.map_mul, mul_assoc, Units.inv_mul_cancel_left]
      continuous_toFun := (continuous_const.mul U.continuous).mul continuous_const }
  exact ⟨W, u, u.isUnit, ⟨e.toEmbedding.trans b, fun w i j l => (congrFun₂ (hu w) i j).trans (t w l),
    fun i => (d (e i)).imp fun δ k => ⟨k.1, fun w => (congrFun₂ (hu w) i i).trans (k.2 w)⟩⟩, fun w => (Units.inv_mul_cancel_right _ u).symm⟩

theorem of_solv (h : Solv U P) : ∃ (A B : Matrix n n C) (b : n ↪ ℤ), A * B = 1 ∧ (∀ w, (A * U w * B).BlockTriangular b) ∧
    ∀ i, ∃ δ, P δ ∧ ∀ w, (A * U w * B) i i = δ (recip w) := by
  obtain ⟨W, _, ⟨u, rfl⟩, ⟨b, t⟩, e⟩ := h
  exact ⟨u, u⁻¹.1, b, u.mul_inv, by simpa only [e, Units.mul_inv_cancel_right] using t⟩

theorem solv_ext (s : IsShortExactSequence V U U' X Y) (a : Solv V P) (a' : Solv U' P) : Solv U P := by
  obtain ⟨A, B, b, h, t, d⟩ := of_solv a
  obtain ⟨A', B', b', h', t', d'⟩ := of_solv a'
  obtain ⟨X', Y', e1, e2, e3, -⟩ := split s
  obtain ⟨N, hN⟩ := Finite.exists_le fun x : ν × n' => b x.1 - b' x.2 + 1
  have lt (i j) : b i < b' j + N := by have := hN (i, j); dsimp at this; omega
  have k (w) : fromRows (A * X') (A' * Y) * U w * fromCols (X * B) (Y' * B') =
      fromBlocks (A * V w * B) (A * (X' * U w * Y') * B') 0 (A' * U' w * B') := by
    rw [fromRows_mul, fromRows_mul_fromCols]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U w) X, ← s.left, ← Matrix.mul_assoc Y (U w), s.right]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X' X, e1, ← Matrix.mul_assoc Y X, comp_zero s, ← Matrix.mul_assoc Y Y', e2]; simp
  refine solv_of (Fintype.equivOfCardEq (by simp [card s, add_comm])) (fromRows (A * X') (A' * Y)) (fromCols (X * B) (Y' * B')) ?_
    ⟨Sum.elim b (b' · + N), b.injective.sumElim ((add_left_injective N).comp b'.injective) fun i j => (lt i j).ne⟩ (fun w => ?_) ?_
  · simpa only [_root_.map_one, Matrix.mul_one, h, h', e3, Matrix.mul_zero, Matrix.zero_mul, fromBlocks_one] using k 1
  · rw [k]; rintro (i | i) (j | j) l
    exacts [t w l, ((lt i j).asymm l).elim, rfl, t' w (lt_of_add_lt_add_right (a := N) l)]
  · simp only [k]; rintro (i | i); exacts [d i, d' i]

theorem solv_empty [IsEmpty n] : Solv U P := ⟨U, 1, isUnit_one, ⟨.ofIsEmpty, fun _ => isEmptyElim, isEmptyElim⟩, by simp⟩

theorem isShortExactSequence_conj (s : IsShortExactSequence V U U' X Y) {W : ContinuousWeilRep K C n} (u : (Matrix n n C)ˣ) (e : Hom u.1 W U) : IsShortExactSequence V W U' (u⁻¹.1 * X) (Y * u.1) := by
  have i (u : (Matrix n n C)ˣ) (v) : u.1 *ᵥ u⁻¹.1 *ᵥ v = v := by rw [mulVec_mulVec, u.mul_inv, one_mulVec]
  have j (u : (Matrix n n C)ˣ) := mulVec_injective_of_isUnit u.isUnit
  refine ⟨fun w => ?_, fun w => ?_, fun a b h => s.inj (j u⁻¹ (by simpa only [mulVec_mulVec] using h)), fun v => ?_, s.surj.forall.2 fun v => ⟨u⁻¹.1 *ᵥ v, ?_⟩⟩
  · rw [Matrix.mul_assoc, s.left, ← Matrix.mul_assoc, (SemiconjBy.units_inv_symm_left (e w)).eq, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, s.right, Matrix.mul_assoc]
  · rw [← mulVec_mulVec, s.exact]; exact exists_congr fun x => by rw [← (j u).eq_iff (b := v), ← mulVec_mulVec, i]
  · rw [← mulVec_mulVec, i]

theorem solv_step [Nonempty n] (h : Solv U P) : ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (U' : ContinuousWeilRep K C m) (δ X Y : _),
    IsShortExactSequence (ofChar δ) U U' X Y ∧ P δ ∧ Solv U' P := by
  obtain ⟨W, _, ⟨u, rfl⟩, ⟨b, t, d⟩, e⟩ := h
  obtain ⟨a, ha⟩ := Finite.exists_min b
  have z (w) (i : {i // i ≠ a}) : W w i a = 0 := t w ((ha i).lt_of_ne (b.injective.ne i.2.symm))
  obtain ⟨δ, hδ, k⟩ := d a
  let U' : ContinuousWeilRep K C {i // i ≠ a} :=
    { toFun w := (W w).submatrix (↑) (↑)
      map_one' := by rw [_root_.map_one, submatrix_one _ Subtype.val_injective]
      map_mul' v w := by ext i j; simp [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ a, z]
      continuous_toFun := W.continuous.matrix_submatrix _ _ }
  have hU (w i j) : U' w i j = W w i j := rfl
  have hY (v) (i : {i // i ≠ a}) : ((1 : Matrix n n C).submatrix Subtype.val id *ᵥ v) i = v i := congrFun (one_mulVec v) i
  refine ⟨_, inferInstance, inferInstance, U', δ, _, _, isShortExactSequence_conj (X := .of fun i _ => if i = a then 1 else 0)
    (Y := (1 : Matrix n n C).submatrix Subtype.val id) ⟨fun w => ?_, fun w => ?_, fun x y h => ?_, fun v => ⟨fun h => ⟨fun _ => v a, ?_⟩, ?_⟩, fun v => ?_⟩ u e,
    hδ, U', 1, isUnit_one, ⟨(Function.Embedding.subtype _).trans b, fun w i j l => t w l, fun i => d i⟩, by simp⟩
  · ext i j; by_cases h : i = a
    · simp [Matrix.mul_apply, h, k]
    · simp [Matrix.mul_apply, h, z w ⟨i, h⟩]
  · ext i j
    have := congrFun₂ ((one_mul (W w)).trans (mul_one _).symm) i j
    rw [Matrix.mul_apply (M := W w), Fintype.sum_eq_add_sum_subtype_ne _ a, z, zero_mul, zero_add] at this
    exact this
  · ext; simpa [mulVec, dotProduct] using congrFun h a
  · ext i; by_cases e : i = a
    · simp [mulVec, dotProduct, e]
    · simpa [mulVec, dotProduct, e] using (congrFun h ⟨i, e⟩).symm.trans (hY _ _)
  · rintro ⟨x, rfl⟩; ext i; rw [hY]; simp [mulVec, dotProduct, i.2]
  · exact ⟨Function.extend Subtype.val v 0, funext fun i => (hY _ _).trans (Subtype.val_injective.extend_apply ..)⟩

theorem solv_ind (Q : ∀ (n : Type) [Fintype n] [DecidableEq n], ContinuousWeilRep K C n → Prop) (h : Solv U P)
    (zero : ∀ (n : Type) [Fintype n] [DecidableEq n] [IsEmpty n] (U), Q n U)
    (succ : ∀ (n m : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (U U' δ X Y),
      IsShortExactSequence (ofChar δ) U U' X Y → P δ → Solv U' P → Q m U' → Q n U) : Q n U := by
  induction e : Fintype.card n generalizing n with
  | zero => have := Fintype.card_eq_zero_iff.1 e; exact zero _ _
  | succ k ih =>
    have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨m, _, _, U', δ, X, Y, s, a, b⟩ := solv_step h
    exact succ _ _ _ _ _ _ _ s a b (ih b (by simpa [card s] using e))

theorem on_apply (D : Def K C S ν) (μ : S →ₐ[C] Matrix n n C) (w i j) : D.on μ w i j = μ (D.U (weilToGalois w) i.1 j.1) i.2 j.2 := rfl
theorem res_apply (D : Def K C S ν) (w i j) : D.res w i j = D.r (D.U (weilToGalois w) i j) := rfl
theorem inc_mulVec (x : n → C) (v i) : (inc ν x *ᵥ v) i = v i.1 * x i.2 := by simp [inc, mulVec, dotProduct, mul_comm]
theorem prj_mulVec (v i) : (prj ν Y *ᵥ v) i = (Y *ᵥ fun j => v (i.1, j)) i.2 := by simp [prj, mulVec, dotProduct, Fintype.sum_prod_type]

theorem hom_prj (D : Def K C S ν) {μ : S →ₐ[C] Matrix n n C} {μ' : S →ₐ[C] Matrix n' n' C} (h : ∀ s, Y * μ s = μ' s * Y) :
    Hom (prj ν Y) (D.on μ) (D.on μ') := fun w => by
  ext i j
  simpa [prj, Matrix.mul_apply, Fintype.sum_prod_type, on_apply] using congrFun₂ (h (D.U (weilToGalois w) i.1 j.1)) i.2 j.2

end LinearDevissage
open LinearDevissage Matrix

variable [Module.Finite C S] [IsLocalRing S] {D : Def K C S ν} {μ : S →ₐ[C] Matrix n n C} {μ' : S →ₐ[C] Matrix n' n' C} {x : n → C}
  {y : Matrix n' n C}

theorem LinearDevissage.exists_eigen [Nonempty n] (r : S →ₐ[C] C) (μ : S →ₐ[C] Matrix n n C) : ∃ x ≠ 0, ∀ s, μ s *ᵥ x = r s • x := by
  have := IsArtinianRing.of_finite C S
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := S)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hN
  by_contra! h
  obtain ⟨v, hv⟩ := exists_ne (0 : n → C)
  have (N : ℕ) : ∃ s ∈ IsLocalRing.maximalIdeal S ^ N, μ s *ᵥ v ≠ 0 := by
    induction N with
    | zero => exact ⟨1, by simp, by simpa⟩
    | succ N ih =>
      obtain ⟨s, m, ne⟩ := ih
      obtain ⟨t, ht⟩ := h _ ne
      refine ⟨s * (t - r t • 1), Ideal.mul_mem_mul m fun u => by simpa using u.map r, ?_⟩
      rwa [mul_comm, _root_.map_mul, ← mulVec_mulVec, _root_.map_sub, sub_mulVec, _root_.map_smul, _root_.map_one, smul_mulVec, one_mulVec, sub_ne_zero]
  simpa [hN] using this N

theorem exists_small {k : ℕ} (r : S →ₐ[C] C) (μ : S →ₐ[C] Matrix n n C) (h : Fintype.card n = k + 1) :
    ∃ (μ' : S →ₐ[C] Matrix (Fin k) (Fin k) C) (x y : _), Small r μ μ' x y := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x, ne, hx⟩ := exists_eigen r μ
  obtain ⟨y, ex, su⟩ : ∃ y : Matrix (Fin k) n C, (∀ v, y *ᵥ v = 0 ↔ ∃ a : C, a • x = v) ∧ Function.Surjective y.mulVec := by
    have e : ((n → C) ⧸ Submodule.span C {x}) ≃ₗ[C] Fin k → C := .ofFinrankEq _ _ (by
      simpa [finrank_span_singleton ne, h] using (Submodule.span C {x}).finrank_quotient_add_finrank)
    refine ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ Submodule.mkQ _), fun v => ?_, fun v => ?_⟩ <;> simp only [LinearMap.toMatrix'_mulVec]
    · simp [Submodule.mem_span_singleton]
    · exact e.surjective.comp (Submodule.mkQ_surjective _) v
  obtain ⟨z, hz⟩ := mulVec_surjective_iff_exists_right_inverse.1 su
  have e (s) : y * μ s * z * y = y * μ s := ext_iff_mulVec.2 fun v => by
    obtain ⟨a, ha⟩ := (ex (z *ᵥ y *ᵥ v - v)).1 (by simp [mulVec_sub, ← Matrix.mul_assoc, hz])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, ← ha, mulVec_smul, hx, smul_smul, ex]; exact ⟨_, rfl⟩
  exact ⟨{ toFun s := y * μ s * z
           map_one' := by simpa
           map_zero' := by simp
           map_add' := by simp [Matrix.mul_add, Matrix.add_mul]
           map_mul' := by simp [← Matrix.mul_assoc, e]
           commutes' := by simp [Algebra.algebraMap_eq_smul_one, hz] }, x, y, hx, fun s => (e s).symm, ne, ex, su⟩

theorem Small.isShortExactSequence_of_small (s : Small D.r μ μ' x y) : IsShortExactSequence D.res (D.on μ) (D.on μ') (inc ν x) (prj ν y) := by
  refine ⟨fun w => ?_, hom_prj D s.right, fun a b h => funext fun i => ?_, fun v => ?_, fun v => ?_⟩
  · ext i j
    simpa [inc, Matrix.mul_apply, Fintype.sum_prod_type, on_apply, res_apply, mulVec, dotProduct, mul_comm] using
      (congrFun (s.left (D.U (weilToGalois w) i.1 j)) i.2).symm
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 s.ne
    exact mul_right_cancel₀ hj (by simpa only [inc_mulVec] using congrFun h (i, j))
  · have := (forall_congr' fun i => s.exact fun j => v (i, j)).trans Classical.skolem
    simpa [funext_iff, prj_mulVec, inc_mulVec] using this
  · choose u hu using fun i => s.surj fun j => v (i, j)
    exact ⟨fun i => u i.1 i.2, funext fun i => by rw [prj_mulVec]; exact congrFun (hu i.1) i.2⟩

end ArtinAllFields.EF.LocalAtP
