import Mathlib
section

open scoped MatrixGroups Matrix
open Matrix

namespace LarsenPink.TameInertiaTriangularForm
variable {K E k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField E] [NormedAlgebra K E] [IsUltrametricDist E] [FiniteDimensional K E] [IsGalois K E]
  [Field k] {m : ℕ}

omit [IsUltrametricDist E] [IsGalois K E] in
theorem iso (γ : E ≃ₐ[K] E) (x : E) : ‖γ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm K, NormedAlgebra.norm_eq_spectralNorm K]
  exact (spectralNorm_eq_of_equiv γ x).symm

structure Cst (c : k →+* K) (E : Type) [NormedField E] [NormedAlgebra K E] : Prop where
  one : ∀ a, a ≠ 0 → ‖c a‖ = 1
  res : ∀ x : E, ‖x‖ ≤ 1 → ∃ a, ‖x - algebraMap K E (c a)‖ < 1

omit [IsGalois K E] in
theorem Cst.sub {c : k →+* K} (h : Cst c E) (γ : E ≃ₐ[K] E) {x : E} (hx : ‖x‖ ≤ 1) : ‖γ x - x‖ < 1 := by
  obtain ⟨a, ha⟩ := h.res x hx
  have : γ x - x = γ (x - algebraMap K E (c a)) + -(x - algebraMap K E (c a)) := by simp
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rw [iso, norm_neg]; simpa using ha)

def Int (M : GL (Fin m) K) : Prop := (∀ a b, ‖M.val a b‖ ≤ 1) ∧ ∀ a b, ‖M⁻¹.val a b‖ ≤ 1

theorem mul_le {F : Type} [NormedField F] [IsUltrametricDist F] {M N : Matrix (Fin m) (Fin m) F}
    (h : ∀ a b, ‖M a b‖ ≤ 1) (h' : ∀ a b, ‖N a b‖ ≤ 1) (a b : Fin m) : ‖(M * N) a b‖ ≤ 1 := by
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (h _ _) (norm_nonneg _) (h' _ _)

omit [CompleteSpace K] in
theorem Int.mul {M N : GL (Fin m) K} (h : Int M) (h' : Int N) : Int (M * N) :=
  ⟨mul_le h.1 h'.1, by rw [_root_.mul_inv_rev]; exact mul_le h'.2 h.2⟩

def Up {F : Type} [Zero F] (n : ℕ) (T : Matrix (Fin m) (Fin m) F) : Prop :=
  ∀ a b : Fin m, b.val < n → b < a → T a b = 0

def col {F : Type} [Field F] (j : Fin m) (w : Fin m → F) (h : w j = 1) : GL (Fin m) F :=
  ⟨1 + vecMulVec (w - Pi.single j 1) (Pi.single j 1), 1 - vecMulVec (w - Pi.single j 1) (Pi.single j 1),
    by simp [add_mul, mul_sub, vecMulVec_mul_vecMulVec, h],
    by simp [sub_mul, mul_add, vecMulVec_mul_vecMulVec, h]⟩

def sw {F : Type} [Field F] (i j : Fin m) : GL (Fin m) F :=
  ⟨swap F i j, swap F i j, swap_mul_self i j, swap_mul_self i j⟩

theorem row_step {n : Fin m} {T : Matrix (Fin m) (Fin m) E} (hT : Up n T)
    (h : ∀ γ : E ≃ₐ[K] E, ∃ χ : E, ∀ a, n ≤ a → γ (T a n) = χ * T a n) :
    ∃ M : GL (Fin m) K, Int M ∧ Up (n + 1) (M.val.map (algebraMap K E) * T) := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (n ≤ ·)) (fun a => ‖T a n‖)
    ⟨n, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmax
  by_cases h0 : T j n = 0
  · refine ⟨1, ⟨fun a b => ?_, fun a b => ?_⟩, fun a b hb hab => ?_⟩
    · simp only [Units.val_one, one_apply]; split_ifs <;> simp
    · simp only [inv_one, Units.val_one, one_apply]; split_ifs <;> simp
    · simp only [Units.val_one, map_zero, map_one, Matrix.map_one, one_mul]
      rcases (Nat.lt_succ_iff.1 hb).eq_or_lt with e | e
      · obtain rfl : b = n := Fin.ext e
        simpa [h0] using hmax a hab.le
      · exact hT a b e hab
  have : ∀ a, ∃ w : K, algebraMap K E w = if n ≤ a then T a n / T j n else 0 := fun a => by
    split_ifs with ha
    · refine (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun γ => ?_
      obtain ⟨χ, hχ⟩ := h γ
      have : χ ≠ 0 := by rintro rfl; exact h0 (by simpa using hχ j hj)
      rw [map_div₀, hχ a ha, hχ j hj, mul_div_mul_left _ _ this]
    · exact ⟨0, map_zero _⟩
  choose w hw using this
  have w1 : w j = 1 := (algebraMap K E).injective (by simp [hw, hj, h0])
  have w2 : ∀ a, ‖w a‖ ≤ 1 := fun a => by
    rw [← norm_algebraMap' E, hw]; split_ifs with ha
    · rw [norm_div]; exact div_le_one_of_le₀ (hmax a ha) (norm_nonneg _)
    · simp
  have w3 : ∀ a b, ‖vecMulVec (w - Pi.single j 1) (Pi.single j (1 : K)) a b‖ ≤ 1 := fun a b => by
    by_cases e : a = j <;> by_cases e' : b = j <;> simp [vecMulVec_apply, e, e', w1, w2]
  have o1 : ∀ a b : Fin m, ‖(1 : Matrix _ _ K) a b‖ ≤ 1 := fun a b => by
    rw [one_apply]; split_ifs <;> simp
  have s1 : ∀ a b, ‖swap K n j a b‖ ≤ 1 := fun a b => by
    simp only [swap, PEquiv.toMatrix_apply]; split_ifs <;> simp
  refine ⟨sw n j * (col j w w1)⁻¹, Int.mul ⟨s1, s1⟩ ⟨fun a b => ?_, fun a b => ?_⟩, fun a b hb hab => ?_⟩
  · change ‖(1 : Matrix _ _ K) a b - _‖ ≤ 1
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (o1 a b) ((norm_neg _).trans_le (w3 a b)))
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (o1 a b) (w3 a b))
  · have e1 : ∀ a b, (((col j w w1)⁻¹.val.map (algebraMap K E)) * T) a b =
        T a b - algebraMap K E (w a - Pi.single (M := fun _ => K) j 1 a) * T j b := fun a b => by
      change (((1 : Matrix (Fin m) (Fin m) K) - vecMulVec (w - Pi.single j 1) (Pi.single j 1)).map
        (algebraMap K E) * T : Matrix (Fin m) (Fin m) E) a b = _
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), sub_mul, one_mul,
        Matrix.sub_apply, mul_apply, Finset.sum_eq_single j] <;> simp +contextual [vecMulVec_apply]
    have e2 : (sw n j : GL _ K).val.map (algebraMap K E) = swap E n j := map_swap _ _ _
    rw [Units.val_mul, Matrix.map_mul, mul_assoc, e2]
    have e3 : ∀ Z : Matrix (Fin m) (Fin m) E, (swap E n j * Z) a b = Z (Equiv.swap n j a) b := fun Z => by
      rw [swap, PEquiv.toMatrix_toPEquiv_mul]; rfl
    rw [e3, e1]
    rcases (Nat.lt_succ_iff.1 hb).eq_or_lt with e | e
    · obtain rfl : b = n := Fin.ext e
      have h1 : Equiv.swap b j a ≠ j := fun x => hab.ne' (by simpa [Equiv.swap_apply_eq_iff] using x)
      have h2 : b ≤ Equiv.swap b j a := by
        rw [Equiv.swap_apply_def]; split_ifs <;> [exact hj; exact le_rfl; exact hab.le]
      simp [h1, hw, h2, h0]
    · have e : b < n := e
      rw [hT j b e (e.trans_le hj), hT _ b e, mul_zero, sub_zero]
      rw [Equiv.swap_apply_def]; split_ifs <;> [exact e.trans_le hj; exact e; exact hab]

omit [CompleteSpace K] [IsUltrametricDist K] [IsUltrametricDist E] [FiniteDimensional K E] [IsGalois K E] in
theorem map_fix (γ : E ≃ₐ[K] E) (M : Matrix (Fin m) (Fin m) K) (T : Matrix (Fin m) (Fin m) E) :
    (M.map (algebraMap K E) * T).map γ = M.map (algebraMap K E) * T.map γ := by
  rw [Matrix.map_mul]; congr 1; ext; simp

theorem iwasawa {T : Matrix (Fin m) (Fin m) E}
    (h : ∀ γ : E ≃ₐ[K] E, ∃ U, Up m U ∧ T.map γ = T * U) (n : ℕ) (hn : n ≤ m) :
    ∃ M : GL (Fin m) K, Int M ∧ Up n (M.val.map (algebraMap K E) * T) := by
  induction n with
  | zero =>
    refine ⟨1, ⟨fun a b => ?_, fun a b => ?_⟩, fun _ _ h => by simp at h⟩ <;>
      simp only [inv_one, Units.val_one, one_apply] <;> split_ifs <;> simp
  | succ n ih =>
    obtain ⟨M, h1, h2⟩ := ih (by omega)
    obtain ⟨M', h3, h4⟩ := row_step (K := K) (n := ⟨n, hn⟩) h2 fun γ => by
      obtain ⟨U, u1, u2⟩ := h γ
      refine ⟨U ⟨n, hn⟩ ⟨n, hn⟩, fun a ha => ?_⟩
      have := congrFun (congrFun (map_fix γ M.val T) a) ⟨n, hn⟩
      rw [map_apply, u2, ← mul_assoc, mul_apply (N := U), Finset.sum_eq_single ⟨n, hn⟩, mul_comm] at this
      · exact this
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with e | e
        · rw [h2 a b e (e.trans_le ha), zero_mul]
        · rw [u1 b ⟨n, hn⟩ hn e, mul_zero]
      · simp
    exact ⟨M' * M, h3.mul h1, by rwa [Units.val_mul, Matrix.map_mul, mul_assoc]⟩

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped MatrixGroups Matrix
open Matrix

namespace LarsenPink.TameInertiaTriangularForm
variable {K E k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField E] [NormedAlgebra K E] [IsUltrametricDist E] [FiniteDimensional K E] [IsGalois K E]
  [Field k] {m : ℕ} {c : k →+* K}

omit [IsGalois K E] in
theorem eigen (h : Cst c E) {n : Fin m} {T : Matrix (Fin m) (Fin m) E} (hT : Up n T) (hd : T.det ≠ 0)
    (hU : ∀ γ : E ≃ₐ[K] E, ∃ U : Matrix (Fin m) (Fin m) k,
      T.map γ = T * U.map ((algebraMap K E).comp c)) :
    ∃ (x : Fin m → k) (j : Fin m), n ≤ j ∧ x j = 1 ∧ (∀ b, b < n → x b = 0) ∧ ∀ γ : E ≃ₐ[K] E, ∃ χ : E,
      ∀ a, n ≤ a → γ ((T *ᵥ ((algebraMap K E).comp c ∘ x)) a) =
        χ * (T *ᵥ ((algebraMap K E).comp c ∘ x)) a := by
  classical
  set c' := (algebraMap K E).comp c with hc'
  have nc : ∀ a, ‖c' a‖ ≤ 1 := fun a => by
    by_cases e : a = 0
    · simp [e]
    · simp [hc', h.one a e]
  let τ : (Fin m → k) → Fin m → E := fun x a => if n ≤ a then (T *ᵥ (c' ∘ x)) a else 0
  have t1 : ∀ x y, τ (x + y) = τ x + τ y := fun x y => funext fun a => by
    simp only [τ, Pi.add_apply]; split_ifs <;> simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  have t2 : ∀ (s : k) x, τ (s • x) = c' s • τ x := fun s x => funext fun a => by
    simp only [τ, Pi.smul_apply]; split_ifs <;> simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have t3 : ∀ x, τ x = 0 → ∀ a, n ≤ a → x a = 0 := fun x hx a ha => by
    have bt : T.BlockTriangular fun i => if i < n then 0 else 1 := fun i j hij => by
      by_cases e : j < n
      · by_cases e' : i < n
        · simp [e, e'] at hij
        · exact hT i j e (e.trans_le (not_lt.1 e'))
      · simp only [e, if_false] at hij; split_ifs at hij <;> omega
    let _ := T.invertibleOfIsUnitDet (Ne.isUnit hd)
    have bi := blockTriangular_inv_of_blockTriangular bt
    have : (c' ∘ x) a = (T⁻¹ *ᵥ (T *ᵥ (c' ∘ x))) a := by
      rw [mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
    refine (map_eq_zero c').1 (this.trans ?_)
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases e : j < n
    · rw [bi (by simp [e, not_lt.2 ha]), zero_mul]
    · have := congrFun hx j
      simp only [τ, not_lt.1 e, if_true, Pi.zero_apply] at this
      rw [this, mul_zero]
  let Wr : ℝ → Submodule k (Fin m → k) := fun r =>
    { carrier := {x | ∀ a, ‖τ x a‖ ≤ max r 0}
      zero_mem' := fun a => by simp [τ]
      add_mem' := fun {x y} a b i => by
        rw [t1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a i) (b i))
      smul_mem' := fun s x a i => by
        rw [t2, Pi.smul_apply, smul_eq_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (nc s)).trans (a i) }
  have ne : ∃ x, τ x ≠ 0 := ⟨Pi.single n 1, fun e => by simpa using t3 _ e n le_rfl⟩
  obtain ⟨x, hx, hmin⟩ := (measure fun x => Module.finrank k (Wr ‖τ x‖)).wf.has_min {x | τ x ≠ 0} ne
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun a => ‖τ x a‖) ⟨n, by simp⟩
  have ti : ‖τ x‖ = ‖τ x i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => hi a (by simp)) (norm_le_pi_norm _ _)
  have t0 : τ x i ≠ 0 := fun e => hx (by rwa [e, norm_zero, norm_eq_zero] at ti)
  have key : ∀ y, (∀ a, ‖τ y a‖ < ‖τ x i‖) → τ y = 0 := fun y hy => by
    by_contra h0
    have lt : ‖τ y‖ < ‖τ x i‖ := (pi_norm_lt_iff (norm_pos_iff.2 t0)).2 hy
    refine hmin y h0 (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun z hz a =>
      (hz a).trans (max_le_max_right _ (ti ▸ lt.le))) fun e => ?_))
    have : x ∈ Wr ‖τ y‖ := e ▸ fun a => (norm_le_pi_norm _ a).trans (le_max_left _ _)
    have := this i
    rw [max_eq_left (norm_nonneg _)] at this
    exact lt.not_ge this
  have eig : ∀ γ : E ≃ₐ[K] E, ∃ χ : E, ∀ a, γ (τ x a) = χ * τ x a := fun γ => by
    obtain ⟨U, hU⟩ := hU γ
    have g1 : ∀ a, γ (τ x a) = τ (U *ᵥ x) a := fun a => by
      simp only [τ]; split_ifs
      · rw [show c' ∘ (U *ᵥ x) = U.map c' *ᵥ (c' ∘ x) from funext (RingHom.map_mulVec c' U x),
          mulVec_mulVec, ← hU]
        simp [mulVec, dotProduct, hc']
      · simp
    obtain ⟨χ, hχ⟩ := h.res (γ (τ x i) / τ x i) (by rw [norm_div, iso, div_self (norm_ne_zero_iff.2 t0)])
    refine ⟨c' χ, fun a => ?_⟩
    have := key (U *ᵥ x + (-χ) • x) fun a => by
      have w : ‖τ x a / τ x i‖ ≤ 1 := by
        rw [norm_div]; exact div_le_one_of_le₀ (hi a (by simp)) (norm_nonneg _)
      have : (τ (U *ᵥ x) + c' (-χ) • τ x) a = τ x i * ((γ (τ x i) / τ x i - c' χ) * (τ x a / τ x i)) +
          γ (τ x i) * (γ (τ x a / τ x i) - τ x a / τ x i) := by
        have := (map_ne_zero γ).2 t0
        rw [Pi.add_apply, ← g1, map_div₀]; simp only [Pi.smul_apply, smul_eq_mul, map_neg]
        field_simp; ring
      rw [t1, t2, this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
      · refine mul_lt_of_lt_one_right (norm_pos_iff.2 t0) ?_
        rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hχ w
      · rw [iso]; exact mul_lt_of_lt_one_right (norm_pos_iff.2 t0) (h.sub γ w)
    have := congrFun this a
    rw [t1, t2, Pi.add_apply, ← g1] at this
    simpa [add_neg_eq_zero] using this
  let x' : Fin m → k := fun b => if n ≤ b then x b else 0
  have t4 : τ x' = τ x := funext fun a => by
    simp only [τ]; split_ifs with ha
    · rw [mulVec, mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases e : n ≤ b
      · simp [x', e]
      · simp [hT a b (not_le.1 e) ((not_le.1 e).trans_le ha)]
    · rfl
  obtain ⟨j, hj⟩ : ∃ j, x' j ≠ 0 := by
    by_contra e; push Not at e
    exact hx (by rw [← t4, funext e]; exact funext fun a => by simp [τ, mulVec, dotProduct])
  refine ⟨(x' j)⁻¹ • x', j, by by_contra e; simp [x', e] at hj, by simp [hj],
    fun b hb => by simp [x', not_le.2 hb], fun γ => (eig γ).imp fun χ hχ a ha => ?_⟩
  have := congrFun (t2 (x' j)⁻¹ x') a
  rw [t4] at this
  simp only [τ, ha, if_true] at this
  rw [this, Pi.smul_apply, smul_eq_mul, map_mul]
  erw [hχ a]
  rw [show γ (c' (x' j)⁻¹) = c' (x' j)⁻¹ from γ.commutes _]; ring

theorem flag (h : Cst c E) (Y : GL (Fin m) E) (R : (E ≃ₐ[K] E) → Matrix (Fin m) (Fin m) k)
    (hR : ∀ γ : E ≃ₐ[K] E, Y.val.map γ = Y.val * (R γ).map ((algebraMap K E).comp c)) :
    ∃ X : GL (Fin m) k, ∀ γ, Up m (X⁻¹.val * R γ * X.val) := by
  set c' := (algebraMap K E).comp c with hc'
  have eq : ∀ (X : GL (Fin m) k) (M : GL (Fin m) K) (γ : E ≃ₐ[K] E),
      (M.val.map (algebraMap K E) * (Y.val * X.val.map c')).map γ =
      M.val.map (algebraMap K E) * (Y.val * X.val.map c') * (X⁻¹.val * R γ * X.val).map c' := by
    intro X M γ
    rw [map_fix, Matrix.map_mul, hR, show (X.val.map c').map γ = X.val.map c' by ext; simp [hc'],
      mul_assoc, mul_assoc, mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul]
    simp [← mul_assoc]
  have dt : ∀ (X : GL (Fin m) k) (M : GL (Fin m) K),
      (M.val.map (algebraMap K E) * (Y.val * X.val.map c')).det ≠ 0 := fun X M =>
    (GeneralLinearGroup.map (algebraMap K E) M * (Y * GeneralLinearGroup.map c' X)).det_ne_zero
  have : ∀ n ≤ m, ∃ (X : GL (Fin m) k) (M : GL (Fin m) K),
      Up n (M.val.map (algebraMap K E) * (Y.val * X.val.map c')) := fun n hn => by
    induction n with
    | zero => exact ⟨1, 1, fun _ _ h => by simp at h⟩
    | succ n ih =>
      obtain ⟨X, M, h1⟩ := ih (by omega)
      set T := M.val.map (algebraMap K E) * (Y.val * X.val.map c') with hT
      obtain ⟨x, j, x1, x2, x3, x4⟩ := eigen h (n := ⟨n, hn⟩) h1 (dt X M) fun γ => ⟨_, eq X M γ⟩
      have e1 : ∀ a b, (col j x x2 * sw ⟨n, hn⟩ j).val a b = (col j x x2).val a (Equiv.swap ⟨n, hn⟩ j b) := by
        intro a b
        change ((col j x x2).val * swap k _ j) a b = _
        rw [swap, PEquiv.mul_toMatrix_toPEquiv]; rfl
      obtain ⟨M', -, h2⟩ := row_step (K := K) (n := ⟨n, hn⟩)
        (T := T * (col j x x2 * sw ⟨n, hn⟩ j).val.map c') (fun a b hb hab => by
          have hb : b < ⟨n, hn⟩ := hb
          rw [mul_apply, Finset.sum_eq_single b, h1 a b hb hab, zero_mul]
          · intro z _ hz
            rw [map_apply, e1]
            simp [Equiv.swap_apply_of_ne_of_ne hb.ne (hb.trans_le x1).ne, col, vecMulVec_apply,
              (hb.trans_le x1).ne, hz]
          · simp) fun γ => (x4 γ).imp fun χ hχ a ha => by
          have : (T * (col j x x2 * sw ⟨n, hn⟩ j).val.map c') a ⟨n, hn⟩ = (T *ᵥ (c' ∘ x)) a := by
            rw [mul_apply, mulVec, dotProduct]
            exact Finset.sum_congr rfl fun z _ => by
              rw [map_apply, e1]
              simp [col, vecMulVec_apply, one_apply, Pi.single_apply]
          rw [this]; exact hχ a ha
      refine ⟨X * (col j x x2 * sw ⟨n, hn⟩ j), M' * M, ?_⟩
      simpa only [Units.val_mul, Matrix.map_mul, mul_assoc, hT] using h2
  obtain ⟨X, M, hT⟩ := this m le_rfl
  refine ⟨X, fun γ a b _ hab => (map_eq_zero c').1 ?_⟩
  set T := M.val.map (algebraMap K E) * (Y.val * X.val.map c')
  let _ := T.invertibleOfIsUnitDet (Ne.isUnit (dt X M))
  have bt : T.BlockTriangular id := fun i j hij => hT i j j.2 hij
  have : (X⁻¹.val * R γ * X.val).map c' = T⁻¹ * T.map γ := by
    rw [eq, inv_mul_cancel_left_of_invertible]
  have b2 := (blockTriangular_inv_of_blockTriangular bt).mul
    (show (T.map γ).BlockTriangular id from fun i j hij => by rw [map_apply, bt hij, map_zero])
  rw [← this] at b2
  exact b2 hab

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped MatrixGroups Matrix
open Matrix

namespace LarsenPink.TameInertiaTriangularForm
variable {m : ℕ}

theorem tri_diag {F : Type} [Field F] {P Q T : Matrix (Fin m) (Fin m) F} (hP : Up m P) (hT : Up m T)
    (hd : T.det ≠ 0) (e : P = Q * T) (a : Fin m) : P a a = Q a a * T a a := by
  let _ := T.invertibleOfIsUnitDet (Ne.isUnit hd)
  have bt : T.BlockTriangular id := fun i j hij => hT i j j.2 hij
  have bp : P.BlockTriangular id := fun i j hij => hP i j j.2 hij
  have bq : Q.BlockTriangular id := by
    have := bp.mul (blockTriangular_inv_of_blockTriangular bt)
    rwa [e, mul_inv_cancel_right_of_invertible] at this
  rw [e, mul_apply, Finset.sum_eq_single a _ (by simp)]
  intro b _ hb
  rcases lt_or_gt_of_ne hb with h | h
  · rw [bq h, zero_mul]
  · rw [bt h, mul_zero]

theorem seq_bound {l N : ℕ} (hl : 1 < l) (hN : 0 < N) {r : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : ∀ i, 0 < r i)
    (h1 : ∀ i, r i ^ l ≤ r (i + 1)) (h2 : ∀ i, ρ * r (i + 1) ≤ r i ^ l) (hp : r N = r 0) :
    r 0 ≤ 1 ∧ ρ ≤ r 0 ^ (l - 1) := by
  have lN : 1 < l ^ N := one_lt_pow₀ hl hN.ne'
  have a : ∀ i, r 0 ^ l ^ i ≤ r i := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul]; exact (pow_le_pow_left₀ (pow_pos (h0 0) _).le ih l).trans (h1 i)
  have b : ∀ i, r i ^ (l - 1) / ρ ≤ (r 0 ^ (l - 1) / ρ) ^ l ^ i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ l i, pow_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by have := h0 i; positivity) ih l)
      have := pow_le_pow_left₀ (by have := h0 (i + 1); positivity) (h2 i) (l - 1)
      obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
      rw [div_pow, ← pow_mul, mul_comm, pow_mul, div_le_div_iff₀ hρ (by positivity)]
      simp only [Nat.add_sub_cancel, mul_pow] at this ⊢
      rw [pow_succ ρ]; nlinarith
  constructor
  · by_contra h
    have := pow_lt_pow_right₀ (not_le.1 h) lN
    have := a N
    rw [pow_one] at *; linarith
  · by_contra h
    have z : r 0 ^ (l - 1) / ρ < 1 := (div_lt_one hρ).2 (not_le.1 h)
    have := pow_lt_pow_right_of_lt_one₀ (by have := h0 0; positivity) z lN
    have := b N
    rw [hp] at this; rw [pow_one] at *; linarith

theorem periodic {k : Type} [Field k] {l : ℕ} [Fact l.Prime] [CharP k l]
    (hk : ∀ a : kˣ, ∃ n : ℕ, n.Coprime l ∧ a ^ n = 1) {I : Type} [Fintype I] (x : I → k) :
    (∃ N, 0 < N ∧ ∀ i j, x i ^ l ^ (N * j) = x i) ∧
      ∃ N : ℕ, N.Coprime l ∧ ∀ i, x i ≠ 0 → x i ^ N = 1 := by
  have : ∀ i, ∃ n : ℕ, n.Coprime l ∧ (x i ≠ 0 → x i ^ n = 1) := fun i => by
    by_cases h : x i = 0
    · exact ⟨1, by simp, fun e => absurd h e⟩
    · obtain ⟨n, a, b⟩ := hk (Units.mk0 _ h)
      exact ⟨n, a, fun _ => congrArg Units.val b⟩
  choose n h1 h2 using this
  have c : (∏ i, n i).Coprime l := Nat.Coprime.prod_left fun i _ => h1 i
  have d : ∀ i, x i ≠ 0 → x i ^ (∏ i, n i) = 1 := fun i hi => by
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [hb, pow_mul, h2 i hi, one_pow]
  have p : 0 < ∏ i, n i := Nat.pos_of_ne_zero fun e => by
    rw [e] at c; exact (Fact.out : l.Prime).ne_one (by simpa using c)
  refine ⟨⟨(∏ i, n i).totient, Nat.totient_pos.2 p, fun i j => ?_⟩, _, c, d⟩
  by_cases h : x i = 0
  · rw [h, zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)]
  · have := (Nat.ModEq.pow_totient c.symm).pow j
    rw [← pow_mul, one_pow] at this
    rw [pow_eq_pow_of_modEq this (d i h), pow_one]

variable {K E k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField E] [NormedAlgebra K E] [IsUltrametricDist E] [FiniteDimensional K E] [IsGalois K E]
  [Field k] {c : k →+* K} {l : ℕ} [Fact l.Prime] [CharP k l] [CharP E l]

theorem core2 (h : Cst c E) (hk : ∀ a : kˣ, ∃ n : ℕ, n.Coprime l ∧ a ^ n = 1) {u : ℝ} (u0 : 0 < u)
    (u1 : u < 1) (hv : ∀ x : K, x ≠ 0 → ∃ z : ℤ, ‖x‖ = u ^ z) (Y : ℕ → GL (Fin m) E) {N₀ n₀ : ℕ}
    (hN : 0 < N₀) (per : ∀ i, Y (i + N₀) = Y i) (A : ℕ → Matrix (Fin m) (Fin m) K)
    (B : ℕ → Matrix (Fin m) (Fin m) E) (lam : ℕ → E)
    (hφ : ∀ i, (Y i).val.map (frobenius E l) = (A i).map (algebraMap K E) * (Y (i + 1)).val)
    (hA : ∀ i a b, ‖A i a b‖ ≤ 1) (hB : ∀ i a b, ‖B i a b‖ ≤ 1)
    (hBA : ∀ i, B i * (A i).map (algebraMap K E) = lam i • 1) (hlam : ∀ i, ‖lam i‖ = u ^ n₀)
    (R : (E ≃ₐ[K] E) → Matrix (Fin m) (Fin m) k)
    (hR : ∀ γ : E ≃ₐ[K] E, (Y 0).val.map γ = (Y 0).val * (R γ).map ((algebraMap K E).comp c))
    (g : E ≃ₐ[K] E) (hg : ∀ (y : E) (N c₀ : ℕ) (z : ℤ), y ≠ 0 → N.Coprime l → ‖y‖ ^ N = u ^ z →
      (g y / y) ^ c₀ = 1 → (N : ℤ) ∣ z * c₀) (hb : m * n₀ + 1 < l) {μ μ' : k}
    (h1 : (R g).charpoly.IsRoot μ) (h2 : (R g).charpoly.IsRoot μ') {c₀ : ℕ} (c0 : 0 < c₀) (c1 : c₀ ≤ m)
    (e : μ ^ c₀ = μ' ^ c₀) : μ = μ' := by
  classical
  set c' := (algebraMap K E).comp c with hc'
  obtain ⟨X, hX⟩ := flag h (Y 0) R hR
  set U := fun γ => X⁻¹.val * R γ * X.val with hU
  let F := fun i => iterateFrobenius k l i
  have Fs : ∀ (i : ℕ) (Z : Matrix (Fin m) (Fin m) k),
      ((Z.map (F i)).map c').map (frobenius E l) = (Z.map (F (i + 1))).map c' := fun i Z => by
    ext; simp [F, iterateFrobenius_def, frobenius_def, pow_succ, pow_mul]
  have l0 : ∀ i, lam i ≠ 0 := fun i => norm_pos_iff.1 (by rw [hlam]; positivity)
  let Z : ℕ → GL (Fin m) E := fun i => Y i * GeneralLinearGroup.map (c'.comp (F i)) X
  have Zv : ∀ i, (Z i).val = (Y i).val * (X.val.map (F i)).map c' := fun _ => rfl
  have Zφ : ∀ i, (Z i).val.map (frobenius E l) = (A i).map (algebraMap K E) * (Z (i + 1)).val :=
    fun i => by rw [Zv, Zv, Matrix.map_mul, hφ, Fs, mul_assoc]
  have Zγ : ∀ (γ : E ≃ₐ[K] E) i, (Z i).val.map γ = (Z i).val * ((U γ).map (F i)).map c' := fun γ i => by
    induction i with
    | zero =>
      have : ∀ W : Matrix (Fin m) (Fin m) k, W.map (F 0) = W := fun W => by ext; simp [F]
      rw [Zv, this, this, Matrix.map_mul, hR, show (X.val.map c').map γ = X.val.map c' by ext; simp [hc'],
        mul_assoc, mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul]
      simp [hU, ← mul_assoc]
    | succ i ih =>
      have a := congrArg (·.map (frobenius E l)) ih
      have b : ((Z i).val.map γ).map (frobenius E l) = ((Z i).val.map (frobenius E l)).map γ := by
        ext; simp [frobenius_def]
      rw [b, Matrix.map_mul, Zφ, map_fix, Fs, mul_assoc] at a
      have := congrArg (B i * ·) a
      simp only [← mul_assoc, hBA, smul_mul_assoc, one_mul] at this
      exact smul_right_injective _ (l0 i) this
  have iw := fun (W : Matrix (Fin m) (Fin m) E) hW => iwasawa (K := K) (T := W) hW m le_rfl
  choose! M hM1 hM2 using iw
  have hZ : ∀ i (γ : E ≃ₐ[K] E), ∃ V, Up m V ∧ (Z i).val.map γ = (Z i).val * V := fun i γ =>
    ⟨_, fun a b hb hab => by
      rw [map_apply, map_apply, show U γ a b = 0 from hX γ a b hb hab, map_zero, map_zero], Zγ γ i⟩
  let P : ℕ → GL (Fin m) E := fun i => GeneralLinearGroup.map (algebraMap K E) (M (Z i).val)
  have P1 : ∀ i a b, ‖(P i).val a b‖ ≤ 1 := fun i a b =>
    (norm_algebraMap' E _).trans_le ((hM1 _ (hZ i)).1 a b)
  have P2 : ∀ i a b, ‖(P i)⁻¹.val a b‖ ≤ 1 := fun i a b =>
    (norm_algebraMap' E _).trans_le ((hM1 _ (hZ i)).2 a b)
  have fr : ∀ W : Matrix (Fin m) (Fin m) E, (∀ a b, ‖W a b‖ ≤ 1) →
      ∀ a b, ‖W.map (frobenius E l) a b‖ ≤ 1 := fun W hW a b => by
    rw [map_apply, frobenius_def, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hW a b)
  let T : ℕ → GL (Fin m) E := fun i => P i * Z i
  have Tu : ∀ i, Up m (T i).val := fun i => hM2 _ (hZ i)
  have Tφ : ∀ i, Up m ((T i).val.map (frobenius E l)) := fun i a b x y => by simp [Tu i a b x y]
  have T0 : ∀ i a, (T i).val a a ≠ 0 := fun i a => by
    have := (T i).det_ne_zero
    rw [det_of_upperTriangular fun a b hab => Tu i a b b.2 hab] at this
    exact Finset.prod_ne_zero_iff.1 this a (Finset.mem_univ _)
  obtain ⟨⟨N₁, N1, hN1⟩, -⟩ := periodic hk fun ab : Fin m × Fin m => X.val ab.1 ab.2
  have bd : ∀ a, ‖(T 0).val a a‖ ≤ 1 ∧ u ^ n₀ ≤ ‖(T 0).val a a‖ ^ (l - 1) := fun a => by
    refine seq_bound (r := fun i => ‖(T i).val a a‖) (Fact.out : l.Prime).one_lt (mul_pos N1 hN)
      (by positivity) (fun i => norm_pos_iff.2 (T0 i a)) (fun i => ?_) (fun i => ?_) ?_
    · have := tri_diag (Q := (P i).val.map (frobenius E l) * (A i).map (algebraMap K E) * (P (i + 1))⁻¹.val)
        (Tφ i) (Tu (i + 1)) (T _).det_ne_zero (by
          simp only [T, Units.val_mul, Matrix.map_mul, Zφ, mul_assoc, Units.inv_mul_cancel_left]) a
      rw [← norm_pow, ← frobenius_def, ← map_apply (f := frobenius E l), this, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le (mul_le (fr _ (P1 i)) fun a b =>
        (norm_algebraMap' E _).trans_le (hA i a b)) (P2 _) a a)
    · have := tri_diag (P := lam i • (T (i + 1)).val)
        (Q := (P (i + 1)).val * B i * (P i)⁻¹.val.map (frobenius E l))
        (fun a b x y => by simp [Tu (i + 1) a b x y]) (Tφ i)
        (GeneralLinearGroup.map (frobenius E l) (T i)).det_ne_zero (by
          rw [mul_assoc, ← Matrix.map_mul]
          simp only [T, Units.val_mul, Units.inv_mul_cancel_left, Zφ]
          rw [mul_assoc, ← mul_assoc (B i), hBA]; simp) a
      rw [← hlam i, ← norm_pow, ← frobenius_def, ← map_apply (f := frobenius E l), ← norm_mul,
        show lam i * (T (i + 1)).val a a = _ from this, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le (mul_le (P1 _) (hB i)) (fr _ (P2 i)) a a)
    · have y : ∀ j, Y (j * N₀) = Y 0 := fun j => by
        induction j with
        | zero => simp
        | succ j ih => rw [Nat.succ_mul, per, ih]
      have : Z (N₁ * N₀) = Z 0 := Units.ext (by
        rw [Zv, Zv, y]; congr 2; ext a b; simpa [F, iterateFrobenius_def] using hN1 (a, b) N₀)
      simp only [T, P, this]
  have Tγ : ∀ (γ : E ≃ₐ[K] E) a, γ ((T 0).val a a) = (T 0).val a a * c' (U γ a a) := fun γ a => by
    have e1 : (T 0).val.map γ = (T 0).val * ((U γ).map (F 0)).map c' :=
      (map_fix γ _ _).trans (by rw [Zγ, ← mul_assoc]; rfl)
    have := congrFun (congrFun e1 a) a
    rw [map_apply, mul_apply, Finset.sum_eq_single a _ (by simp)] at this
    · simpa [F] using this
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with x | x
      · rw [Tu 0 a b b.2 x, zero_mul]
      · rw [map_apply, map_apply, show U γ b a = 0 from hX γ b a a.2 x, map_zero, map_zero, mul_zero]
  have U0 : ∀ γ a, U γ a a ≠ 0 := fun γ a x => by
    have := Tγ γ a
    rw [x, map_zero, mul_zero, map_eq_zero] at this
    exact T0 0 a this
  obtain ⟨-, N, N1, hN2⟩ := periodic hk fun x : (E ≃ₐ[K] E) × Fin m => U x.1 x.2 x.2
  have rt : ∀ ν, (R g).charpoly.IsRoot ν → ∃ a, ν = U g a a := fun ν x => by
    rw [← charpoly_units_conj' X, ← coe_units_inv, charpoly_of_upperTriangular _ fun a b hab => hX g a b b.2 hab,
      Polynomial.isRoot_prod] at x
    obtain ⟨a, -, x⟩ := x
    exact ⟨a, by simpa [sub_eq_zero, hU] using x⟩
  obtain ⟨a, rfl⟩ := rt _ h1
  obtain ⟨b, rfl⟩ := rt _ h2
  set y := (T 0).val a a / (T 0).val b b with hy
  have y0 : y ≠ 0 := div_ne_zero (T0 0 a) (T0 0 b)
  have yγ : ∀ γ : E ≃ₐ[K] E, γ y / y = c' (U γ a a / U γ b b) := fun γ => by
    have := T0 0 a; have := T0 0 b
    rw [hy, map_div₀, Tγ, Tγ, map_div₀]; field_simp
  obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (y ^ N)).2 fun γ => by
    rw [map_pow, ← div_eq_one_iff_eq (pow_ne_zero _ y0), ← div_pow, yγ, ← map_pow, div_pow,
      hN2 (γ, a) (U0 _ _), hN2 (γ, b) (U0 _ _), div_one, map_one]
  obtain ⟨z, hz⟩ := hv w (by rintro rfl; exact pow_ne_zero _ y0 (by rw [← hw, map_zero]))
  rw [← norm_algebraMap' E, hw, norm_pow] at hz
  have dv := hg y N c₀ z y0 N1 hz (by rw [yγ, ← map_pow, div_pow, e, div_self (pow_ne_zero _ (U0 _ _)), map_one])
  have Np : 0 < N := Nat.pos_of_ne_zero fun x => by
    rw [x] at N1; exact (Fact.out : l.Prime).ne_one (by simpa using N1)
  have key : ∀ (a b : Fin m) (z : ℤ), ‖(T 0).val a a / (T 0).val b b‖ ^ N = u ^ z →
      z * (l - 1 : ℕ) ≤ n₀ * N := fun a b z hz => by
    rw [← zpow_le_zpow_iff_right_of_lt_one₀ u0 u1, _root_.zpow_mul u z, ← hz, ← Nat.cast_mul, zpow_natCast,
      zpow_natCast, ← pow_mul, mul_comm N, pow_mul, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ((bd a).2.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)) _
    rw [norm_div]
    exact le_div_self (norm_nonneg _) (norm_pos_iff.2 (T0 0 b)) (bd b).1
  have k1 := key a b z hz
  have k2 := key b a (-z) (by rw [_root_.zpow_neg, ← hz, hy, ← inv_pow, ← norm_inv, inv_div])
  have z0 : z = 0 := by
    have : |z * c₀| < N := by
      have l1 : (m : ℤ) * n₀ < (l - 1 : ℕ) := by exact_mod_cast (by omega : m * n₀ < l - 1)
      have a1 : |z| * (l - 1 : ℕ) ≤ n₀ * N := by rcases abs_cases z with x | x <;> rw [x.1] <;> assumption
      have c2 : (c₀ : ℤ) ≤ m := by exact_mod_cast c1
      have : (0 : ℤ) < N := by exact_mod_cast Np
      rw [abs_mul, Nat.abs_cast]
      by_contra x
      have x := (not_lt.1 x).trans (mul_le_mul_of_nonneg_left c2 (abs_nonneg z))
      nlinarith [abs_nonneg z, mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α := ℤ) (l - 1)),
        mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℤ) m)]
    simpa [c0.ne'] using Int.eq_zero_of_abs_lt_dvd dv this
  rw [z0, zpow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) Np.ne'] at hz
  have := h.sub g hz.le
  rw [show g y - y = (g y / y - 1) * y by field_simp, norm_mul, hz, mul_one, yγ, ← map_one c', ← map_sub] at this
  by_contra ne
  rw [hc', RingHom.comp_apply, norm_algebraMap', h.one _ (sub_ne_zero.2 fun x =>
    ne ((div_eq_one_iff_eq (U0 _ _)).1 x))] at this
  exact lt_irrefl _ this

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped MatrixGroups Matrix
open Matrix Polynomial

namespace LarsenPink.TameInertiaTriangularForm
variable {m l : ℕ} [Fact l.Prime] {k : Type} [Field k]

theorem const_mem [IsAlgClosed k] {Ω : Type} [Field Ω] (f : k →+* Ω) {N : ℕ} (hN : 0 < N) {x : Ω}
    (h : x ^ l ^ N = x) : x ∈ f.range := by
  let _ := f.toAlgebra
  have hi : IsIntegral k x := IsAlgebraic.isIntegral ⟨X ^ l ^ N - X, FiniteField.X_pow_card_pow_sub_X_ne_zero k
    hN.ne' (Fact.out : l.Prime).one_lt, by simp [h]⟩
  exact minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi))

theorem sol [IsAlgClosed k] {K E Ω : Type} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]
    [CharP E l] [CharP Ω l] (c : k →+* K) (Y : ℕ → GL (Fin m) E) {N : ℕ} (hN : 0 < N)
    (per : ∀ i, Y (i + N) = Y i) (A : ℕ → Matrix (Fin m) (Fin m) K)
    (hφ : ∀ i, (Y i).val.map (frobenius E l) = (A i).map (algebraMap K E) * (Y (i + 1)).val)
    (ι σ : E →ₐ[K] Ω) (i : ℕ) : ∃ R : Matrix (Fin m) (Fin m) k,
      (Y i).val.map σ = (Y i).val.map ι * R.map ((algebraMap K Ω).comp c) := by
  let C : ℕ → Matrix (Fin m) (Fin m) Ω := fun i => (Y i)⁻¹.val.map ι * (Y i).val.map σ
  have a : ∀ i, (Y i).val.map σ = (Y i).val.map ι * C i := fun i => by
    simp only [C]; rw [← mul_assoc, ← Matrix.map_mul]; simp
  have b : ∀ (τ : E →ₐ[K] Ω) i, ((Y i).val.map τ).map (frobenius Ω l) =
      (A i).map (algebraMap K Ω) * (Y (i + 1)).val.map τ := fun τ i => by
    rw [show ((Y i).val.map τ).map (frobenius Ω l) = ((Y i).val.map (frobenius E l)).map τ by
      ext; simp [frobenius_def], hφ, Matrix.map_mul]
    congr 1; ext; simp
  have d : ∀ i, (C i).map (frobenius Ω l) = C (i + 1) := fun i => by
    have := congrArg (·.map (frobenius Ω l)) (a i)
    simp only [Matrix.map_mul] at this
    rw [b σ, a (i + 1), ← mul_assoc, ← b ι] at this
    exact ((GeneralLinearGroup.map ((frobenius Ω l).comp ι.toRingHom) (Y i)).isUnit.mul_left_cancel this).symm
  have e : ∀ n a b, C i a b ^ l ^ n = C (i + n) a b := fun n a b => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, ← add_assoc, ← d]; rfl
  have : ∀ a b, ∃ r, (algebraMap K Ω).comp c r = C i a b := fun a b =>
    const_mem _ hN ((e N a b).trans (by simp only [C, per]))
  choose R hR using this
  exact ⟨Matrix.of R, by rw [a]; congr 1; ext; simp [← hR]⟩

variable {K L : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L] [IsAlgClosed k] [CharP k l] [CharP L l]
  {c : k →+* K}

theorem core15 (h : Cst c L) (hk : ∀ a : kˣ, ∃ n : ℕ, n.Coprime l ∧ a ^ n = 1) {u : K} (u0 : u ≠ 0)
    (u1 : ‖u‖ < 1) (hv : ∀ x : K, x ≠ 0 → ∃ z : ℤ, ‖x‖ = ‖u‖ ^ z) (Y : ℕ → GL (Fin m) L) {N₀ n₀ : ℕ}
    (hN : 0 < N₀) (per : ∀ i, Y (i + N₀) = Y i) (A : ℕ → Matrix (Fin m) (Fin m) K)
    (B : ℕ → Matrix (Fin m) (Fin m) L) (lam : ℕ → L)
    (hφ : ∀ i, (Y i).val.map (frobenius L l) = (A i).map (algebraMap K L) * (Y (i + 1)).val)
    (hA : ∀ i a b, ‖A i a b‖ ≤ 1) (hB : ∀ i a b, ‖B i a b‖ ≤ 1)
    (hBA : ∀ i, B i * (A i).map (algebraMap K L) = lam i • 1) (hlam : ∀ i, ‖lam i‖ = ‖u‖ ^ n₀)
    (g : L →ₐ[K] L) (R : Matrix (Fin m) (Fin m) k)
    (hR : (Y 0).val.map g = (Y 0).val * R.map ((algebraMap K L).comp c))
    (hg : ∀ (y : L) (N c₀ : ℕ) (z : ℤ), y ≠ 0 → N.Coprime l → ‖y‖ ^ N = ‖u‖ ^ z →
      (g y / y) ^ c₀ = 1 → (N : ℤ) ∣ z * c₀) (hb : m * n₀ + 1 < l) {μ μ' : k}
    (h1 : R.charpoly.IsRoot μ) (h2 : R.charpoly.IsRoot μ') {c₀ : ℕ} (c0 : 0 < c₀) (c1 : c₀ ≤ m)
    (e : μ ^ c₀ = μ' ^ c₀) : μ = μ' := by
  classical
  have : CharP K l := (algebraMap K L).charP (algebraMap K L).injective l
  have y : ∀ j i, Y (i + N₀ * j) = Y i := fun j i => by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, ← add_assoc, per, ih]
  let S : Set L := {x | ∃ i a b, (Y i).val a b = x}
  have Sf : S.Finite := (Set.finite_range fun x : Fin N₀ × Fin m × Fin m =>
      (Y x.1).val x.2.1 x.2.2).subset (by
    rintro _ ⟨i, a, b, rfl⟩
    exact ⟨(⟨i % N₀, Nat.mod_lt _ hN⟩, a, b), by simp only [← y (i / N₀) (i % N₀), Nat.mod_add_div]⟩)
  have dA : ∀ i, IsUnit (A i).det := fun i => Ne.isUnit fun x => by
    have := congrArg det (hφ i)
    rw [det_mul, show ((A i).map (algebraMap K L)).det = _ from ((algebraMap K L).map_det _).symm, x,
      map_zero, zero_mul] at this
    exact (GeneralLinearGroup.map (frobenius L l) (Y i)).det_ne_zero this
  have W1 : ∀ x ∈ Submodule.span K S, x ^ l ∈ Submodule.span K S := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, a, b, rfl⟩ := hx
      rw [show (Y i).val a b ^ l = _ from congrFun (congrFun (hφ i) a) b, mul_apply]
      exact Submodule.sum_mem _ fun j _ => by
        rw [map_apply, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, _, rfl⟩)
    | zero => simp [(Fact.out : l.Prime).ne_zero]
    | add x y _ _ a b => rw [add_pow_char]; exact add_mem a b
    | smul a x _ b => rw [_root_.smul_pow]; exact Submodule.smul_mem _ _ b
  have alg : ∀ x ∈ S, IsIntegral K x := fun x hx => IsAlgebraic.isIntegral (by
    by_contra t
    have W2 : ∀ n, x ^ l ^ n ∈ Submodule.span K S := fun n => by
      induction n with
      | zero => simpa using Submodule.subset_span hx
      | succ n ih => rw [pow_succ, pow_mul]; exact W1 _ ih
    have li := (linearIndependent_powers_iff_aeval (R := K) (LinearMap.mulLeft K x) (1 : L)).2 fun p hp => by
      by_contra p0
      refine t ⟨p, p0, ?_⟩
      rwa [show LinearMap.mulLeft K x = Algebra.lmul K L x from rfl, aeval_algHom_apply,
        Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one] at hp
    have := FiniteDimensional.span_of_finite K Sf
    refine Module.Finite.not_linearIndependent_of_infinite (R := K)
      (fun n : ℕ => (⟨_, W2 n⟩ : Submodule.span K S)) (LinearIndependent.of_comp (Submodule.subtype _) ?_)
    have := li.comp (l ^ ·) (Nat.pow_right_injective (Fact.out : l.Prime).two_le)
    simp only [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one] at this
    exact this)
  have sep : ∀ x ∈ S, IsSeparable K x := by
    have : ∀ x ∈ S, ∃ n, x ^ l ^ n ∈ separableClosure K L := fun x hx => by
      obtain ⟨p, hp, n, e⟩ := (minpoly.irreducible (alg x hx)).hasSeparableContraction l
      refine ⟨n, hp.of_dvd (minpoly.dvd K _ ?_)⟩
      rw [← expand_aeval, e, minpoly.aeval]
    choose! n hn using this
    obtain ⟨M, hM⟩ := (Sf.image n).bddAbove
    have q : ∀ j i, (∀ a b, (Y i).val a b ^ l ^ j ∈ separableClosure K L) →
        ∀ a b, (Y (i + j)).val a b ∈ separableClosure K L := fun j => by
      induction j with
      | zero => intro i h; simpa using h
      | succ j ih =>
        intro i h
        rw [add_comm j, ← add_assoc]
        refine ih (i + 1) fun a b => ?_
        have : (Y (i + 1)).val = (A i)⁻¹.map (algebraMap K L) * (Y i).val.map (frobenius L l) := by
          rw [hφ, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (dA i)]; simp
        rw [this, mul_apply, sum_pow_char_pow]
        refine sum_mem fun x _ => ?_
        rw [mul_pow, map_apply, map_apply, ← map_pow, frobenius_def, ← pow_mul, ← pow_succ']
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (h x b)
    rintro _ ⟨i, a, b, rfl⟩
    rw [← y M i]
    refine q (N₀ * M) i (fun a b => ?_) a b
    have hx : (Y i).val a b ∈ S := ⟨_, _, _, rfl⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((hM ⟨_, hx, rfl⟩).trans (Nat.le_mul_of_pos_left M hN))
    rw [hd, pow_add, pow_mul]; exact pow_mem (hn _ hx) _
  let E := IntermediateField.adjoin K S
  have : Finite S := Sf
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin alg
  have : Algebra.IsSeparable K E := (IntermediateField.isSeparable_adjoin_iff_isSeparable K L).2 sep
  let Y0 : ℕ → Matrix (Fin m) (Fin m) E := fun i => of fun a b =>
    ⟨(Y i).val a b, IntermediateField.subset_adjoin _ _ ⟨_, _, _, rfl⟩⟩
  let YE : ℕ → GL (Fin m) E := fun i => GeneralLinearGroup.mkOfDetNeZero (Y0 i) fun x =>
    (Y i).det_ne_zero ((E.val.toRingHom.map_det (Y0 i)).symm.trans (by rw [x, map_zero]))
  have inj : ∀ {P Q : Matrix (Fin m) (Fin m) E}, P.map E.val = Q.map E.val → P = Q := fun e =>
    Matrix.map_injective Subtype.val_injective e
  have perE : ∀ i, YE (i + N₀) = YE i := fun i => Units.ext (inj (congrArg Units.val (per i)))
  have φE : ∀ i, (YE i).val.map (frobenius E l) = (A i).map (algebraMap K E) * (YE (i + 1)).val :=
    fun i => inj (by rw [Matrix.map_mul]; exact hφ i)
  have aut : ∀ {Ω : Type} [Field Ω] [Algebra K Ω] [CharP Ω l] (ι σ : E →ₐ[K] Ω),
      ∃ γ : E ≃ₐ[K] E, ∀ x, ι (γ x) = σ x := fun {Ω} _ _ _ ι σ => by
    have r : ∀ x, σ x ∈ ι.fieldRange := fun ⟨x, hx⟩ => by
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, a, b, rfl⟩ := hx
        obtain ⟨R, hR⟩ := sol c YE hN perE A φE ι σ i
        refine (congrArg (· ∈ ι.fieldRange) (congrFun (congrFun hR a) b)).mpr ?_
        rw [mul_apply]
        exact sum_mem fun j _ => mul_mem ⟨_, rfl⟩ (IntermediateField.algebraMap_mem _ _)
      | algebraMap r => exact (σ.commutes r).symm ▸ IntermediateField.algebraMap_mem _ _
      | add x y a b p q => exact (map_add σ ⟨x, a⟩ ⟨y, b⟩).symm ▸ add_mem p q
      | mul x y a b p q => exact (map_mul σ ⟨x, a⟩ ⟨y, b⟩).symm ▸ mul_mem p q
      | inv x a p => exact (map_inv₀ σ ⟨x, a⟩).symm ▸ inv_mem p
    let f : E →ₐ[K] E := (AlgEquiv.ofInjectiveField ι).symm.toAlgHom.comp (σ.codRestrict ι.range r)
    exact ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun x =>
      congrArg Subtype.val ((AlgEquiv.ofInjectiveField ι).apply_symm_apply ⟨σ x, r x⟩)⟩
  have : IsGalois K E := IsGalois.of_card_aut_eq_finrank K E (by
    rw [← AlgHom.card K E (AlgebraicClosure E), ← Nat.card_eq_fintype_card]
    let ι := IsScalarTower.toAlgHom K E (AlgebraicClosure E)
    refine Nat.card_eq_of_bijective (fun γ => ι.comp γ) ⟨fun a b e => AlgEquiv.ext fun x =>
      ι.injective (DFunLike.congr_fun e x), fun σ => ?_⟩
    obtain ⟨γ, h⟩ := aut ι σ
    exact ⟨γ, AlgHom.ext h⟩)
  obtain ⟨γ, hγ⟩ := aut E.val (g.comp E.val)
  choose R' hR' using fun γ : E ≃ₐ[K] E => sol c YE hN perE A φE (AlgHom.id K E) γ 0
  have eR : R' γ = R := by
    have := congrArg (·.map E.val) (hR' γ)
    simp only [Matrix.map_mul] at this
    have := (Y 0).isUnit.mul_left_cancel (hR.symm.trans ((Matrix.ext fun a b => (hγ _).symm).trans this))
    exact (Matrix.map_injective ((algebraMap K L).comp c).injective this).symm
  refine core2 (E := E) (c := c) ⟨h.one, fun x hx => h.res x hx⟩ hk (norm_pos_iff.2 u0) u1 hv YE hN perE A
    (fun i => (u ^ n₀ • (A i)⁻¹).map (algebraMap K E)) (fun _ => algebraMap K E (u ^ n₀)) φE hA
    (fun i a b => ?_) (fun i => ?_) (fun _ => by rw [norm_algebraMap', norm_pow]) R' hR' γ
    (fun y N c₀ z y0 a b d => hg y N c₀ z (by simpa using y0) a b ?_) hb (eR ▸ h1) (eR ▸ h2) c0 c1 e
  · have : B i = lam i • (A i)⁻¹.map (algebraMap K L) := by
      have := congrArg (· * (A i)⁻¹.map (algebraMap K L)) (hBA i)
      simp only [mul_assoc, ← Matrix.map_mul, mul_nonsing_inv _ (dA i)] at this
      simpa using this
    have := this ▸ hB i a b
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hlam, map_apply, norm_algebraMap'] at this
    rwa [map_apply, norm_algebraMap', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  · rw [← Matrix.map_mul, smul_mul_assoc, nonsing_inv_mul _ (dA i)]
    ext a b; simp [one_apply]; split_ifs <;> simp
  · have := congrArg E.val d
    rwa [map_pow, map_div₀, hγ, map_one] at this

end LarsenPink.TameInertiaTriangularForm
end
section

open scoped MatrixGroups Matrix
open Matrix Polynomial UniformSpace

namespace LarsenPink.TameInertiaTriangularForm
section near
variable {F : Type} [NormedField F] [IsUltrametricDist F] {a b : F}
theorem norm_near (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
theorem near_norm (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := (norm_near (by rwa [norm_one])).trans norm_one
theorem near_mul (h : ‖a - 1‖ < 1) (h' : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, near_norm h, one_mul]) h)
theorem near_inv (h : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have : a ≠ 0 := norm_ne_zero_iff.1 (by rw [near_norm h]; exact one_ne_zero)
  rwa [show a⁻¹ - 1 = -(a⁻¹ * (a - 1)) by field_simp; ring, norm_neg, norm_mul, norm_inv, near_norm h,
    inv_one, one_mul]
theorem near_pow (h : ‖a - 1‖ < 1) (n : ℕ) : ‖a ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact near_mul ih h

theorem poly_norm {k : Type} [Field k] (c : k →+* F) (hc : ∀ a, a ≠ 0 → ‖c a‖ = 1) {u : F}
    (u1 : ‖u‖ < 1) (P : k[X]) : ‖P.eval₂ c u‖ ≤ 1 ∧ (P ≠ 0 → ∃ n : ℕ, ‖P.eval₂ c u‖ = ‖u‖ ^ n) := by
  have le : ∀ P : k[X], ‖P.eval₂ c u‖ ≤ 1 := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q a b => rw [eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | monomial n a =>
      rw [eval₂_monomial, norm_mul, norm_pow]
      refine mul_le_one₀ ?_ (by positivity) (pow_le_one₀ (norm_nonneg _) u1.le)
      by_cases h : a = 0 <;> simp [h, hc]
  refine ⟨le P, fun h => ?_⟩
  obtain ⟨Q, e, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h 0
  refine ⟨P.rootMultiplicity 0, ?_⟩
  rw [map_zero, sub_zero, X_dvd_iff] at hQ
  conv_lhs => rw [e, ← Q.divX_mul_X_add]
  rw [eval₂_mul, norm_mul, norm_near (a := eval₂ c u (Q.divX * X + C (Q.coeff 0))) (b := c (Q.coeff 0)),
    hc _ hQ]
  · simp
  · rw [hc _ hQ, eval₂_add, eval₂_C, add_sub_cancel_right, eval₂_mul, eval₂_X, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (le _) (norm_nonneg _) u1
end near

variable {m l : ℕ} [Fact l.Prime] {k L : Type} [Field k] [NormedField L] [IsUltrametricDist L]
  [IsAlgClosed k] [CharP k l] [CharP L l]

theorem core1 (c : k →+* L) (hc : ∀ a, a ≠ 0 → ‖c a‖ = 1) (res : ∀ x : L, ‖x‖ ≤ 1 → ∃ a, ‖x - c a‖ < 1)
    (hk : ∀ a : kˣ, ∃ n : ℕ, n.Coprime l ∧ a ^ n = 1) {u : L} (u0 : u ≠ 0)
    (u1 : ‖u‖ < 1) (Y : ℕ → GL (Fin m) L) {N₀ n₀ : ℕ}
    (hN : 0 < N₀) (per : ∀ i, Y (i + N₀) = Y i) (A B : ℕ → Matrix (Fin m) (Fin m) L) (lam : ℕ → L)
    (hφ : ∀ i, (Y i).val.map (frobenius L l) = A i * (Y (i + 1)).val)
    (hA : ∀ i a b, ∀ ε > 0, ∃ P : k[X], ‖A i a b - P.eval₂ c u‖ < ε) (hB : ∀ i a b, ‖B i a b‖ ≤ 1)
    (hBA : ∀ i, B i * A i = lam i • 1) (hlam : ∀ i, ‖lam i‖ = ‖u‖ ^ n₀)
    (g : L →+* L) (g0 : ∀ x, ‖g x‖ = ‖x‖) (g1 : ∀ a, g (c a) = c a) (g2 : g u = u)
    (R : Matrix (Fin m) (Fin m) k) (hR : (Y 0).val.map g = (Y 0).val * R.map c)
    (hg : ∀ (y : L) (N c₀ : ℕ) (z : ℤ), y ≠ 0 → N.Coprime l → ‖y‖ ^ N = ‖u‖ ^ z →
      ‖(g y / y) ^ c₀ - 1‖ < 1 → (N : ℤ) ∣ z * c₀) (hb : m * n₀ + 1 < l) {μ μ' : k}
    (h1 : R.charpoly.IsRoot μ) (h2 : R.charpoly.IsRoot μ') {c₀ : ℕ} (c0 : 0 < c₀) (c1 : c₀ ≤ m)
    (e : μ ^ c₀ = μ' ^ c₀) : μ = μ' := by
  let ι : L →+* Completion L := Completion.coeRingHom
  have nι : ∀ x, ‖ι x‖ = ‖x‖ := Completion.norm_coe
  have : IsUltrametricDist (Completion L) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
      induction x, y using Completion.induction_on₂ with
      | hp => exact isClosed_le (by fun_prop) (by fun_prop)
      | ih x y =>
        rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
        exact IsUltrametricDist.norm_add_le_max _ _
  have : CharP (Completion L) l := charP_of_injective_ringHom ι.injective l
  have dense : ∀ (y : Completion L), ∀ ε > 0, ∃ x, ‖ι x - y‖ < ε := fun y ε h => by
    obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt y h
    exact ⟨x, by rwa [dist_comm, dist_eq_norm] at hx⟩
  have gi : Isometry g := AddMonoidHomClass.isometry_of_norm g g0
  let G := Completion.mapRingHom g gi.continuous
  have Gι : ∀ x, G (ι x) = ι (g x) := Completion.mapRingHom_coe gi.continuous
  have Gc : Continuous G := Completion.continuous_map
  have G0 : ∀ x, ‖G x‖ = ‖x‖ := fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq Gc.norm continuous_norm
    | ih x => exact (congrArg norm (Gι x)).trans ((nι _).trans ((g0 x).trans (nι x).symm))
  let c' := ι.comp c
  let K₀ := Subfield.closure (Set.range c' ∪ {ι u})
  let K := K₀.topologicalClosure
  have pK : ∀ P : k[X], P.eval₂ c' (ι u) ∈ K₀ := fun P => by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (Subfield.subset_closure (.inl ⟨_, rfl⟩))
      (pow_mem (Subfield.subset_closure (.inr rfl)) _)
  have hc' : ∀ a, a ≠ 0 → ‖c' a‖ = 1 := fun a h => (nι _).trans (hc a h)
  have v0 : ∀ x ∈ K₀, x ≠ 0 → ∃ z : ℤ, ‖x‖ = ‖u‖ ^ z := fun x hx x0 => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hx
    have le : Subring.closure (Set.range c' ∪ {ι u}) ≤ (eval₂RingHom c' (ι u)).range :=
      Subring.closure_le.2 (by
        rintro _ (⟨a, rfl⟩ | rfl)
        exacts [⟨C a, by simp⟩, ⟨X, by simp⟩])
    obtain ⟨P, rfl⟩ := le ha
    obtain ⟨Q, rfl⟩ := le hb
    obtain ⟨n, hn⟩ := (poly_norm c' hc' ((nι u).trans_lt u1) P).2 (by rintro rfl; simp at x0)
    obtain ⟨n', hn'⟩ := (poly_norm c' hc' ((nι u).trans_lt u1) Q).2 (by rintro rfl; simp at x0)
    exact ⟨n - n', by
      rw [norm_div, coe_eval₂RingHom, hn, hn', nι, zpow_sub₀ (norm_ne_zero_iff.2 u0), zpow_natCast,
        zpow_natCast]⟩
  let uK : K := ⟨ι u, K₀.le_topologicalClosure (Subfield.subset_closure (.inr rfl))⟩
  have nu : ‖uK‖ = ‖u‖ := nι u
  let _ : NontriviallyNormedField K := ⟨uK⁻¹, by
    rw [norm_inv, nu]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 u0, u1⟩⟩
  have : CompleteSpace K := K₀.isClosed_topologicalClosure.completeSpace_coe
  let _ : NormedAlgebra K (Completion L) := ⟨fun a x => (norm_mul (a : Completion L) x).le⟩
  let cK : k →+* K := c'.codRestrict K fun a =>
    K₀.le_topologicalClosure (Subfield.subset_closure (.inl ⟨_, rfl⟩))
  have AK : ∀ i a b, ι (A i a b) ∈ K := fun i a b => Metric.mem_closure_iff.2 fun ε h => by
    obtain ⟨P, hP⟩ := hA i a b ε h
    exact ⟨_, pK P, by rwa [dist_eq_norm, ← hom_eval₂, ← map_sub, nι]⟩
  have fx : ∀ x ∈ K, G x = x := fun x hx => by
    have : K₀ ≤ G.eqLocusField (RingHom.id _) := Subfield.closure_le.2 (by
      rintro _ (⟨a, rfl⟩ | rfl)
      exacts [(Gι _).trans (congrArg ι (g1 a)), (Gι _).trans (congrArg ι g2)])
    exact closure_minimal this (isClosed_eq Gc continuous_id) hx
  refine core15 (K := K) (L := Completion L) (c := cK) (u := uK) (n₀ := n₀) ⟨hc', fun x hx => ?_⟩ hk
    (norm_pos_iff.1 (nu ▸ norm_pos_iff.2 u0)) (nu ▸ u1) (fun x x0 => ?_)
    (fun i => GeneralLinearGroup.map ι (Y i)) hN (fun i => by rw [per])
    (fun i => of fun a b => ⟨_, AK i a b⟩) (fun i => (B i).map ι) (fun i => ι (lam i)) (fun i => ?_)
    (fun i a b => ?_) (fun i a b => (nι _).trans_le (hB i a b)) (fun i => ?_)
    (fun i => by rw [nι, hlam, nu]) ⟨G, fun a => fx a a.2⟩ R ?_ (fun y N c₀ z y0 a b d => ?_)
    hb h1 h2 c0 c1 e
  · obtain ⟨y, hy⟩ := dense x 1 one_pos
    have : ‖y‖ ≤ 1 := by
      rw [← nι, ← sub_add_cancel (ι y) x]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy.le hx)
    obtain ⟨a, ha⟩ := res y this
    refine ⟨a, ?_⟩
    rw [show x - algebraMap K _ (cK a) = ι (y - c a) + -(ι y - x) by
      rw [map_sub]; change x - ι (c a) = _; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [nι]) (by rwa [norm_neg]))
  · have x0 : (x : Completion L) ≠ 0 := fun e => x0 (Subtype.ext e)
    obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.1 x.2 _ (norm_pos_iff.2 x0)
    rw [dist_comm, dist_eq_norm] at h
    have := norm_near h
    obtain ⟨z, hz⟩ := v0 y hy (norm_pos_iff.1 (this ▸ norm_pos_iff.2 x0))
    exact ⟨z, this.symm.trans (nu ▸ hz)⟩
  · have := congrArg (·.map ι) (hφ i)
    simp only [Matrix.map_mul] at this
    refine Eq.trans ?_ this
    ext a b; simp [frobenius_def]
  · obtain ⟨P, hP⟩ := hA i a b 1 one_pos
    change ‖ι _‖ ≤ 1
    rw [nι, ← sub_add_cancel (A i a b) (P.eval₂ c u)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.le (poly_norm c hc u1 P).1)
  · have := congrArg (·.map ι) (hBA i)
    simp only [Matrix.map_mul] at this
    refine this.trans ?_
    ext a b; simp [one_apply]; split_ifs <;> simp
  · have := congrArg (·.map ι) hR
    simp only [Matrix.map_mul] at this
    exact (Matrix.ext fun a b => Gι _).trans this
  · obtain ⟨x, hx⟩ := dense y _ (norm_pos_iff.2 y0)
    have n1 := norm_near hx
    have x0 : ι x ≠ 0 := norm_pos_iff.1 (n1 ▸ norm_pos_iff.2 y0)
    have w : ‖ι x / y - 1‖ < 1 := by
      rwa [div_sub_one y0, norm_div, div_lt_one (norm_pos_iff.2 y0)]
    have w' : ‖G (ι x / y) - 1‖ < 1 := by rwa [← map_one G, ← map_sub, G0]
    refine hg x N c₀ z (by simpa using x0) a (by rw [← nι, n1, b, nu]) ?_
    have d : (G y / y) ^ c₀ = 1 := d
    have : G y ≠ 0 := (_root_.map_ne_zero G).2 y0
    rw [← nι, map_sub, map_pow, map_one, map_div₀, ← Gι, show G (ι x) / ι x =
      (G y / y) * (G (ι x / y) * (ι x / y)⁻¹) by rw [map_div₀]; field_simp, mul_pow, d, one_mul]
    exact near_pow (near_mul w' (near_inv w)) _

end LarsenPink.TameInertiaTriangularForm
end
