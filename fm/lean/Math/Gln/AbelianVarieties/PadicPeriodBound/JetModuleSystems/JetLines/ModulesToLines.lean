import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.Restriction

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Cu
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {τ μ B : Type} [Fintype τ] [Fintype μ] {ν i : ℕ}
omit [Fintype τ] in
theorem deg_bind {A : Type} [CommRing A] (d : A → ℕ) (d0 : ∀ c : ℤ, d c = 0) (da : ∀ x y, d (x + y) ≤ max (d x) (d y)) (dm : ∀ x y, d (x * y) ≤ d x + d y)
    {f : μ → A} {D : ℕ} (hf : ∀ u, d (f u) ≤ D) {P : MvPolynomial μ ℤ} (hP : ∀ u, P.degreeOf u ≤ ν) : d (MvPolynomial.aeval f P) ≤ card μ * (ν * D) := by
  have dp : ∀ x n, d (x ^ n) ≤ n * d x := fun x n => by
    induction n with
    | zero => simpa using d0 1
    | succ n ih => rw [pow_succ, add_one_mul]; exact (dm _ _).trans (by omega)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_induction _ (d · ≤ _) (fun a b x y => (da _ _).trans (max_le x y)) (by simpa using (d0 0).trans_le (Nat.zero_le _)) fun m hm => ?_
  refine (dm _ _).trans ?_
  rw [eq_intCast, d0, zero_add]
  have : ∀ s : Finset μ, d (∏ u ∈ s, f u ^ m u) ≤ s.card * (ν * D) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using d0 1
    | insert u s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, add_one_mul, add_comm]
      exact (dm _ _).trans (add_le_add ((dp _ _).trans (Nat.mul_le_mul ((MvPolynomial.monomial_le_degreeOf u hm).trans (hP u)) (hf u))) ih)
  exact this _
def pull (m : PointNilpotentModule K τ i) (v : μ → τ) (k : μ → ℕ) : PointNilpotentModule K μ i where
  κ := m.κ
  w x u := m.w x (v u) ^ k u
  φ := m.φ.comp (MvPolynomial.aeval fun u => .X (v u) ^ k u).toRingHom
  blk u x y h u' := by
    have := blk_pow (g := fun x u => (m.w x u : K)) (fun x y h => funext (m.blk (v u) x y h)) (k u) x y (by simpa using h)
    rw [Int.cast_pow, Int.cast_pow, congrFun this]
  nil u := by
    have c : Commute (m.φ (.X (v u))) (diagonal fun x => (m.w x (v u) : K)) := Matrix.ext fun x y => by
      rw [mul_diagonal, diagonal_mul]
      by_cases h : m.φ (.X (v u)) x y = 0
      · simp [h]
      · rw [m.blk _ _ _ h, mul_comm]
    have e : Commute (∑ r ∈ Finset.range (k u), m.φ (.X (v u)) ^ r * (diagonal fun x => (m.w x (v u) : K)) ^ (k u - 1 - r)) (m.φ (.X (v u)) - diagonal fun x => (m.w x (v u) : K)) :=
      (c.geom_sum₂_mul _).trans (c.mul_geom_sum₂ _).symm
    have := e.mul_pow i
    rw [c.geom_sum₂_mul, m.nil, mul_zero, diagonal_pow] at this
    simpa [Pi.pow_def] using this
omit [Fintype τ] in
theorem tw_pull {m m' : PointNilpotentModule K τ i} {θ η} (v : μ → τ) {k : μ → ℕ} {D ν' : ℕ} (hk : ∀ u, k u ≤ D) (l : card μ * (ν' * D) ≤ ν) (h : Tw2 m m' θ ν η) :
    Tw2 (pull m v k) (pull m' v k) θ ν' η :=
  let ⟨U, U', a, b⟩ := h
  ⟨U, U', a, fun P p => b _ fun x => (MvPolynomial.degreeOf_le_totalDegree _ x).trans ((deg_bind MvPolynomial.totalDegree (MvPolynomial.totalDegree_C (R := ℤ))
    MvPolynomial.totalDegree_add MvPolynomial.totalDegree_mul (fun u => (MvPolynomial.totalDegree_X_pow _ _).trans_le (hk u)) p).trans l)⟩

open Polynomial
variable [Fintype B] [DecidableEq B] [Nonempty B] [DecidableEq τ]
def mA (ν : ℕ) (s : ℤ) (N : Matrix B B K) := Ψ ν N (diagonal fun c => C ((s + c : ℤ) : K) + X)
def ψ (s' : τ → ℤ) (v : τ) : MvPolynomial τ ℤ →ₐ[ℤ] ℤ[X] := MvPolynomial.aeval (Function.update (fun u => C (s' u)) v X)
def md (ν : ℕ) (s' : τ → ℤ) (v : τ) (s : ℤ) (N : Matrix B B K) (i0 : i ≠ 0) (h : N ^ i = 0) : PointNilpotentModule K τ i where
  κ := Fin (ν + 1) × B
  w x := Function.update s' v (s + x.1)
  φ := (aeval (mA ν s N)).toRingHom.comp (ψ s' v).toRingHom
  blk u x y k u' := by
    have : x.1 = y.1 := by_contra fun n => k (by
      by_cases e : u = v
      · simp [ψ, e, mA, Ψ_app, n]
      · simp [ψ, e, Matrix.intCast_apply, Prod.ext_iff, n])
    rw [this]
  nil u := by
    by_cases e : u = v
    · have : Ψ ν N (diagonal fun _ => X) ^ i = 0 := by
        rw [← map_pow, diagonal_pow]; ext x y; by_cases n : x.1 = y.1 <;> simp [Ψ_app, n, h]
      convert this using 2
      ext x y
      by_cases n : x.1 = y.1 <;> simp [ψ, e, mA, Ψ_app, n, diagonal_apply, Prod.ext_iff, -map_intCast, -Int.cast_add, algebraMap_matrix_apply]
    · convert zero_pow i0 using 2
      ext x y
      simp [ψ, e, Matrix.intCast_apply, diagonal_apply]
omit [Nonempty B] in
theorem pow_mulVec_evalNilpotent_single (s : ℤ) (N : Matrix B B K) (k : ℕ) (a a' : Fin (ν + 1)) (e : (a' : ℕ) = k + a) (y : B) :
    mA ν s N ^ k *ᵥ evN ν s N *ᵥ Pi.single (a, y) 1 = evN ν s N *ᵥ Pi.single (a', y) 1 := by
  rw [mulVec_mulVec, evalNilpotent_eq_vandermonde, mA, ← map_pow, ← map_mul, diagonal_pow]
  ext x
  simp only [mulVec_single_one, col_apply, Ψ_app, diagonal_mul, vandermonde_apply, e, pow_add, Pi.pow_apply]
theorem line_of_moduleCurveBound (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0) {z : (τ → ℤ) → W.M.F} {ν₁ : ℕ} {ε R η : ℝ} (h : Cv2 z ν₁ i ε R)
    (l : (card τ * ν₁ : ℕ) ≤ η * (ν + 1)) (s' : τ → ℤ) (v : τ) : LineIntervalCondition (fun x => z (Function.update s' v x)) ν i (ε + R * √η) := by
  intro B _ _ _ N s hN
  have i0 : i ≠ 0 := by rintro rfl; exact one_ne_zero ((pow_zero N).symm.trans hN)
  have u := evN_unit hK 0 (0 : Matrix B B K)
  generalize he : card τ * ν₁ = e at l
  let f : Fin (ν + 1 - e) × B → Fin (ν + 1) × B := Prod.map (Fin.castLE (Nat.sub_le _ _)) id
  have li : LinearIndependent K fun x => evN ν 0 (0 : Matrix B B K) *ᵥ Pi.single (f x) 1 :=
    ((Pi.linearIndependent_single_one _ K).comp f ((Fin.castLE_injective _).prodMap Function.injective_id)).map' (mulVecLin _)
      (LinearMap.ker_eq_bot.2 (bij_unit u).1)
  have := h (md ν s' v 0 0 i0 (zero_pow i0)) (md ν s' v s N i0 hN) _ η (th_bij hK s N) (IntertwinesOffShare.two ⟨_, (le_of_le_of_eq ?_
    (congrArg Nat.cast (finrank_span_eq_card li).symm)), fun P p x hx => ?_⟩)
  · exact le_of_eq_of_le (congrArg (fun y => dist (op _ (ds y)) _) (funext fun x => congrArg (fun a => z (Function.update s' v a)) (zero_add _).symm)) this
  · change _ * (card (Fin (ν + 1) × B) : ℝ) ≤ _
    simp only [card_prod, Fintype.card_fin, Nat.cast_mul, ← mul_assoc]
    have : ((ν + 1 : ℕ) : ℝ) ≤ (ν + 1 - e : ℕ) + e := by exact_mod_cast le_tsub_add
    exact mul_le_mul_of_nonneg_right (by push_cast at this ⊢; linarith) (Nat.cast_nonneg _)
  · have d : (ψ s' v P).natDegree < e + 1 := Nat.lt_succ_of_le ((deg_bind (A := ℤ[X]) natDegree natDegree_intCast natDegree_add_le (fun _ _ => natDegree_mul_le) (D := 1) (f := Function.update (fun u => C (s' u)) v X)
      (fun u => by by_cases n : u = v <;> simp [n]) p).trans_eq (by rw [mul_one, he]))
    refine (show ∀ x ∈ Submodule.span K (Set.range fun x => evN ν 0 (0 : Matrix B B K) *ᵥ Pi.single (f x) 1),
      (evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹) *ᵥ aeval (mA ν 0 (0 : Matrix B B K)) (ψ s' v P) *ᵥ x =
        aeval (mA ν s N) (ψ s' v P) *ᵥ (evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹) *ᵥ x from fun x hx => ?_) x hx
    induction hx using Submodule.span_induction with
    | mem _ q =>
      obtain ⟨x, rfl⟩ := q
      have t : ∀ y, (evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹) *ᵥ evN ν 0 (0 : Matrix B B K) *ᵥ y = evN ν s N *ᵥ y := fun y => by
        rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u)]
      rw [aeval_eq_sum_range' d, aeval_eq_sum_range' d, sum_mulVec, sum_mulVec, mulVec_sum, t]
      refine Finset.sum_congr rfl fun k hk => ?_
      have : k + x.1 < ν + 1 := by have := x.1.2; have := Finset.mem_range.1 hk; omega
      rw [smul_mulVec, smul_mulVec, mulVec_smul]
      exact congrArg _ ((congrArg _ (pow_mulVec_evalNilpotent_single 0 0 k (f x).1 ⟨_, this⟩ rfl x.2)).trans ((t _).trans (pow_mulVec_evalNilpotent_single s N k (f x).1 ⟨_, this⟩ rfl x.2).symm))
    | zero => simp
    | add _ _ _ _ a b => simp only [mulVec_add, a, b]
    | smul _ _ _ a => simp only [mulVec_smul, a]
end Cu

end JetModuleSystems.U
