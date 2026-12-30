import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.BoxMeans

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConjugatedBlockUnipotents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.TwistsAndSmoothing

section mat
variable {A : Type} [CommRing A] {n i : ℕ}

theorem blk_add₂ (x y : Blk n i → A) : blk (x + y) = blk x + blk y := by
  ext a b; simp only [blk, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem uni_mul_uni (x y : Blk n i → A) : (uni x : GL (Fin n) A) * uni y = uni (x + y) := by
  apply Units.ext
  show (1 + blk x) * (1 + blk y) = 1 + blk (x + y)
  simp only [blk_add₂, add_mul, mul_add, one_mul, mul_one, blk_mul, add_zero]
  abel

theorem uni_zero₂ : (uni (0 : Blk n i → A) : GL (Fin n) A) = 1 := by
  apply Units.ext
  show 1 + blk (0 : Blk n i → A) = 1
  have : blk (0 : Blk n i → A) = 0 := by ext a b; simp [blk]
  rw [this, add_zero]

theorem uni_inv₂ (x : Blk n i → A) : (uni x : GL (Fin n) A)⁻¹ = uni (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [uni_mul_uni, add_neg_cancel, uni_zero₂])

theorem conj_sub (g : GL (Fin n) A) (x : Blk n i → A) (a b : Fin n) :
    ((g⁻¹ * uni x * g : GL (Fin n) A).val - 1) a b =
      ∑ d, ∑ c, (g⁻¹ : GL (Fin n) A).val a c * blk x c d * g.val d b := by
  have h : (g⁻¹ * uni x * g : GL (Fin n) A).val - 1 = (g⁻¹ : GL (Fin n) A).val * blk x * g.val := by
    have h1 : (g⁻¹ : GL (Fin n) A).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    show (g⁻¹ : GL (Fin n) A).val * (1 + blk x) * g.val - 1 = _
    rw [mul_add, mul_one, add_mul, h1, add_sub_cancel_left]
  rw [h, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]

theorem conj_inv (g : GL (Fin n) A) (x : Blk n i → A) :
    (g⁻¹ * uni x * g : GL (Fin n) A)⁻¹ = g⁻¹ * uni (-x) * g := by
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, uni_inv₂, mul_assoc]
end mat

variable {k : Type} [Field k] [NumberField k] {n i : ℕ}

theorem map_sub_one {R : Type} [Ring R] (f : Ad k →+* R) (X : Matrix (Fin n) (Fin n) (Ad k)) (a b : Fin n) :
    f ((X - 1) a b) = (X.map f - 1) a b := by
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, map_sub]
  split_ifs <;> simp

theorem sum_le (hB : AdeleComponentProperties k) (v : Pl k) {α : Type} (s : Finset α) (f : α → v.adicCompletion k) (r : ℝ)
    (hr : 0 ≤ r) (h : ∀ a ∈ s, ‖f a‖ ≤ r) : ‖∑ a ∈ s, f a‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hB.nrm v (f a)).2.2 _).2.trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem itg_natCast (hB : AdeleComponentProperties k) (N : ℕ) : IsIntegralAdele₂ ((N : ℕ) : Ad k) := by
  have h := ((hB.alg (N : k)).2.2).2 ⟨(N : 𝓞 k), by simp⟩
  simpa using h

theorem integralAdele_mul₅ {a b : Ad k} (ha : IsIntegralAdele₂ a) (hb : IsIntegralAdele₂ b) : IsIntegralAdele₂ (a * b) := by
  intro v; rw [map_mul, norm_mul]; exact mul_le_one₀ (ha v) (norm_nonneg _) (hb v)

theorem den_fin (hB : AdeleComponentProperties k) {α : Type} [Fintype α] (x : α → Ad k) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ a, IsIntegralAdele₂ ((N : Ad k) * x a) := by
  suffices H : ∀ s : Finset α, ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ s, IsIntegralAdele₂ ((N : Ad k) * x a) by
    obtain ⟨N, hN, h⟩ := H Finset.univ
    exact ⟨N, hN, fun a => h a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN, h⟩ := ih
    obtain ⟨P, hP, hp⟩ := hB.den (x a)
    refine ⟨P * N, mul_ne_zero hP hN, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · have := integralAdele_mul₅ (itg_natCast hB N) hp
      rw [Nat.cast_mul]; convert this using 1; ring
    · have := integralAdele_mul₅ (itg_natCast hB P) (h b hb)
      rw [Nat.cast_mul]; convert this using 1; ring

def ConjugateEntryBound (M : (Ad k)ˣ) (g : G k n) (D : Blk n i → Ad k) : Prop :=
  ∀ (v : Pl k) (a b c d : Fin n), ‖pv v ((g⁻¹ : G k n).val a c * blk D c d * g.val d b)‖ ≤ min 1 ‖pv v M.val‖

theorem ent (hB : AdeleComponentProperties k) (M : (Ad k)ˣ) (g : G k n) (D : Blk n i → Ad k) (h : ConjugateEntryBound M g D) (v : Pl k) (a b : Fin n) :
    ‖pv v (((g⁻¹ * uni D * g : G k n).val - 1) a b)‖ ≤ min 1 ‖pv v M.val‖ := by
  have hr : (0 : ℝ) ≤ min 1 ‖pv v M.val‖ := le_min zero_le_one (norm_nonneg _)
  rw [conj_sub, map_sum]
  refine sum_le hB v _ _ _ hr fun d _ => ?_
  rw [map_sum]
  exact sum_le hB v _ _ _ hr fun c _ => h v a b c d

theorem one_le (v : Pl k) (a b : Fin n) : ‖pv v ((1 : Matrix (Fin n) (Fin n) (Ad k)) a b)‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem vb (hB : AdeleComponentProperties k) (M : (Ad k)ˣ) (g : G k n) (D : Blk n i → Ad k) (h : ConjugateEntryBound M g D) (v : Pl k) (a b : Fin n) :
    ‖pv v ((g⁻¹ * uni D * g : G k n).val a b)‖ ≤ 1 := by
  have e : pv v ((g⁻¹ * uni D * g : G k n).val a b) =
      pv v (((g⁻¹ * uni D * g : G k n).val - 1) a b) + pv v ((1 : Matrix (Fin n) (Fin n) (Ad k)) a b) := by
    rw [← map_add, Matrix.sub_apply, sub_add_cancel]
  rw [e]
  exact ((hB.nrm v _).2.2 _).2.trans (max_le ((ent hB M g D h v a b).trans (min_le_left _ _)) (one_le v a b))

theorem near (hB : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (g : G k n) (D : Blk n i → Ad k)
    (h0 : ∀ j, pinf (D j) = 0) (h : ConjugateEntryBound M g D) (h' : ConjugateEntryBound M g (-D)) :
    Near Set.univ 0 M (g⁻¹ * uni D * g) := by
  refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨?_, fun a b => ?_⟩⟩
  · have hz : (glInfiniteComponent (g⁻¹ * uni D * g)).val - 1 = 0 := by
      refine Matrix.ext fun a b => ?_
      show ((g⁻¹ * uni D * g : G k n).val.map pinf - 1) a b = 0
      rw [← map_sub_one, conj_sub, map_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hb : pinf (blk D c d) = 0 := by
        simp only [blk, of_apply]; split_ifs
        · exact h0 _
        · exact map_zero _
      rw [map_mul, map_mul, hb, mul_zero, zero_mul]
    rw [hz, norm_zero]
  · rw [hC.ko]
    intro a b
    refine ⟨vb hB M g D h v a b, ?_⟩
    show ‖pv v ((g⁻¹ * uni D * g : G k n)⁻¹.val a b)‖ ≤ 1
    rw [conj_inv]
    exact vb hB M g (-D) h' v a b
  · show ‖((g⁻¹ * uni D * g : G k n).val.map (pv v) - 1) a b‖ ≤ _
    rw [← map_sub_one]
    exact (ent hB M g D h v a b).trans (min_le_right _ _)

end GeneralLinearForms.Proofs₂.ConjugatedBlockUnipotents
