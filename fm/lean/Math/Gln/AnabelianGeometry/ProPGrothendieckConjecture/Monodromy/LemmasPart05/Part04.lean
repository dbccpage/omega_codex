import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.Defs

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.M
open Matrix Module ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Classical
section
variable {R n : Type} [CommRing R] [Fintype n] {ρ d : n → R}
def wedgeCovector (d : n → R) (i : n × n) : n → R := d i.1 • Pi.single i.2 1 - d i.2 • Pi.single i.1 1
theorem dotProduct_wedgeCovector (i) : d ⬝ᵥ wedgeCovector d i = 0 := by simp [wedgeCovector, mul_comm]
theorem wedgeCovector_dotProduct (i w) : wedgeCovector d i ⬝ᵥ w = wg d w i := by simp [wedgeCovector, wg, mul_comm]
theorem en_apply_eq_wg_mulVec (b : Matrix n n R) (i) : en ρ d b i = wg ρ (b *ᵥ wedgeCovector d i.2) i.1 := by
  simp only [en, wedgeCovector, wg, mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply, col_apply, smul_eq_mul]; ring
theorem subquotientEnd_congr {b b' : Matrix n n R} (h : ∀ w, d ⬝ᵥ w = 0 → b *ᵥ w = b' *ᵥ w) : en ρ d b = en ρ d b' := funext fun i => by rw [en_apply_eq_wg_mulVec, en_apply_eq_wg_mulVec, h _ (dotProduct_wedgeCovector _)]
theorem dotProduct_mulVec_eq_zero_of_ke {σ : R →+* R} {b : Matrix n n R} {u u' : R} {w : n → R} (h : PreservesLinesSemilinearly ρ d σ b u u') (hw : d ⬝ᵥ w = 0) : d ⬝ᵥ b *ᵥ (σ ∘ w) = 0 := by
  rw [dotProduct_mulVec, h.2, smul_dotProduct, ← σ.map_dotProduct d w, hw, map_zero, smul_zero]
omit [Fintype n] in
theorem en_smul_add_smul (a c : R) (b b' : Matrix n n R) : en ρ d (a • b + c • b') = a • en ρ d b + c • en ρ d b' := funext fun i => by
  simp only [en, wg, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
omit [Fintype n] in
theorem map_subquotientEnd {S : Type} [CommRing S] (e : R →+* S) (b : Matrix n n R) : e ∘ en ρ d b = en (e ∘ ρ) (e ∘ d) (b.map e) := funext fun i => by simp [en, wg]
end
variable {k n : Type} [Field k] [Fintype n]
section
variable {ρ d : n → k}
omit [Fintype n] in
theorem mem_span_singleton_of_wg_eq_zero (h : ρ ≠ 0) {w} (hw : wg ρ w = 0) : w ∈ k ∙ ρ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine Submodule.mem_span_singleton.2 ⟨w i / ρ i, funext fun j => ?_⟩
  have := congrFun hw (i, j)
  simp only [wg, Pi.zero_apply] at this hi
  simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination -this
theorem mem_of_wedgeCovector_mem (h' : d ≠ 0) {F : Submodule k (n → k)} (h : ∀ i, wedgeCovector d i ∈ F) {w} (hw : d ⬝ᵥ w = 0) : w ∈ F := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h'
  have e : d i • w = ∑ l, w l • wedgeCovector d (i, l) := by
    ext m
    simp only [wedgeCovector, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, show ∑ l, w l * d l = 0 from (dotProduct_comm _ _).trans hw]
    simp [Pi.single_apply, mul_comm]
  rw [← Submodule.smul_mem_iff _ hi, e]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (h _)
theorem mulVec_mem_span_of_subquotientEnd_eq_zero (h : ρ ≠ 0) (h' : d ≠ 0) {b} (hb : en ρ d b = 0) {w} (hw : d ⬝ᵥ w = 0) : b *ᵥ w ∈ k ∙ ρ :=
  mem_of_wedgeCovector_mem h' (F := (k ∙ ρ).comap (toLin' b)) (fun i => mem_span_singleton_of_wg_eq_zero h (funext fun j => (en_apply_eq_wg_mulVec b (j, i)).symm.trans (congrFun hb _))) hw
end
variable {R : Type} [CommRing R] [IsDomain R] {ρ d : n → R}
theorem stable_subspace_dichotomy {N : Set (Matrix n n R)} (H : ∀ b u u', PreservesLinesSemilinearly ρ d id b u u' → ∃ f : R, f ≠ 0 ∧ f • en ρ d b ∈ Submodule.span R (en ρ d '' N)) : ∃ f ≠ (0 : R), ∀ e : R →+* k, e f ≠ 0 → e ∘ ρ ≠ 0 → e ∘ d ≠ 0 →
    ∀ F : Submodule k (n → k), e ∘ ρ ∈ F → (∀ w ∈ F, e ∘ d ⬝ᵥ w = 0 ∧ ∀ b ∈ N, b.map e *ᵥ w ∈ F) → F ≤ k ∙ (e ∘ ρ) ∨ ∀ z, e ∘ d ⬝ᵥ z = 0 → z ∈ F := by
  choose f f0 hf using fun i : (n × n) × n × n => H (vecMulVec (wedgeCovector d i.1) (wedgeCovector ρ i.2)) 0 0 ⟨by
    rw [vecMulVec_mulVec, dotProduct_comm]; simp [dotProduct_wedgeCovector], by rw [vecMul_vecMulVec]; simp [dotProduct_wedgeCovector]⟩
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => f0 i, fun e ef h h' F r s => or_iff_not_imp_left.2 fun c z => mem_of_wedgeCovector_mem h' fun i => ?_⟩
  obtain ⟨w, wF, w1⟩ := SetLike.not_le_iff_exists.1 c
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (mt (mem_span_singleton_of_wg_eq_zero h) w1)
  have key : ∀ t ∈ Submodule.span R (en ρ d '' N), ∃ B : Matrix n n k, B *ᵥ w ∈ F ∧ e ∘ t = en (e ∘ ρ) (e ∘ d) B := fun t ht => by
    induction ht using Submodule.span_induction with
    | mem _ h => obtain ⟨b, m, rfl⟩ := h; exact ⟨_, (s w wF).2 b m, map_subquotientEnd e b⟩
    | zero => exact ⟨0, by simp, funext fun i => by simp [en, wg]⟩
    | add _ _ _ _ x y =>
      obtain ⟨B, a, b⟩ := x; obtain ⟨B', a', b'⟩ := y
      exact ⟨(1 : k) • B + (1 : k) • B', by simpa [add_mulVec] using add_mem a a', by rw [en_smul_add_smul, ← b, ← b']; ext; simp⟩
    | smul t _ _ x =>
      obtain ⟨B, a, b⟩ := x
      exact ⟨e t • B + (0 : k) • B, by simpa [smul_mulVec] using F.smul_mem _ a, by rw [en_smul_add_smul, ← b]; ext; simp⟩
  obtain ⟨B, a, b⟩ := key _ (hf (i, j))
  have v : ∀ (d : n → R) i, e ∘ wedgeCovector d i = wedgeCovector (e ∘ d) i := fun d i => funext fun l => by simp [wedgeCovector, Pi.single_apply, apply_ite e]
  have := mulVec_mem_span_of_subquotientEnd_eq_zero h h' (b := e (f (i, j)) • (vecMulVec (wedgeCovector d i) (wedgeCovector ρ j)).map e + (-1 : k) • B) (by rw [en_smul_add_smul, ← b, ← map_subquotientEnd]; ext; simp) (s w wF).1
  have := add_mem ((Submodule.span_singleton_le_iff_mem _ _).2 r this) a
  rw [show (vecMulVec (wedgeCovector d i) (wedgeCovector ρ j)).map e = vecMulVec (e ∘ wedgeCovector d i) (e ∘ wedgeCovector ρ j) by ext; simp [vecMulVec_apply], v, v, add_mulVec, smul_mulVec, smul_mulVec, neg_one_smul, neg_add_cancel_right, vecMulVec_mulVec, wedgeCovector_dotProduct, op_smul_eq_smul,
    Submodule.smul_mem_iff _ (by rw [map_prod] at ef; exact Finset.prod_ne_zero_iff.1 ef _ (Finset.mem_univ _)), Submodule.smul_mem_iff _ hj] at this
  exact this
theorem exists_scalar_on_subquotient [DecidableEq n] {b : Matrix n n R} {f c : R} (f0 : f ≠ 0) (H : f • en ρ d b = c • en ρ d 1) (e : R →+* k) (h : e ∘ ρ ≠ 0) (h' : e ∘ d ≠ 0) (s : ∀ w, e ∘ d ⬝ᵥ w = 0 → e ∘ d ⬝ᵥ b.map e *ᵥ w = 0) :
    ∃ a : k, ∀ w, e ∘ d ⬝ᵥ w = 0 → b.map e *ᵥ w - a • w ∈ k ∙ (e ∘ ρ) := by
  have o : en (e ∘ ρ) (e ∘ d) 1 = e ∘ en ρ d 1 := by rw [map_subquotientEnd, Matrix.map_one _ (map_zero e) (map_one e)]
  by_cases z : e ∘ en ρ d 1 = 0
  · exact ⟨0, fun w hw => by simpa using mulVec_mem_span_of_subquotientEnd_eq_zero h h' (o.trans z) (s w hw)⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 z
  refine ⟨e (en ρ d b j) / e (en ρ d 1 j), fun w hw => ?_⟩
  have := mulVec_mem_span_of_subquotientEnd_eq_zero h h' (b := (1 : k) • b.map e + (-(e (en ρ d b j) / e (en ρ d 1 j))) • 1) (by
    rw [en_smul_add_smul, o, ← map_subquotientEnd]; ext i
    have : en ρ d b i * en ρ d 1 j = en ρ d b j * en ρ d 1 i := mul_left_cancel₀ f0 (by
      have a := congrFun H i; have a' := congrFun H j
      simp only [Pi.smul_apply, smul_eq_mul] at a a'; linear_combination en ρ d 1 j * a - en ρ d 1 i * a')
    have := congrArg e this
    simp only [map_mul, Function.comp, Pi.zero_apply] at this hj
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp, smul_eq_mul, Pi.zero_apply]; field_simp; linear_combination this) hw
  simpa [add_mulVec, smul_mulVec, neg_mulVec, sub_eq_add_neg] using this
end ProPGrothendieck.MonodromyTensorLemmas.M
