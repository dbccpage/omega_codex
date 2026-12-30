import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.RepresentationTheory.Basic

noncomputable section

namespace ArthurParameters.Square

open Finsupp
open scoped NNReal ComplexInnerProductSpace

variable {Γ ι M E H : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] [SeminormedAddCommGroup H]
  [InnerProductSpace ℂ H] {σ : Representation ℂ Γ E} {ρ : Representation ℂ Γ H}

def row (ρ : Representation ℂ Γ M) (F : ι → M) : (Γ × ι →₀ ℂ) →ₗ[ℂ] M := linearCombination ℂ fun x => ρ x.1 (F x.2)

@[simp] theorem row_single (ρ : Representation ℂ Γ M) (F : ι → M) (x a) : row ρ F (single x a) = a • ρ x.1 (F x.2) := linearCombination_single ..

variable (σ ρ) in
def Dominates : Prop := ∀ (a : MonoidAlgebra ℂ Γ) (c : ℝ≥0), (∀ v, ‖σ.asAlgebraHom a v‖ ≤ c * ‖v‖) → ∀ v, ‖ρ.asAlgebraHom a v‖ ≤ c * ‖v‖

theorem Dominates.norm_eq (h : Dominates σ ρ) (u : ∀ γ v, ‖σ γ v‖ = ‖v‖) (γ v) : ‖ρ γ v‖ = ‖v‖ := by
  have this (γ v) : ‖ρ γ v‖ ≤ ‖v‖ := by simpa using h (.single γ 1) 1 (by simp [u]) v
  exact (this γ v).antisymm (by simpa using this γ⁻¹ (ρ γ v))

theorem norm_le_of_powers {U : Module.End ℂ E} (s : U.IsSymmetric) {v : E} {C : ℝ} (b : ∀ m : ℕ, ‖(U ^ m) v‖ ≤ C) : ‖U v‖ ≤ ‖v‖ := by
  have up := le_ciSup (f := fun m : ℕ => ‖(U ^ m) v‖) ⟨C, Set.forall_mem_range.2 b⟩
  have sup := fun a => ciSup_le (f := fun m : ℕ => ‖(U ^ m) v‖) (c := a)
  generalize ⨆ m : ℕ, ‖(U ^ m) v‖ = c at up sup
  have pos : 0 ≤ c := (norm_nonneg _).trans (up 0)
  have half : c ≤ (‖v‖ + c) / 2 := sup _ fun m => by
    have : ‖(U ^ m) v‖ ^ 2 ≤ ‖v‖ * c := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), s.pow m, ← Module.End.mul_apply, ← pow_add]
      exact (re_inner_le_norm ..).trans (by gcongr; exact up _)
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg (‖v‖ - c)]) (by positivity)
  linarith [show ‖U v‖ ≤ c by simpa using up 1]

theorem norm_sub_le_of_pos {T : Module.End ℂ E} (s : T.IsSymmetric) (p : ∀ v, 0 ≤ (⟪v, T v⟫).re) (b : ∀ v, ‖T v‖ ≤ ‖v‖) (v) : ‖v - T v‖ ≤ ‖v‖ := by
  have a := p (v - T v)
  have c : (⟪T v, T (T v)⟫).re ≤ ‖T v‖ * ‖T v‖ := (re_inner_le_norm (𝕜 := ℂ) ..).trans (by gcongr 1; exact b _)
  have d : (⟪T v, T v⟫).re = _ := inner_self_eq_norm_sq (𝕜 := ℂ) (T v)
  simp only [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re, ← s v (T v), d] at a
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]; linarith [p v]

section
variable {n : Type} [Fintype n] [DecidableEq n]

local instance (priority := low) piInner : InnerProductSpace ℂ (PiLp 2 fun _ : n => E) where
  inner v w := ∑ i, ⟪v i, w i⟫
  norm_sq_eq_re_inner v := by simp only [PiLp.norm_sq_eq_of_L2, map_sum, inner_self_eq_norm_sq]
  conj_inner_symm := by simp
  add_left := by simp [inner_add_left, Finset.sum_add_distrib]
  smul_left := by simp [inner_smul_left, Finset.mul_sum]

omit [DecidableEq n] in
theorem inner_eq_sum (v w : PiLp 2 fun _ : n => E) : ⟪v, w⟫ = ∑ i, ⟪v i, w i⟫ := rfl

variable (ρ) in
def act : Matrix n n (MonoidAlgebra ℂ Γ) →ₐ[ℂ] Module.End ℂ (PiLp 2 fun _ : n => H) :=
  (((endVecAlgEquivMatrixEnd n ℂ ℂ H).symm.trans ((WithLp.linearEquiv 2 ℂ (n → H)).symm.conjAlgEquiv ℂ)).toAlgHom).comp ρ.asAlgebraHom.mapMatrix

theorem act_apply (T v) (i : n) : act ρ T v i = ∑ j, ρ.asAlgebraHom (T i j) (v j) := rfl

theorem norm_act_le {T : Matrix n n _} {c : n → n → ℝ≥0} (h : ∀ i j v, ‖ρ.asAlgebraHom (T i j) v‖ ≤ c i j * ‖v‖) (v) :
    ‖act ρ T v‖ ≤ (∑ i, ∑ j, (c i j : ℝ)) * ‖v‖ := by
  have e (v : PiLp 2 fun _ : n => H) : v = ∑ i, PiLp.single 2 i (v i) := by ext; simp
  rw [e (act ρ T v)]; simp only [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [PiLp.norm_single, act_apply]
  exact norm_sum_le_of_le _ fun j _ => (h ..).trans (by gcongr; exact PiLp.norm_apply_le ..)

theorem exists_bound (u : ∀ γ v, ‖σ γ v‖ = ‖v‖) (a) : ∃ c : ℝ≥0, ∀ v, ‖σ.asAlgebraHom a v‖ ≤ c * ‖v‖ := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ a b => exact a.elim fun c a => b.elim fun d b => ⟨c + d, fun v => by simpa [add_mul] using norm_add_le_of_le (a v) (b v)⟩
  | single γ a => exact ⟨‖a‖₊, by simp [norm_smul, u]⟩

theorem Dominates.matrix (h : Dominates σ ρ) (u : ∀ γ v, ‖σ γ v‖ = ‖v‖) {T : Matrix n n _} (s : (act σ T).IsSymmetric) (s' : (act ρ T).IsSymmetric)
    (p : ∀ v, 0 ≤ (⟪v, act σ T v⟫).re) (v) : 0 ≤ (⟪v, act ρ T v⟫).re := by
  wlog b : ∀ v, ‖act σ T v‖ ≤ ‖v‖ generalizing T
  · choose c b using fun i j => exists_bound u (T i j)
    obtain ⟨ε, pos, l⟩ := exists_pos_mul_lt one_pos (∑ i, ∑ j, (c i j : ℝ))
    have := @this ((ε : ℂ) • T)
    simp only [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul, mul_nonneg_iff_of_pos_left pos, norm_smul,
      Complex.norm_of_nonneg pos.le] at this
    exact this (s.smul (by simp)) (s'.smul (by simp)) p fun v => by nlinarith [norm_act_le b v, norm_nonneg v]
  have pow (m : ℕ) (v) : ‖act σ ((1 - T) ^ m) v‖ ≤ ‖v‖ := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', map_mul, map_sub, map_one]; exact (norm_sub_le_of_pos s p b _).trans ih
  have : ‖v - act ρ T v‖ ≤ ‖v‖ := norm_le_of_powers (U := 1 - act ρ T) (.sub .one s') fun m => by
    rw [← map_one (act ρ), ← map_sub, ← map_pow]
    refine norm_act_le (fun i j => h _ 1 fun v => ?_) v
    have := (PiLp.norm_apply_le _ i).trans (pow m (PiLp.single 2 j v))
    rw [act_apply, Fintype.sum_eq_single j fun _ n => by simp [n]] at this
    simpa using this
  have := pow_le_pow_left₀ (norm_nonneg _) this 2
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex] at this
  nlinarith

def gram (r : ι → n) (a b : Γ × ι →₀ ℂ) : Matrix n n (MonoidAlgebra ℂ Γ) :=
  b.sum fun y t => a.sum fun x s => .single (r x.2) (r y.2) (.single (x.1⁻¹ * y.1) (star s * t))

theorem inner_gram (u : ∀ γ v, ‖σ γ v‖ = ‖v‖) (r : ι → n) (a b v w) :
    ⟪v, act σ (gram r a b) w⟫ = ⟪row σ (fun i => v (r i)) a, row σ (fun i => w (r i)) b⟫ := by
  simp only [gram, row, linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
  simp only [inner_sum]; simp only [_root_.sum_inner]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have e (v w) : ⟪σ x.1 v, σ x.1 w⟫ = ⟪v, w⟫ := LinearIsometry.inner_map_map ⟨σ x.1, u _⟩ v w
  rw [inner_eq_sum, Fintype.sum_eq_single (r x.2) fun _ n => by simp [act_apply, n.symm], act_apply,
    Fintype.sum_eq_single (r y.2) fun _ n => by simp [n.symm], ← e]
  simp [inner_smul_left, inner_smul_right]; ring

end

attribute [local instance] piInner in
theorem Dominates.nonneg (h : Dominates σ ρ) (u : ∀ γ v, ‖σ γ v‖ = ‖v‖) {J : Type} [Fintype J] (c : J → ℝ) (a : J → Γ × ι →₀ ℂ)
    (p : ∀ F, 0 ≤ ∑ j, c j * ‖row σ F (a j)‖ ^ 2) (F) : 0 ≤ ∑ j, c j * ‖row ρ F (a j)‖ ^ 2 := by
  classical
  obtain ⟨n, _, r, v, e⟩ : ∃ (n : Type) (_ : Fintype n) (r : ι → n) (v : n → H), ∀ j, row ρ (fun i => v (r i)) (a j) = row ρ F (a j) := by
    let S := Finset.univ.biUnion fun j => (a j).support.image Prod.snd
    refine ⟨Option S, inferInstance, fun i => if m : i ∈ S then some ⟨i, m⟩ else none, (·.elim 0 (F ·)), fun j => ?_⟩
    simp only [row, linearCombination_apply]
    exact Finsupp.sum_congr fun x m => by simp [show x.2 ∈ S from Finset.mem_biUnion.2 ⟨j, by simp, Finset.mem_image_of_mem _ m⟩]
  let T := ∑ j, (c j : ℂ) • gram r (a j) (a j)
  have key {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {σ : Representation ℂ Γ E} (u : ∀ γ v, ‖σ γ v‖ = ‖v‖) :
      (act σ T).IsSymmetric ∧ ∀ v, (⟪v, act σ T v⟫).re = ∑ j, c j * ‖row σ (fun i => v (r i)) (a j)‖ ^ 2 := by
    have this (v w) : ⟪v, act σ T w⟫ = ∑ j, c j * ⟪row σ (fun i => v (r i)) (a j), row σ (fun i => w (r i)) (a j)⟫ := by
      simp only [T, map_sum, map_smul, LinearMap.sum_apply, _root_.inner_sum, LinearMap.smul_apply, inner_smul_right, inner_gram u]
    refine ⟨fun v w => by rw [← inner_conj_symm, this, this]; simp, fun v => ?_⟩
    simp only [this, Complex.re_sum, Complex.re_ofReal_mul, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
  have k := key (h.norm_eq u)
  simpa only [k.2, e] using h.matrix u (key u).1 k.1 (fun v => (p _).trans_eq ((key u).2 v).symm) (.toLp 2 v)

end ArthurParameters.Square
