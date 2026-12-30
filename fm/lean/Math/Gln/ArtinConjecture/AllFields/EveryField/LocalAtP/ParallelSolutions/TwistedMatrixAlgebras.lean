import Mathlib
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
open Function Matrix

structure TwistedMatrixAlgebra (R 𝒜 ν : Type) [CommRing R] [Ring 𝒜] [Algebra R 𝒜] [Fintype ν] [DecidableEq ν] where
  co : 𝒜 ≃ₗ[R] Matrix ν ν R
  c : ν → ν → ν → R
  one : co 1 = 1
  mul : ∀ x y i k, co (x * y) i k = ∑ m, c i m k * co x i m * co y m k

variable {R κ 𝒜 ν G V : Type} [CommRing R] [Field κ] [Ring 𝒜] [Fintype ν] [DecidableEq ν] [Group G] [AddCommGroup V]

section
variable (r : G →* 𝒜) (g : G) (m : 𝒜)
theorem can₁ : r g * r g⁻¹ = 1 := by simp [← map_mul]
theorem can₂ : r g⁻¹ * r g = 1 := by simp [← map_mul]
theorem can₃ : r g * (r g⁻¹ * m) = m := by rw [← mul_assoc, can₁, one_mul]
theorem can₄ : r g⁻¹ * (r g * m) = m := by rw [← mul_assoc, can₂, one_mul]
end

namespace TwistedMatrixAlgebra
section
variable [Algebra R 𝒜] (T : TwistedMatrixAlgebra R 𝒜 ν) (I : Set ν)
def E (i k : ν) : 𝒜 := T.co.symm (single i k 1)
def dg (l : ν → R) : 𝒜 := T.co.symm (diagonal l)
theorem co_E (i k a b) : T.co (T.E i k) a b = if i = a then if k = b then 1 else 0 else 0 := by simp [E, single_apply, ite_and]
theorem c_left (i k) : T.c i i k = 1 := by simpa [co_E, T.one] using (T.mul 1 (T.E i k) i k).symm
theorem c_right (i k) : T.c i k k = 1 := by simpa [co_E, T.one] using (T.mul (T.E i k) 1 i k).symm
theorem c_eq (i m k) : T.c i m k = T.co (T.E i m * T.E m k) i k := by simp [T.mul, co_E]
theorem c_assoc (k i a b) : T.c i a k * T.c a b k = T.c i a b * T.c i b k := by
  rw [mul_comm (T.c i a b)]
  simpa [T.mul, co_E] using congrArg (T.co · i k) (mul_assoc (T.E i a) (T.E a b) (T.E b k)).symm
theorem co_dg_mul (l x i k) : T.co (T.dg l * x) i k = l i * T.co x i k := by simp [T.mul, dg, diagonal_apply, c_left]
theorem co_mul_dg (l x i k) : T.co (x * T.dg l) i k = T.co x i k * l k := by simp [T.mul, dg, diagonal_apply, c_right]
theorem ext {x y} (h : ∀ i k, T.co x i k = T.co y i k) : x = y := T.co.injective (Matrix.ext h)

def off : Submodule R 𝒜 where
  carrier := {x | ∀ i k, (i ∈ I ↔ k ∈ I) → T.co x i k = 0}
  zero_mem' := by simp
  add_mem' a b i k h := by simp [a i k h, b i k h]
  smul_mem' _ _ a i k h := by simp [a i k h]
def e : 𝒜 := T.dg (I.indicator 1)
def idempotentOffBlockSubmodule : Submodule R 𝒜 := R ∙ T.e I ⊔ T.off I
def Split : Prop := ∀ i m k, (i ∈ I ↔ k ∈ I) → ¬ (i ∈ I ↔ m ∈ I) → T.c i m k = 0
def Nil : Prop := ∀ i k, i ≠ k → T.c i k i = 0

variable {T I} {m a b : 𝒜}
theorem mem_idempotentOffBlockSubmodule : m ∈ T.idempotentOffBlockSubmodule I ↔ ∃ a : R, m - a • T.e I ∈ T.off I := by
  simp [idempotentOffBlockSubmodule, Submodule.mem_sup, Submodule.mem_span_singleton, ← eq_sub_iff_add_eq']
theorem e_mem : T.e I ∈ T.idempotentOffBlockSubmodule I := mem_idempotentOffBlockSubmodule.2 ⟨1, by simp⟩
theorem co_e {i} (h : i ∈ I) : T.co (T.e I) i i = 1 := by simp [e, dg, h]
theorem Split.left (s : T.Split I) (h : m ∈ T.off I) (a) : a * m ∈ T.off I := fun i k e => (T.mul ..).trans <| Finset.sum_eq_zero fun j _ => by
  by_cases n : i ∈ I ↔ j ∈ I
  · rw [h j k (n.symm.trans e), mul_zero]
  · simp [s i j k e n]
theorem Split.right (s : T.Split I) (h : m ∈ T.off I) (a) : m * a ∈ T.off I := fun i k e => (T.mul ..).trans <| Finset.sum_eq_zero fun j _ => by
  by_cases n : i ∈ I ↔ j ∈ I
  · simp [h i j n]
  · simp [s i j k e n]
theorem Split.conj (s : T.Split I) (h : m ∈ T.idempotentOffBlockSubmodule I) (ba : b * a = 1) : b * (m * a) - m ∈ T.off I := by
  obtain ⟨t, h⟩ := mem_idempotentOffBlockSubmodule.1 h
  have : T.e I * a - a * T.e I ∈ T.off I := fun i k h => by by_cases n : k ∈ I <;> simp [e, co_dg_mul, co_mul_dg, h, n]
  convert s.left (add_mem (sub_mem (s.right h a) (s.left h a)) (Submodule.smul_mem _ t this)) b using 1
  simp only [mul_add, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ba, one_mul]; module
theorem Split.stable (s : T.Split I) (h : m ∈ T.idempotentOffBlockSubmodule I) (ba : b * a = 1) : b * (m * a) ∈ T.idempotentOffBlockSubmodule I :=
  (Submodule.sub_mem_iff_left _ h).1 (Submodule.mem_sup_right (s.conj h ba))
theorem Nil.diag (h : T.Nil) (x y i) : T.co (x * y) i i = T.co x i i * T.co y i i := by
  rw [T.mul, Fintype.sum_eq_single i fun k n => by simp [h i k n.symm], c_left, one_mul]
end

variable [Algebra κ 𝒜] {T : TwistedMatrixAlgebra κ 𝒜 ν} {I : Set ν} {a m : 𝒜}

theorem Nil.det (h : T.Nil) {w : ν → ν → κ} (hw : ∀ i a b, w i a * w a b = T.c i a b * w i b) (M : Matrix ν ν R)
    (z : ∀ i k, i ≠ k → w i k = 0 → M i k = 0) : M.det = ∏ i, M i i := by
  let lt (i k) := i ≠ k ∧ w i k ≠ 0
  have : IsTrans ν lt := ⟨fun i a b x y =>
    have := mul_ne_zero_iff.1 (hw i a b ▸ mul_ne_zero x.2 y.2); ⟨fun e => this.1 (e ▸ h i a x.1), this.2⟩⟩
  have : Std.Irrefl lt := ⟨fun _ h => h.1 rfl⟩
  rw [det_apply, Fintype.sum_eq_single 1 fun σ n => ?_]; · simp
  obtain ⟨i, m, min⟩ := (Finite.wellFounded_of_trans_of_irrefl lt).has_min {i | σ i ≠ i} (not_forall.1 fun e => n (Equiv.ext e))
  rw [Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ i) (z _ _ m (by_contra fun c => min (σ i) (σ.injective.ne m) ⟨m, c⟩)), smul_zero]

theorem Nil.col (h : T.Nil) {x : Matrix ν ν κ} (d : ∀ i, x i i ≠ 0) (k) (y : ν → κ) : ∃ v : ν → κ, ∀ i, ∑ m, T.c i m k * x i m * v m = y i := by
  have : IsUnit (of fun i m => T.c i m k * x i m) := by
    rw [isUnit_iff_isUnit_det, h.det (w := (T.c · · k)) (T.c_assoc k) _ fun i m _ e => by simp [e]]
    simp [c_left, Finset.prod_eq_zero_iff, d]
  exact (mulVec_surjective_iff_isUnit.2 this y).imp fun _ => congrFun

theorem Nil.exists_diag (h : T.Nil) (d : Injective fun i => T.co a i i) : ∃ u : 𝒜ˣ, u⁻¹.1 * (a * u) = T.dg fun i => T.co a i i := by
  have inv {x} (d : ∀ i, T.co x i i ≠ 0) : ∃ y, x * y = 1 := by
    choose v hv using fun k => h.col d k (T.co 1 · k)
    exact ⟨T.co.symm (of fun i k => v k i), T.ext fun i k => by simp [T.mul, hv]⟩
  have (k : ν) : ∃ v : ν → κ, v k = 1 ∧ ∀ i, ∑ m, T.c i m k * T.co a i m * v m = v i * T.co a k k := by
    obtain ⟨v, hv⟩ := h.col (x := T.co a + diagonal fun i => (1 : Matrix ν ν κ) i k - T.co a k k)
      (fun i => by rcases eq_or_ne i k with rfl | n; simp; simpa [n, add_neg_eq_zero] using d.ne n) k ((1 : Matrix ν ν κ) · k)
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      Fintype.sum_ite_eq, c_left, one_mul] at hv
    have one := hv k
    rw [Fintype.sum_eq_single k fun i n => by simp [h k i n.symm], c_left, one_apply_eq] at one
    have one : v k = 1 := by linear_combination one
    refine ⟨v, one, fun i => ?_⟩
    have : (1 : Matrix ν ν κ) i k * (v i - 1) = 0 := by by_cases e : i = k <;> simp [e, one]
    linear_combination hv i - this
  choose v one hv using this
  obtain ⟨u, hu⟩ := T.co.surjective (of fun i k => v k i)
  obtain ⟨y, e⟩ := inv (x := u) (by simp [hu, one])
  obtain ⟨z, e'⟩ := inv (x := y) fun i c => by simpa [e, T.one, c] using h.diag u y i
  obtain rfl := left_inv_eq_right_inv e e'
  exact ⟨⟨u, y, e, e'⟩, (Units.inv_mul_eq_iff_eq_mul _).2 (T.ext fun i k => by rw [co_mul_dg]; simp [T.mul, hu, hv])⟩

theorem Nil.eq_zero (h : T.Nil) (s : T.Split I) (d : Injective fun i => T.co a i i) (o : m ∈ T.off I) (c : m * a = a * m) : m = 0 := by
  obtain ⟨u, hu⟩ := h.exists_diag d
  suffices u⁻¹.1 * (m * u) = 0 by simpa
  have : u⁻¹.1 * (m * u) * (u⁻¹.1 * (a * u)) = u⁻¹.1 * (a * u) * (u⁻¹.1 * (m * u)) := by simp [mul_assoc, Commute.left_comm c]
  refine T.ext fun i k => ?_
  rw [map_zero, Matrix.zero_apply]
  rcases eq_or_ne i k with rfl | n
  · exact s.left (s.right o _) _ i i .rfl
  have := congrArg (T.co · i k) this
  simp only [hu, co_dg_mul, co_mul_dg] at this
  exact (mul_eq_mul_right_iff.1 (this.symm.trans (mul_comm _ _))).resolve_left (d.ne n)

theorem Nil.le_of_diag (h : T.Nil) (s : T.Split I) {V : Submodule κ 𝒜} (he : T.e I ∈ V) (x y : G → 𝒜) (xy : ∀ g, x g * y g = 1)
    (st : ∀ g, ∀ m ∈ V, x g * (m * y g) ∈ V ∧ y g * (m * x g) ∈ V) (big : ∀ i k, ∃ g, T.co (x g) i k ≠ 0) {l g₀} (hl : x g₀ = T.dg l)
    (sep : ∀ i k a b, i ≠ k → l i * l b = l a * l k → (a, b) = (i, k)) : T.idempotentOffBlockSubmodule I ≤ V := by
  have un (g i) : T.co (x g) i i ≠ 0 ∧ T.co (y g) i i ≠ 0 := mul_ne_zero_iff.1 (by rw [← h.diag, xy, T.one]; simp)
  have l0 (i) : l i ≠ 0 := by simpa [hl, dg] using (un g₀ i).1
  have hy : y g₀ = T.dg l⁻¹ := T.ext fun i k => mul_left_cancel₀ (l0 i) (by rw [← co_dg_mul, ← hl, xy, T.one]; simp [dg, diagonal_apply, one_apply, l0])
  have root {v i k} (m : v ∈ V) (n : i ≠ k) (ne : T.co v i k ≠ 0) : T.E i k ∈ V := by
    have (t : Finset (ν × ν)) : ∃ v ∈ V, T.co v i k ≠ 0 ∧ ∀ q ∈ t, q ≠ (i, k) → T.co v q.1 q.2 = 0 := by
      induction t using Finset.induction with
      | empty => exact ⟨v, m, ne, by simp⟩
      | insert q t _ ih =>
        obtain ⟨v, m, ne, z⟩ := ih
        simp only [Finset.forall_mem_insert]
        by_cases e : q = (i, k)
        · exact ⟨v, m, ne, absurd e, z⟩
        have f (a b) : T.co (x g₀ * (v * y g₀) - (l q.1 / l q.2) • v) a b = (l a / l b - l q.1 / l q.2) * T.co v a b := by
          simp [hl, hy, co_dg_mul, co_mul_dg]; ring
        refine ⟨_, sub_mem (st g₀ v m).1 (V.smul_mem (l q.1 / l q.2) m), ?_, fun _ => by rw [f]; simp, fun q a b => by rw [f, z q a b, mul_zero]⟩
        rw [f]; exact mul_ne_zero (fun c => e (sep i k _ _ n ((div_eq_div_iff (l0 _) (l0 _)).1 (sub_eq_zero.1 c)))) ne
    obtain ⟨v, m, ne, z⟩ := this .univ
    refine (V.smul_mem_iff ne).1 ((T.ext fun a b => ?_ : v = T.co v i k • T.E i k) ▸ m)
    by_cases e : i = a ∧ k = b
    · simp [E, e.1, e.2]
    · rw [z (a, b) (by simp) (by rintro ⟨⟩; simp at e)]; simp [E, e]
  refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 he) fun m o => ?_
  rw [show m = ∑ i, ∑ k, T.co m i k • T.E i k from T.co.injective (by simpa [E] using matrix_eq_sum_single (T.co m))]
  refine sum_mem fun i _ => sum_mem fun k _ => ?_
  by_cases n : i ∈ I ↔ k ∈ I
  · simp [o i k n]
  obtain ⟨g, ne⟩ := big i k
  have : Module.Finite κ 𝒜 := .equiv T.co.symm
  have := IsArtinianRing.of_finite κ 𝒜
  have : T.co ((x g * (T.e I * y g) - T.e I) * x g) i k ≠ 0 := by
    rw [sub_mul, mul_assoc, mul_assoc, _root_.mul_eq_one_comm.1 (xy g), mul_one]
    by_cases a : i ∈ I <;> by_cases b : k ∈ I <;> simp [a, b, e, co_dg_mul, co_mul_dg, ne] at n ⊢
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((T.mul ..).symm.trans_ne this)
  obtain ⟨c0, v0⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_mul hj)
  obtain ⟨g', ne⟩ := big j k
  refine V.smul_mem _ (root (st g' _ (root (sub_mem (st g _ he).1 he) (fun c : i = j => v0 (s.conj e_mem (xy g) i j (c ▸ .rfl))) v0)).2 (fun c => n (c ▸ .rfl)) ?_)
  simp [T.mul, co_E, c_left, c0, ne, un]

theorem Nil.exists_gen (h : T.Nil) (s : T.Split I) (r : G →* 𝒜) (sp : Submodule.span κ (Set.range r) = ⊤) {g₀}
    (ind : Injective fun a : ν → ℕ => ∏ i, T.co (r g₀) i i ^ a i) : ∃ e, (∀ m ∈ T.idempotentOffBlockSubmodule I, m * r g₀ = r g₀ * m → ∃ c : κ, m = c • e) ∧
      ∀ V : Submodule κ 𝒜, e ∈ V → (∀ g, ∀ m ∈ V, r g⁻¹ * (m * r g) ∈ V) → T.idempotentOffBlockSubmodule I ≤ V := by
  have sep (i k a b) (n : i ≠ k) (e : T.co (r g₀) i i * T.co (r g₀) b b = T.co (r g₀) a a * T.co (r g₀) k k) : (a, b) = (i, k) := by
    have := @ind (Pi.single i 1 + Pi.single b 1) (Pi.single a 1 + Pi.single k 1) (by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simpa [Pi.single_apply] using e)
    exact Prod.ext (by_contra fun (c : a ≠ i) => by simpa [n, c] using congrFun this i) (by_contra fun (c : b ≠ k) => by simpa [n, c] using congrFun this k)
  have d : Injective fun i => T.co (r g₀) i i := fun i k e => by_contra fun n => n (congrArg Prod.snd (sep i k i i n (congrArg _ e)))
  obtain ⟨u, hu⟩ := h.exists_diag d
  refine ⟨u * (T.e I * u⁻¹.1), fun m o c => (mem_idempotentOffBlockSubmodule.1 o).imp fun t o => sub_eq_zero.1 (h.eq_zero s d ?_ ?_), fun V he st m o => ?_⟩
  · convert sub_mem o (Submodule.smul_mem _ t (s.conj e_mem u.mul_inv)) using 1; module
  · refine Commute.sub_left c (.smul_left ?_ t)
    have : T.e I * (u⁻¹.1 * (r g₀ * u)) = u⁻¹.1 * (r g₀ * u) * T.e I := T.ext fun i k => by
      rw [hu, e, co_dg_mul, co_dg_mul]; simp [dg, diagonal_apply, mul_comm]
    simpa [commute_iff_eq, mul_assoc] using congrArg (u.1 * · * u⁻¹.1) this
  suffices T.idempotentOffBlockSubmodule I ≤ V.comap (LinearMap.mulLeft κ u.1 ∘ₗ LinearMap.mulRight κ u⁻¹.1) by simpa [mul_assoc] using this (s.stable o u.inv_mul)
  refine h.le_of_diag s he (fun g => u⁻¹.1 * (r g * u)) (fun g => u⁻¹.1 * (r g⁻¹ * u)) (by simp [mul_assoc, can₃])
    (fun g m v => ⟨by simpa [mul_assoc] using st g⁻¹ _ v, by simpa [mul_assoc] using st g _ v⟩) (fun i k => ?_) hu sep
  by_contra! z
  simpa [mul_assoc, co_E] using LinearMap.congr_fun (LinearMap.ext_on_range sp (g := 0)
    (f := entryLinearMap κ κ i k ∘ₗ T.co.toLinearMap ∘ₗ LinearMap.mulLeft κ u⁻¹.1 ∘ₗ LinearMap.mulRight κ u.1) z) (u * T.E i k * u⁻¹.1)
end TwistedMatrixAlgebra

open Polynomial in
theorem exists_divided [Algebra R 𝒜] (a : 𝒜) (P : R[X]) : ∃ Ψ : 𝒜 →ₗ[R] 𝒜,
    (∀ m, Ψ (a * m) = Ψ (m * a) + (aeval a P * m - m * aeval a P)) ∧ ∃ f : 𝒜 → 𝒜, ∀ m, Ψ m = aeval a P.derivative * m + (a * f m - f m * a) := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨0, by simp [Algebra.commutes], 0, by simp⟩
  | add P Q h h' =>
    obtain ⟨Ψ, x, f, y⟩ := h; obtain ⟨Ψ', x', f', y'⟩ := h'
    exact ⟨Ψ + Ψ', fun m => by simp only [LinearMap.add_apply, x, x', map_add]; noncomm_ring, f + f', fun m => by
      simp only [LinearMap.add_apply, y, y', map_add, Pi.add_apply]; noncomm_ring⟩
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc]
    generalize C c * X ^ n = P at h
    obtain ⟨Ψ, x, f, y⟩ := h
    refine ⟨LinearMap.mulRight R a ∘ₗ Ψ + LinearMap.mulLeft R (aeval a P), fun m => by simp [x]; noncomm_ring, fun m => a * f m - Ψ m, fun m => ?_⟩
    rw [mul_comm P]; simp [y]; noncomm_ring

structure Model [Algebra R 𝒜] [Module R V] (r : G →* 𝒜) (χ : G →* Rˣ) (𝔫 : Submodule R 𝒜) (π : Representation R G V) (ev : V →ₗ[R] 𝒜 →ₗ[R] R) : Prop where
  stable : ∀ g, ∀ m ∈ 𝔫, r g⁻¹ * (m * r g) ∈ 𝔫
  act : ∀ g x, ∀ m ∈ 𝔫, ev (π g x) m = χ g * ev x (r g⁻¹ * (m * r g))
  ext : ∀ {x y}, (∀ m ∈ 𝔫, ev x m = ev y m) → x = y
  onto : ∀ z : 𝒜 →ₗ[R] R, ∃ x, ∀ m ∈ 𝔫, ev x m = z m

theorem Model.fixed_iff [Algebra R 𝒜] [Module R V] {r : G →* 𝒜} {χ : G →* Rˣ} {π : Representation R G V} {ev} (M : Model r χ ⊤ π ev) {g x}
    (h : χ g = 1) : π g x = x ↔ ∀ m, ev x (r g * m) = ev x (m * r g) :=
  ⟨fun e m => by simpa [e, h, mul_assoc, can₄] using M.act g x (r g * m) trivial,
    fun e => M.ext fun m t => by rw [M.act g x m t, h, ← mul_assoc, ← e, can₃]; simp⟩

variable [Algebra κ 𝒜] [Module κ V] {r : G →* 𝒜} {χ : G →* κˣ} {𝔫 : Submodule κ 𝒜} {π : Representation κ G V} {ev : V →ₗ[κ] 𝒜 →ₗ[κ] κ}
  {Γ : Subgroup G} {z : G} {y : G → V}

theorem shift (coc : ∀ g h, y (g * h) = y g + π g (y h)) (x) :
    ∃ y' : G → V, (∀ g h, y' (g * h) = y' g + π g (y' h)) ∧ ∀ g, y' g = y g - (π g x - x) :=
  ⟨fun g => y g - (π g x - x), fun g h => by simp [coc]; abel, fun _ => rfl⟩

variable (nor : Γ.Normal) (one : ∀ g ∈ Γ, χ g = 1) (ne : (χ z : κ) ≠ 1) (cen : ∀ g, g * z * g⁻¹ * z⁻¹ ∈ Γ) (coc : ∀ g h, y (g * h) = y g + π g (y h))
include nor one ne cen coc

theorem Model.whole (M : Model r χ ⊤ π ev) (sp : Submodule.span κ (Set.range (r.comp Γ.subtype)) = ⊤) (van : ∀ g ∈ Γ, ev (y g) (r g) = 0) :
    ∃ x, ∀ g, π g x - x = y g := by
  have ind {P : 𝒜 → Prop} (mem : ∀ g ∈ Γ, P (r g)) (add : ∀ a b, P a → P b → P (a + b)) (smul : ∀ (c : κ) a, P a → P (c • a)) (a) : P a :=
    Submodule.span_induction (p := fun a _ => P a) (Set.forall_mem_range.2 fun g : Γ => mem g g.2) (by simpa using smul 0 _ (mem 1 Γ.one_mem))
      (fun a b _ _ => add a b) (fun c a _ => smul c a) (sp.ge trivial)
  have act (g x m) := M.act g x m trivial
  have div {g x} {v : V} (e : (χ z - 1 : κ) • v = π g x - x) : v = π g ((χ z - 1 : κ)⁻¹ • x) - (χ z - 1 : κ)⁻¹ • x := by
    rw [map_smul, ← smul_sub, ← e, inv_smul_smul₀ (sub_ne_zero.2 ne)]
  obtain ⟨β, hβ⟩ := ind (P := fun a => ∃ β : 𝒜 →ₗ[κ] κ, ∀ h ∈ Γ, β (r h) = -ev (y h) (r h * a))
    (fun g m => ⟨ev (y g) ∘ₗ LinearMap.mulLeft κ (r g), fun h n => eq_neg_of_add_eq_zero_left (by
      simpa [coc, act, one g m, mul_assoc, can₄] using van _ (mul_mem m n))⟩)
    (fun a b ⟨β, x⟩ ⟨β', x'⟩ => ⟨β' + β, fun h m => by simp [x h m, x' h m, mul_add]⟩) (fun c a ⟨β, x⟩ => ⟨c • β, fun h m => by simp [x h m]⟩) (r z)
  obtain ⟨x, hx⟩ := M.onto (β ∘ₗ LinearMap.mulLeft κ (r z⁻¹))
  obtain ⟨x, hx⟩ : ∃ x, ∀ g ∈ Γ, y g = π g x - x := by
    refine ⟨_, fun g mg => div (x := y z - (χ z : κ) • x) ?_⟩
    obtain ⟨k, mk, e⟩ : ∃ k ∈ Γ, k = z⁻¹ * g * z := ⟨_, nor.conj_mem' g mg z, rfl⟩
    have rk : r k = r z⁻¹ * r g * r z := by simp [e]
    have := ind (P := fun m => β (m * r g) + ev (y g) (r g * r z * m) = β (r k * m) + ev (y k) (r k * m * r z))
      (fun h mh => by
        rw [← map_mul r h g, ← map_mul r k h, hβ _ (mul_mem mh mg), hβ _ (mul_mem mk mh)]
        simp only [coc, map_add, LinearMap.add_apply, act, one h mh, one k mk, map_mul, mul_assoc, can₄, Units.val_one]
        simp only [rk, mul_assoc, can₃]; ring)
      (fun a b x y => by simp only [mul_add, add_mul, map_add]; linear_combination x + y)
      fun c a x => by simp only [mul_smul_comm, smul_mul_assoc, map_smul, ← smul_add, x]
    have a : (χ z : κ) • (y g + π g x - x) = π z (y k) := M.ext fun m _ => by
      have := this (r z⁻¹ * r g⁻¹ * m)
      simp only [rk, mul_assoc, can₃] at this
      simp [act, hx _ trivial, one g mg]; linear_combination this
    have b := congrArg y (show z * k = g * z by rw [e]; group)
    rw [coc, coc] at b
    rw [map_sub, map_smul]; linear_combination (norm := module) a + b
  obtain ⟨y', c', e⟩ := shift coc x
  have z0 {g} (m : g ∈ Γ) : y' g = 0 := by rw [e, hx g m, sub_self]
  suffices ∀ g, (χ z - 1 : κ) • y' g = π g (y' z) - y' z from
    ⟨x + (χ z - 1 : κ)⁻¹ • y' z, fun g => by rw [map_add, add_sub_add_comm, ← div (this g), e]; abel⟩
  have lf {k} (m : k ∈ Γ) (g) : y' (k * g) = y' g := by
    rw [show k * g = g * (g⁻¹ * k * g) by group, c', z0 (nor.conj_mem' k m g)]; simp
  intro g
  have tr := ind (P := fun a => ∀ m, ev (y' g) (a * m) = ev (y' g) (m * a)) (fun k m => (M.fixed_iff (one k m)).1 (by simpa [c', z0 m] using lf m g))
    (fun a b x y m => by simp only [mul_add, add_mul, map_add, x m, y m]) fun c a x m => by simp [x m]
  have a : π z (y' g) = (χ z : κ) • y' g := M.ext fun m _ => by rw [act, tr, mul_assoc, can₁]; simp
  have b := lf (cen g) (z * g)
  rw [show g * z * g⁻¹ * z⁻¹ * (z * g) = g * z by group, c', c', a] at b
  linear_combination (norm := module) -b

theorem Model.part [FiniteDimensional κ V] (M : Model r χ 𝔫 π ev) (sq : ∀ m, (r z - 1) * m * (r z - 1) = 0) {g₀ : Γ}
    (gen : ∃ e, (∀ m ∈ 𝔫, m * r g₀ = r g₀ * m → ∃ c : κ, m = c • e) ∧ ∀ V : Submodule κ 𝒜, e ∈ V → (∀ g : Γ, ∀ m ∈ V, r g.1⁻¹ * (m * r g) ∈ V) → 𝔫 ≤ V)
    (van : ∀ g ∈ Γ, ∃ m ∈ 𝔫, m ≠ 0 ∧ m * r g = r g * m ∧ ev (y g) m = 0) : ∃ x, ∀ g, π g x - x = y g := by
  obtain ⟨e, line, gen⟩ := gen
  have triv {k} (m : k ∈ Γ) (h : r k = 1) (x) : π k x = x := M.ext fun a n => by
    rw [M.act k x a n, one k m, h, show r k⁻¹ = 1 by simpa [h] using can₁ r k]; simp
  have van {g} (m : g ∈ Γ) (h : r g = r g₀) : e ∈ 𝔫 ∧ ev (y g) e = 0 := by
    obtain ⟨m, n, ne, c, z⟩ := van g m
    obtain ⟨c, rfl⟩ := line m n (h ▸ c)
    have := left_ne_zero_of_smul ne
    exact ⟨(𝔫.smul_mem_iff this).1 n, by simpa [this] using z⟩
  have ker {k} (m : k ∈ Γ) (h : r k = 1) : y k = 0 := M.ext fun a n => by
    have := gen (𝔫 ⊓ ⨅ (k ∈ Γ) (_ : r k = 1), LinearMap.ker (ev (y k)))
    simp only [SetLike.le_def, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at this
    rw [map_zero]
    refine (this ⟨(van g₀.2 rfl).1, fun k m h => ?_⟩ (fun g a v => ⟨M.stable g a v.1, fun k m h => ?_⟩) n).2 k m h
    · simpa [coc, triv m h, (van g₀.2 rfl).2] using (van (mul_mem m g₀.2) (by simp [h])).2
    have m' := nor.conj_mem k m g
    have h' : r (g * k * g.1⁻¹) = 1 := by simp [h, can₁]
    have := coc (g * k * g.1⁻¹) g
    rw [triv m' h', inv_mul_cancel_right, coc, add_comm, add_left_inj] at this
    simpa [← this, M.act _ _ a v.1] using v.2 _ m' h'
  obtain ⟨N, hN⟩ := add_left_surjective 1 (r z)
  simp only [← hN, add_sub_cancel_left, mul_assoc] at sq
  have s1 : N * N = 0 := by simpa using sq 1
  have s2 (m) : N * (N * m) = 0 := by rw [← mul_assoc, s1, zero_mul]
  have s3 (a b) : N * (a * (N * b)) = 0 := by simpa [mul_assoc] using congrArg (· * b) (sq a)
  have hN' : r z⁻¹ = 1 - N := left_inv_eq_right_inv (can₂ r z) (by simp [← hN, mul_sub, add_mul, s1])
  have inj {x} (h : π z x = x) : x = 0 := M.ext fun m n => by
    have a := M.act z x m n; have b := M.act z x _ (M.stable z m n)
    simp only [h, hN', ← hN, mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, mul_assoc, sq, s1, s2, mul_zero, sub_zero, add_zero, map_add, map_sub] at a b
    rw [map_zero]
    exact (mul_eq_zero.1 (show (χ z - 1 : κ) ^ 2 * ev x m = 0 by linear_combination (1 - (χ z : κ) - χ z) * a + χ z * b)).resolve_left
      (pow_ne_zero _ (sub_ne_zero.2 ne))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective (f := π z - 1) ((injective_iff_map_eq_zero _).2 fun x h => inj (sub_eq_zero.1 h)) (y z)
  obtain ⟨y', c', e⟩ := shift coc x
  have z0 : y' z = 0 := (e z).trans (sub_eq_zero.2 hx.symm)
  have step {g} (h : y' (g⁻¹ * z * g) = 0) : y' g = 0 := inj <| by
    have := c' g (g⁻¹ * z * g)
    rw [h, show g * (g⁻¹ * z * g) = z * g by group] at this
    simpa [c', z0] using this
  refine ⟨x, fun g => (sub_eq_zero.1 ((e g).symm.trans (step (step ?_)))).symm⟩
  have cm : r z * r (g⁻¹ * z * g) = r (g⁻¹ * z * g) * r z := by simp [← hN, mul_add, add_mul, mul_assoc, can₂, sq, s3]; abel
  generalize g⁻¹ * z * g = u at cm
  have m := cen u⁻¹
  rw [inv_inv] at m
  have h : r (u⁻¹ * z * u * z⁻¹) = 1 := by rw [map_mul, map_mul, map_mul, mul_assoc (r u⁻¹), cm, can₄, can₁]
  rw [← inv_mul_cancel_right (u⁻¹ * z * u) z, c', z0, e, ker m h, triv m h]; simp

end ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
