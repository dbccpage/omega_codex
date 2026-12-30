import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.DifferentialsHyperplane

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Complex TensorProduct
open Newton hiding mul
open scoped ComplexConjugate

variable {n : ℕ} {x : Point n} {a b : Idx n → ℂ}

inductive Size (S : Set (Idx n → ℂ)) (k : ℕ) : ExteriorFockSpace (Idx n) → ℝ → Prop
  | zero : Size S k 0 0
  | prod (c : ℂ) (v : List (Idx n → ℂ)) : v.length = k → (∀ a ∈ v, a ∈ S) → Size S k (c • v.foldr (by₁ · ·) exteriorUnit) ‖c‖
  | add {v w a b c} : Size S k v a → Size S k w b → a + b ≤ c → Size S k (v + w) c

theorem Size.nonneg {S : Set (Idx n → ℂ)} {k w c} (h : Size S k w c) : 0 ≤ c := by induction h <;> first | positivity | linarith

theorem Size.mono {S S' : Set (Idx n → ℂ)} {k w c} (h : Size S k w c) (l : S ⊆ S') : Size S' k w c := by
  induction h with
  | zero => exact .zero
  | prod c v e m => exact .prod c v e fun a k => l (m a k)
  | add _ _ le p q => exact p.add q le

theorem by₁_twice (a : Idx n → ℂ) (w) : by₁ a (by₁ a w) = 0 := by
  rw [by₁_apply]
  simp only [by₁_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, sum_wedge_wedge]
  simp [by₂, mul_comm]

def quat : (Idx n → ℂ) →ₗ⋆[ℂ] Idx n → ℂ where
  toFun v := Sum.elim (fun a => -conj (v (.inr a))) fun a => conj (v (.inl a))
  map_add' _ _ := by ext (a | a) <;> simp [add_comm]
  map_smul' _ _ := by ext (a | a) <;> simp

@[simp] theorem quat_quat : quat (quat a) = -a := by ext (a | a) <;> simp [quat]

theorem derL_true_eq_quat (f : Fn n) : derivLinearMap x true f = quat (derivLinearMap x false f) := by ext (a | a) <;> simp [quat, derivLinearMap, conj_der, conj_complexify₂, sign]

theorem quat_mem (h : a ∈ horizontal x) : quat a ∈ horizontal x := mem_horizontal.2 fun e => by
  have := congrArg conj (mem_horizontal.1 h !e)
  cases e <;> simpa [quat, idx, -Fintype.sum_sum_type] using this

theorem dil_quat : dil x true (quat a) = conj (dil x false a) := by simp [dil, quat, idx]

theorem cross_smul (c : ℂ) : cross (c • a) (quat (c • a)) = ‖c‖ ^ 2 • cross a (quat a) := by
  rw [quat.map_smulₛₗ, map_smul, map_smul, LinearMap.smul_apply, smul_smul, conj_mul', ← ofReal_pow, Complex.coe_smul]

variable {i k : Fin n} (hi : x.2.1 i ≠ 0) (hk : x.2.2 k ≠ 0)
include hi hk

theorem exists_derL (h : a ∈ horizontal x) (r : conj (dil x false a) = dil x false a) : ∃ f, derivLinearMap x false f = a := by
  obtain ⟨f, g, (p : a = derivLinearMap x false f + I • derivLinearMap x false g), (q : quat a = derivLinearMap x true f + I • derivLinearMap x true g)⟩ :=
    (symbols hi hk).exists_pair (mem_span hi hk h (quat_mem h) (by rw [dil_quat, r]))
  have q := congrArg quat q
  simp only [derL_true_eq_quat, map_add, quat.map_smulₛₗ, quat_quat, conj_I] at q
  exact ⟨f, by linear_combination (norm := module) (2⁻¹ : ℂ) • (q - p)⟩

theorem exists_square (h : a ∈ horizontal x) : ∃ f, cross (derivLinearMap x false f) (derivLinearMap x true f) = cross a (quat a) := by
  obtain ⟨c, one, e⟩ := Complex.exists_norm_eq_mul_self (dil x false a)
  obtain ⟨f, e⟩ := exists_derL hi hk (Submodule.smul_mem _ c h) (by rw [map_smul, smul_eq_mul, ← e, conj_ofReal])
  exact ⟨f, by rw [derL_true_eq_quat, e, cross_smul, one]; simp⟩

omit hi hk

attribute [-instance] Module.complexToReal Algebra.complexToReal

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {u v : ℂ ⊗[ℝ] A} {s t : ℝ}

def realOf : ℂ ⊗[ℝ] A →ₗ[ℝ] A := TensorProduct.lift (LinearMap.lsmul ℝ A ∘ₗ reLm)

@[simp] theorem realOf_tmul (c : ℂ) (a : A) : realOf (c ⊗ₜ a) = c.re • a := rfl

def Within (u : ℂ ⊗[ℝ] A) (s : ℝ) : Prop := ∀ c : ℂ, ‖realOf (c • u)‖ ≤ ‖c‖ * s

theorem within_real {a : A} (h : ‖a‖ ≤ s) : Within (1 ⊗ₜ a) s := fun c => by
  simpa [smul_tmul', norm_smul] using mul_le_mul (abs_re_le_norm c) h (norm_nonneg _) (norm_nonneg _)

theorem Within.add (h : Within u s) (k : Within v t) : Within (u + v) (s + t) := fun c => by
  rw [smul_add, map_add, mul_add]; exact norm_add_le_of_le (h c) (k c)

theorem Within.smul (h : Within u s) (d : ℂ) : Within (d • u) (‖d‖ * s) := fun c => by simpa [mul_smul, mul_assoc] using h (c * d)

theorem Within.congr (h : Within u s) (e : v = u) (l : s ≤ t) : Within v t := fun c => e ▸ (h c).trans (by gcongr)

theorem Within.mul (h : Within u s) (k : Within v t) : Within (u * v) (2 * s * t) := fun c => by
  have e (u v : ℂ ⊗[ℝ] A) : realOf (u * v) = realOf u * realOf v - realOf (I • u) * realOf (I • v) := by
    induction u with
    | add _ _ p q => simp only [add_mul, smul_add, map_add, p, q]; ring
    | tmul c a => induction v with
      | add _ _ p q => simp only [mul_add, smul_add, map_add, p, q]; ring
      | tmul d b => simp [smul_tmul']; module
  rw [← smul_mul_assoc, e, smul_smul]
  exact (norm_sub_le_of_le (norm_mul_le_of_le (h c) (by simpa using k 1)) (norm_mul_le_of_le (h _) (k I))).trans_eq (by simp; ring)

include hi hk in
theorem Symbols.Maps.size_le {cl L : Fn n → A} (M : (symbols hi hk).Maps (fun h => (1 : ℂ) ⊗ₜ[ℝ] cl h) fun h => 1 ⊗ₜ L h)
    (S : ℕ → Set (Idx n → ℂ)) {K : ℝ} (one : 1 ≤ K) (unit : ‖(1 : A)‖ ≤ 1) (mem : ∀ j, ∀ a ∈ S j, a ∈ horizontal x ∧ quat a ∈ S j)
    (comb : ∀ j, ∀ a ∈ S j, ∀ b ∈ S j, ∀ c d : ℂ, ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → c • a + d • b ∈ S (j + 1))
    (hcl : ∀ a ∈ S 1, ∃ q, hessianLinearMap x q = cross a (quat a) ∧ ‖cl q‖ ≤ K) (hL : ∀ f, derivLinearMap x false f ∈ S 2 → ‖L f‖ ≤ K) (m w c) :
    (Size (S 0) (2 * m) w c → ‖realOf (M.Φ w)‖ ≤ c * (2 * K) ^ m) ∧
    (Size (S 0) (2 * m + 3) w c → ‖realOf (M.Ψ₁ w)‖ ≤ c * (2 * K) ^ (m + 2) ∧ ‖realOf (M.Ψ₂ w)‖ ≤ c * (2 * K) ^ (m + 2)) := by
  have pair {a b} (p : a ∈ S 0) (q : b ∈ S 0) : Within (M.B a b) K := by
    have r (c : ℂ) (l : ‖c‖ ≤ 1) : Within (M.B (a + c • quat b) (quat (a + c • quat b))) K := by
      have s := one_smul ℂ a ▸ comb 0 a p _ (mem 0 b q).2 1 c (by simp) l
      obtain ⟨q, e, l⟩ := hcl _ s
      exact (within_real l).congr (M.pair q _ (mem _ _ s).1 _ (quat_mem (mem _ _ s).1) e) le_rfl
    refine ((((r 1 (by simp)).smul (-4⁻¹)).add ((r (-1) (by simp)).smul 4⁻¹)).add
      (((r I (by simp)).smul (-I / 4)).add ((r (-I) (by simp)).smul (I / 4)))).congr ?_ (by simp; linarith)
    simp only [map_add, quat.map_smulₛₗ, map_smul, quat_quat, map_neg, LinearMap.add_apply, LinearMap.smul_apply]
    match_scalars <;> apply Complex.ext <;> norm_num
  have even (m) (v : List _) (e : v.length = 2 * m) (s : ∀ a ∈ v, a ∈ S 0) : Within (M.Φ (v.foldr (by₁ · ·) exteriorUnit)) ((2 * K) ^ m) := by
    induction m generalizing v with
    | zero => rw [List.length_eq_zero_iff.1 e]; exact (within_real unit).congr (M.even []) (pow_zero _).ge
    | succ m ih =>
      obtain _ | ⟨a, _ | ⟨b, v⟩⟩ := v <;> simp only [List.length, List.forall_mem_cons] at e s <;> try omega
      exact ((pair s.1 s.2.1).mul (ih v (by omega) s.2.2)).congr (M.two ..) (pow_succ' ..).ge
  have line {a} (p : a ∈ S 1) (z : dil x false a = 0) : Within (M.L₁ a) K ∧ Within (M.L₂ (quat a)) K := by
    have r (c : ℂ) (l : ‖c‖ ≤ 1) : Within (c • M.L₁ a + conj c • M.L₂ (quat a)) K := by
      obtain ⟨f, e⟩ := exists_derL hi hk (Submodule.smul_mem _ c (mem _ _ p).1) (by simp [z])
      have : M.L₁ (derivLinearMap x false f) + M.L₂ (derivLinearMap x true f) = _ := M.line f
      rw [derL_true_eq_quat, e, quat.map_smulₛₗ, map_smul, map_smul] at this
      exact (within_real (hL f (by simpa [e] using comb 1 a p a p c 0 l))).congr this le_rfl
    constructor
    on_goal 1 => refine (((r 1 (by simp)).smul 2⁻¹).add ((r I (by simp)).smul (-I / 2))).congr ?_ (by simp; linarith)
    on_goal 2 => refine (((r 1 (by simp)).smul 2⁻¹).add ((r I (by simp)).smul (I / 2))).congr ?_ (by simp; linarith)
    all_goals match_scalars <;> apply Complex.ext <;> norm_num
  have sum {Ψ : ExteriorFockSpace (Idx n) →ₗ[ℂ] ℂ ⊗[ℝ] A} {k j} (s : Size (S 0) k w c)
      (h : ∀ v : List _, v.length = k → (∀ a ∈ v, a ∈ S 0) → Within (Ψ (v.foldr (by₁ · ·) exteriorUnit)) ((2 * K) ^ j)) :
      ‖realOf (Ψ w)‖ ≤ c * (2 * K) ^ j := by
    induction s with
    | zero => simp
    | prod c v e m => rw [map_smul]; exact h v e m c
    | add _ _ le p q =>
      rw [map_add, map_add]
      exact (norm_add_le_of_le p q).trans (by rw [← add_mul]; gcongr)
  have odd (Ψ : ExteriorFockSpace (Idx n) →ₗ[ℂ] ℂ ⊗[ℝ] A) (l : (Idx n → ℂ) →ₗ[ℂ] ℂ)
      (h : ∀ a ∈ S 1, l a = 0 → ∃ u, Within u K ∧ ∀ w, Ψ (by₁ a w) = u * M.Φ w) (v : List _) (e : v.length = 2 * m + 3) (s : ∀ a ∈ v, a ∈ S 0) :
      Within (Ψ (v.foldr (by₁ · ·) exteriorUnit)) ((2 * K) ^ (m + 2)) := by
    obtain _ | ⟨a, _ | ⟨b, v⟩⟩ := v <;> simp only [List.length, List.forall_mem_cons] at e s <;> try omega
    have r {a b} (p : a ∈ S 0) (q : b ∈ S 0) (le : ‖l a‖ ≤ ‖l b‖) : Within (Ψ (by₁ a (by₁ b (v.foldr (by₁ · ·) exteriorUnit)))) ((2 * K) ^ (m + 2)) := by
      obtain ⟨u, k, eq⟩ := h _ (comb 0 a p b q 1 (-(l a / l b)) (by simp) (by simpa using div_le_one_of_le₀ le (norm_nonneg _))) (by
        by_cases z : l b = 0
        · simpa [z] using le
        · simp [z])
      refine (k.mul (even (m + 1) (b :: v) (by simp; omega) (List.forall_mem_cons.2 ⟨q, s.2.2⟩))).congr ?_ (pow_succ' ..).ge
      simp [← eq, by₁_twice]
    refine (le_total ‖l a‖ ‖l b‖).elim (r s.1 s.2.1) fun le => ((r s.2.1 s.1 le).smul (-1)).congr ?_ (by simp)
    simpa [by₁_twice, eq_neg_iff_add_eq_zero, add_comm] using congrArg Ψ (by₁_twice (a + b) (v.foldr (by₁ · ·) exteriorUnit))
  refine ⟨fun s => sum s (even m), fun s => ⟨sum s (odd _ (dil x false) fun a p z => ⟨_, (line p z).1, M.odd₁ a (mem _ _ p).1 z⟩),
    sum s (odd _ (dil x true) fun a p z => ⟨_, ?_, M.odd₂ a (mem _ _ p).1 (neg_eq_zero.2 z)⟩)⟩⟩
  simpa using (line (mem _ _ p).2 ((map_eq_zero (starRingEnd ℂ)).1 (by simp [← dil_quat, z]))).2.smul (-1)

end FormsAsCovers.Infinity.Norm
