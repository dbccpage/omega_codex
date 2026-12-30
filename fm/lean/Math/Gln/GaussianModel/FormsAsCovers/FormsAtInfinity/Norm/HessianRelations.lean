import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open ExteriorAlgebra

variable {V A : Type*} [AddCommGroup V] [Module ℂ V] [CommRing A] [Algebra ℂ A]

theorem cancel_nat (k : ℕ) [NeZero k] {x : A} (h : (k : A) * x = 0) : x = 0 := by
  have e : (k : ℂ) • x = 0 := by simpa [Algebra.smul_def] using h
  exact (smul_eq_zero.1 e).resolve_left (NeZero.ne _)

theorem ι_swap (a b : V) (w : ExteriorAlgebra ℂ V) : ι ℂ a * (ι ℂ b * w) = -(ι ℂ b * (ι ℂ a * w)) := by
  rw [eq_neg_iff_add_eq_zero, ← mul_assoc, ← mul_assoc, ← add_mul, ι_add_mul_swap, zero_mul]

theorem ι_twice (a : V) (w : ExteriorAlgebra ℂ V) : ι ℂ a * (ι ℂ a * w) = 0 := by
  rw [← mul_assoc, ι_sq_zero, zero_mul]

theorem exists_even (B : V →ₗ[ℂ] V →ₗ[ℂ] A) (alt : B.IsAlt) (mid : ∀ a b c, B a b * B b c = 0) :
    ∃ Φ : ExteriorAlgebra ℂ V →ₗ[ℂ] A, Φ 1 = 1 ∧ (∀ a, Φ (ι ℂ a) = 0) ∧
      ∀ a b w, Φ (ι ℂ a * (ι ℂ b * w)) = B a b * Φ w := by
  let S : Submodule ℂ (A × (V →ₗ[ℂ] A)) :=
    { carrier := {p | ∀ a b, B b a * p.2 a = 0}
      zero_mem' := by simp
      add_mem' := fun {p q} h k a b => by simp [mul_add, h a b, k a b]
      smul_mem' := fun c p h a b => by simp [h a b] }
  let f : V →ₗ[ℂ] S →ₗ[ℂ] S := LinearMap.mk₂ ℂ
    (fun a p => ⟨(p.1.2 a, p.1.1 • B.flip a), fun b c => by
      simp only [LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
      linear_combination p.1.1 * mid c b a⟩)
    (fun _ _ _ => by ext <;> simp) (fun _ _ _ => by ext <;> simp)
    (fun _ _ _ => by ext <;> simp [add_mul]) fun _ _ _ => by ext <;> simp
  let F := lift ℂ (A := Module.End ℂ S) ⟨f, fun a => by
    ext p b
    · show p.1.1 * B a a = 0
      rw [alt a, mul_zero]
    · exact (mul_comm _ _).trans (p.2 a b)⟩
  have e (a) : F (ι ℂ a) = f a := lift_ι_apply ..
  let o : S := ⟨(1, 0), fun _ _ => mul_zero _⟩
  refine ⟨LinearMap.fst ℂ _ _ ∘ₗ S.subtype ∘ₗ F.toLinearMap.flip o, ?_, fun a => ?_, fun a b w => ?_⟩
  · show (F 1 o).1.1 = 1
    rw [map_one]; rfl
  · show (F _ o).1.1 = 0
    rw [e]; rfl
  · show (F _ o).1.1 = _ * (F w o).1.1
    rw [map_mul, map_mul, e, e, mul_comm (B a b)]; rfl

theorem exists_koszul [FiniteDimensional ℂ V] (K : Submodule ℂ V)
    (Θ : V →ₗ[ℂ] ExteriorAlgebra ℂ V →ₗ[ℂ] A) (h : ∀ k ∈ K, ∀ w, Θ k (ι ℂ k * w) = 0) :
    ∃ Ψ : ExteriorAlgebra ℂ V →ₗ[ℂ] A, ∀ k ∈ K, ∀ w, Ψ (ι ℂ k * w) = Θ k w := by
  classical
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian K
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    rw [Finset.coe_insert] at h ⊢
    have le := Submodule.span_mono (R := ℂ) (Set.subset_insert a s)
    obtain ⟨Ψ, e⟩ := ih fun k m => h k (le m)
    by_cases m : a ∈ Submodule.span ℂ (s : Set V)
    · rw [Submodule.span_insert_eq_span m]; exact ⟨Ψ, e⟩
    obtain ⟨ψ, ne, z⟩ := Submodule.exists_le_ker_of_notMem m
    have ma : a ∈ Submodule.span ℂ (insert a (s : Set V)) := Submodule.subset_span (.inl rfl)
    let c : Module.End ℂ (ExteriorAlgebra ℂ V) := CliffordAlgebra.contractLeft ((ψ a)⁻¹ • ψ)
    have hc (k w) : c (ι ℂ k * w) = ((ψ a)⁻¹ * ψ k) • w - ι ℂ k * c w :=
      CliffordAlgebra.contractLeft_ι_mul ..
    let Ψ' := Ψ + (Θ a - Ψ ∘ₗ LinearMap.mulLeft ℂ (ι ℂ a)) ∘ₗ c
    have d (w) : Ψ' w = Ψ w + (Θ a (c w) - Ψ (ι ℂ a * c w)) := rfl
    have p (w) : Ψ' (ι ℂ a * w) = Θ a w := by
      rw [d, hc, inv_mul_cancel₀ ne, one_smul, mul_sub, ι_twice, map_sub, h a ma]; simp
    have q (k) (m : k ∈ Submodule.span ℂ (s : Set V)) (w) : Ψ' (ι ℂ k * w) = Θ k w := by
      have t := h (a + k) (add_mem ma (le m)) (c w)
      simp only [map_add, add_mul, LinearMap.add_apply, h a ma, h k (le m)] at t
      rw [d, hc, show ψ k = 0 from z m, mul_zero, zero_smul, zero_sub, mul_neg, ι_swap a k, neg_neg,
        e k m, e k m, map_neg]
      linear_combination -t
    refine ⟨Ψ', fun k m w => ?_⟩
    obtain ⟨t, k, mk, rfl⟩ := Submodule.mem_span_insert.1 m
    simp only [map_add, map_smul, add_mul, smul_mul_assoc, p, q k mk, LinearMap.add_apply,
      LinearMap.smul_apply]

structure Phase (V : Type*) [AddCommGroup V] [Module ℂ V] where
  (l m : V →ₗ[ℂ] ℂ)
  (e f : V)
  le : l e = 1
  me : m e = 0
  lf : l f = 0
  mf : m f = 1

variable (P : Phase V)

theorem Phase.eq_zero (B : V →ₗ[ℂ] V →ₗ[ℂ] A) (alt : B.IsAlt)
    (h : ∀ c d, P.l c = 0 → P.m d = 0 → B c d = 0) (c d : V) : B c d = 0 := by
  have s (c : V) : ∃ (x y : ℂ) (k : V), P.l k = 0 ∧ P.m k = 0 ∧ c = k + x • P.e + y • P.f :=
    ⟨P.l c, P.m c, c - P.l c • P.e - P.m c • P.f, by simp [P.le, P.lf], by simp [P.me, P.mf], by abel⟩
  obtain ⟨x, y, c, lc, mc, rfl⟩ := s c
  obtain ⟨x', y', d, ld, md, rfl⟩ := s d
  have h' (c d) (p : P.m c = 0) (q : P.l d = 0) : B c d = 0 := by rw [← alt.neg, h d c q p, neg_zero]
  simp [h c d lc md, h c _ lc P.me, h' c _ mc P.lf, h' _ d P.me ld, h _ d P.lf md, h _ _ P.lf P.me,
    h' _ _ P.me P.lf, alt P.e, alt P.f]

theorem Phase.exists_maps [FiniteDimensional ℂ V] (B : V →ₗ[ℂ] V →ₗ[ℂ] A) (alt : B.IsAlt)
    (L₁ L₂ : V →ₗ[ℂ] A) (sq : ∀ a b, P.l a + P.m b = 0 → B a b ^ 2 = 0)
    (mix : ∀ a b, P.l a + P.m b = 0 → (L₁ a + L₂ b) * B a b = 0) :
    ∃ Φ Ψ₁ Ψ₂ : ExteriorAlgebra ℂ V →ₗ[ℂ] A, Φ 1 = 1 ∧
      (∀ k, P.l k = 0 → ∀ w, Ψ₁ (ι ℂ k * w) = L₁ k * Φ w) ∧ (∀ k, P.m k = 0 → ∀ w, Ψ₂ (ι ℂ k * w) = L₂ k * Φ w) ∧
      (∀ a b w, Φ (ι ℂ a * (ι ℂ b * w)) = B a b * Φ w) ∧ ∀ a b, P.l a + P.m b = 0 → ∀ c d w,
        Ψ₁ (ι ℂ a * (ι ℂ c * (ι ℂ d * w))) + Ψ₂ (ι ℂ b * (ι ℂ c * (ι ℂ d * w))) =
          (L₁ a + L₂ b) * (B c d * Φ w) := by
  have sq' (a b) : B a b ^ 2 = 0 := by
    by_cases p : P.l b = 0
    · by_cases q : P.m a = 0
      · rw [← alt.neg, neg_sq, sq b a (by rw [p, q, add_zero])]
      · simpa [alt a] using sq a (b - ((P.l a + P.m b) / P.m a) • a) (by simp [q])
    · simpa [alt b] using sq (a - ((P.l a + P.m b) / P.l b) • b) b (by simp [p])
  obtain ⟨Φ, one, odd, two⟩ := exists_even B alt fun a b c => cancel_nat 2 (by
    have t := sq' b (a + c)
    rw [map_add] at t
    rw [← alt.neg b a]
    linear_combination sq' b a + sq' b c - t)
  have k₁ (a) (h : P.l a = 0) (d) : L₁ a * B a d = 0 := by
    obtain ⟨x, e⟩ : ∃ x, P.l x = -P.m d := ⟨-P.m d • P.e, by simp [P.le]⟩
    have p := mix (x + a) d (by simp [e, h])
    have q := mix (x - a) d (by simp [e, h])
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at p q
    exact cancel_nat 2 (by linear_combination p + q - 2 * mix x d (by simp [e]))
  have k₂ (a) (h : P.m a = 0) (d) : L₂ a * B d a = 0 := by
    obtain ⟨x, e⟩ : ∃ x, P.m x = -P.l d := ⟨-P.l d • P.f, by simp [P.mf]⟩
    have p := mix d (x + a) (by simp [e, h])
    have q := mix d (x - a) (by simp [e, h])
    simp only [map_add, map_sub] at p q
    exact cancel_nat 2 (by linear_combination p + q - 2 * mix d x (by simp [e]))
  have kos (l : V →ₗ[ℂ] ℂ) (L : V →ₗ[ℂ] A) (h : ∀ a, l a = 0 → ∀ d, L a * B a d = 0) :
      ∃ Ψ : ExteriorAlgebra ℂ V →ₗ[ℂ] A, ∀ k, l k = 0 → ∀ w, Ψ (ι ℂ k * w) = L k * Φ w := by
    refine exists_koszul (LinearMap.ker l) ((LinearMap.mul ℂ A).compl₁₂ L Φ) fun k m w => ?_
    show L k * Φ _ = 0
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r => rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, odd]; simp
    | add x y p q => rw [mul_add, map_add, mul_add, p, q, add_zero]
    | ι_mul w d _ => erw [two, ← mul_assoc, h k m, zero_mul]
  obtain ⟨Ψ₁, e₁⟩ := kos P.l L₁ k₁
  obtain ⟨Ψ₂, e₂⟩ := kos P.m L₂ fun a h d => by rw [← alt.neg, mul_neg, k₂ a h, neg_zero]
  refine ⟨Φ, Ψ₁, Ψ₂, one, e₁, e₂, two, fun a b h c d w => sub_eq_zero.1 ?_⟩
  refine P.eq_zero (LinearMap.mk₂ ℂ (fun c d => Ψ₁ (ι ℂ a * (ι ℂ c * (ι ℂ d * w))) +
    Ψ₂ (ι ℂ b * (ι ℂ c * (ι ℂ d * w))) - (L₁ a + L₂ b) * (B c d * Φ w)) ?_ ?_ ?_ ?_) (fun c => ?_)
    (fun c d p q => ?_) c d
  · intros; simp only [map_add, add_mul, mul_add, LinearMap.add_apply]; ring
  · intros; simp only [map_smul, smul_mul_assoc, mul_smul_comm, LinearMap.smul_apply, smul_sub, smul_add]
  · intros; simp only [map_add, add_mul, mul_add]; ring
  · intros; simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
  · simp [ι_twice, alt c]
  · have r := mix (a + c) (b + d) (by simpa [p, q])
    have s := mix (a + c) b (by simpa [p])
    have t := mix a (b + d) (by simpa [q])
    simp only [map_add, LinearMap.add_apply] at r s t
    rw [LinearMap.mk₂_apply, ι_swap a c, map_neg, e₁ c p, two, ι_swap c d, mul_neg, ι_swap b d, neg_neg,
      e₂ d q, two, ← alt.neg c b]
    linear_combination Φ w * (s + t - r - mix a b h + k₁ c p d + k₂ d q c)

end FormsAsCovers.Infinity.Norm
