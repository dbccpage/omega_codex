import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Module

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

namespace MinimalModel

theorem mem_span_iff {n : ℕ} {x : Fin n → B} {s : B} :
    s ∈ Ideal.span (Set.range x) ↔ ∃ v, v ⬝ᵥ x = s :=
  Ideal.mem_span_range_iff_exists_fun

theorem exists_kernel [IsLocalRing A] {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W]
    [Module A W] [Free A V] [Module.Finite A V] [Free A W] [Module.Finite A W] (θ : V →ₗ[A] W)
    (hθ : Function.Surjective θ) {d : ℕ} (hd : finrank A V = d + finrank A W) :
    ∃ (i : (Fin d → A) →ₗ[A] V) (ρ : V →ₗ[A] Fin d → A), (∀ c, θ (i c) = 0) ∧ (∀ c, ρ (i c) = c) ∧
      ∀ v, θ v = 0 → i (ρ v) = v := by
  obtain ⟨s, hs⟩ := θ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hθ)
  obtain ⟨e, he, -⟩ := θ.exact_subtype_ker_map.splitSurjectiveEquiv (Submodule.injective_subtype _) ⟨s, hs⟩
  let ρ : V →ₗ[A] LinearMap.ker θ := LinearMap.fst A _ _ ∘ₗ e.toLinearMap
  have hρ' : ρ ∘ₗ (LinearMap.ker θ).subtype = .id := by rw [he]; ext; simp [ρ]
  have hρ (v : LinearMap.ker θ) : ρ v = v := LinearMap.congr_fun hρ' v
  have : Projective A (LinearMap.ker θ) := .of_split _ _ hρ'
  have : Module.Finite A (LinearMap.ker θ) := .of_surjective ρ fun v => ⟨v, hρ v⟩
  have : Free A (LinearMap.ker θ) := free_of_flat_of_isLocalRing
  have b := (finBasisOfFinrankEq A (LinearMap.ker θ) (n := d)
    (by rw [e.finrank_eq, finrank_prod] at hd; omega)).equivFun
  exact ⟨(LinearMap.ker θ).subtype ∘ₗ b.symm.toLinearMap, b.toLinearMap ∘ₗ ρ, fun c => (b.symm c).2,
    fun c => by simp [hρ], fun v hv => by simp [hρ ⟨v, hv⟩]⟩

end MinimalModel

open MinimalModel in
theorem exists_minimalModel [IsLocalRing A] [IsDomain B] {p r n : ℕ} (hp : 0 < p) (hn : n = r + 2)
    {x : B} (e : Basis (Fin p) A B) (he : ∀ i, e i = x ^ (i : ℕ)) (hx₁ : x ≠ 1) {u : A}
    (hu : algebraMap A B u = x ^ p) {I : Ideal B} (hx : x - 1 ∈ I) {α β : Fin n → B}
    (hα : Ideal.span (Set.range α) = I) (hβ : Ideal.span (Set.range β) = I) (hαβ : α ⬝ᵥ β = 0) :
    ∃ (a b : Fin (p * r + 2) → A) (i : (Fin (p * r + 2) → A) →ₗ[A] Fin n → B),
      Ideal.span (Set.range a) = I.comap (algebraMap A B) ∧
      Ideal.span (Set.range b) = I.comap (algebraMap A B) ∧
      (∀ c, i c ⬝ᵥ β = algebraMap A B (c ⬝ᵥ b)) ∧
      (∀ v, v ⬝ᵥ β = 0 → ∃ (c : _) (s : B), i c = v + s • α) ∧
      ∀ c, (∃ s : B, i c = s • α) ↔ ∃ s : A, c = s • a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hp
  have := Free.of_basis e
  have := Module.Finite.of_basis e
  let head := e.coord 0
  let tail : B →ₗ[A] Fin m → A := LinearMap.pi fun i => e.coord i.succ
  have alg (s : A) : algebraMap A B s = s • e 0 := by simp [he, Algebra.smul_def]
  have head_alg (s : A) : head (algebraMap A B s) = s := by simp [alg, head]
  have tail_alg (s : A) : tail (algebraMap A B s) = 0 := by ext; simp [alg, tail]
  have alg_head (s : B) (h : tail s = 0) : algebraMap A B (head s) = s :=
    e.ext_elem (Fin.cases (head_alg _) fun i => congrFun ((tail_alg _).trans h.symm) i)
  have div (s : B) : ∃ a t, s = algebraMap A B a + t * (x - 1) := by
    refine ⟨∑ i, e.repr s i, ∑ i : Fin (m + 1), e.repr s i • ∑ k ∈ .range i, x ^ k, ?_⟩
    conv_lhs => rw [← e.sum_repr s]
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, geom_sum_mul, he, Algebra.smul_def, Algebra.smul_def]
    ring
  have onto (w : Fin m → A) : ∃ t, tail (t * (x - 1)) = w := by
    obtain ⟨a, t, h⟩ := div (e.equivFun.symm (Fin.cons 0 w))
    refine ⟨t, ?_⟩
    rw [← zero_add (tail _), ← tail_alg a, ← map_add, ← h]
    exact funext fun i => (e.coord_equivFun_symm _ _).trans (by simp)
  obtain ⟨N, head_N, hN⟩ : ∃ N, head N = 1 ∧ N * (x - 1) = algebraMap A B (u - 1) :=
    ⟨∑ i, e i, by simp [head, Finsupp.single_apply], by
      simp only [he, ← Finset.sum_range (x ^ ·), geom_sum_mul, map_sub, hu, map_one]⟩
  have hN₀ : N ≠ 0 := by rintro rfl; simp at head_N
  have eq_N (s : B) (h : tail (s * (x - 1)) = 0) : s = head s • N := by
    have h₁ : (u - 1) • s = head (s * (x - 1)) • N := by
      rw [Algebra.smul_def, Algebra.smul_def, alg_head _ h, ← hN]; ring
    have h₂ := congrArg head h₁
    rw [map_smul, map_smul, head_N, smul_eq_mul, smul_eq_mul, mul_one] at h₂
    rw [← h₂, mul_smul, Algebra.smul_def, Algebra.smul_def (u - 1), ← hN] at h₁
    exact mul_left_cancel₀ (mul_ne_zero hN₀ (sub_ne_zero.2 hx₁)) h₁
  have N_mul (s : B) (hs : s ∈ I) (l : B →ₗ[A] A) : l (N * s) ∈ I.comap (algebraMap A B) := by
    obtain ⟨a, t, rfl⟩ := div s
    rw [show N * (algebraMap A B a + t * (x - 1)) = a • N + (u - 1) • t by
      rw [Algebra.smul_def, Algebra.smul_def, ← hN]; ring, map_add, map_smul, map_smul]
    exact add_mem (Ideal.mul_mem_right _ _ ((I.add_mem_iff_left (I.mul_mem_left t hx)).1 hs))
      (Ideal.mul_mem_right _ _ (by rw [Ideal.mem_comap, ← hN]; exact I.mul_mem_left _ hx))
  obtain ⟨α', hα'⟩ := mem_span_iff.1 (hα.ge hx)
  obtain ⟨β', hβ'⟩ := mem_span_iff.1 (hβ.ge hx)
  rw [dotProduct_comm] at hα'
  let dot (w : Fin n → B) : (Fin n → B) →ₗ[A] B := (Fintype.linearCombination B w).restrictScalars A
  let θ := (tail ∘ₗ dot β).prod (tail ∘ₗ dot α')
  have hθ (v) : θ v = (tail (v ⬝ᵥ β), tail (v ⬝ᵥ α')) := rfl
  have fix (v w) : ∃ s : B, θ (v + s • α) = (tail (v ⬝ᵥ β), w) := by
    obtain ⟨s, hs⟩ := onto (w - tail (v ⬝ᵥ α'))
    exact ⟨s, by rw [hθ]; simp [hαβ, hα', hs]⟩
  obtain ⟨i, ρ, θ_i, ρ_i, i_ρ⟩ := exists_kernel θ (d := (m + 1) * r + 2) (fun w => by
    obtain ⟨t, ht⟩ := onto w.1
    obtain ⟨s, hs⟩ := fix (t • β') w.2
    exact ⟨_, hs.trans (by simp [hβ', ht])⟩)
    (by simp [finrank_pi_fintype, finrank_eq_card_basis e, hn]; ring)
  have form (l : (Fin ((m + 1) * r + 2) → A) →ₗ[A] A) : ∃ b, ∀ c, l c = c ⬝ᵥ b :=
    ⟨_, fun c => l.pi_apply_eq_sum_univ c⟩
  obtain ⟨b, hb⟩ := form (head ∘ₗ dot β ∘ₗ i)
  have i_β (c) : i c ⬝ᵥ β = algebraMap A B (c ⬝ᵥ b) := by
    rw [← hb]; exact (alg_head _ (congrArg Prod.fst (θ_i c))).symm
  have reach (v) (hv : tail (v ⬝ᵥ β) = 0) : ∃ (c : _) (s : B), i c = v + s • α := by
    obtain ⟨s, hs⟩ := fix v 0
    exact ⟨_, s, i_ρ _ (by rw [hs, hv]; rfl)⟩
  have i_a : i (ρ (N • α)) = N • α := i_ρ _ (by
    rw [hθ, smul_dotProduct, smul_dotProduct, hαβ, hα', smul_zero, smul_eq_mul, hN, tail_alg]; simp)
  refine ⟨ρ (N • α), b, i, le_antisymm (Ideal.span_le.2 ?_) fun s hs => ?_,
    le_antisymm (fun s hs => ?_) fun s hs => ?_, i_β, fun v hv => reach v (by simp [hv]),
    fun c => ⟨?_, ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    rw [← Finset.univ_sum_single (N • α), map_sum, Finset.sum_apply]
    exact Ideal.sum_mem _ fun l _ => N_mul _ (hα.le (Ideal.subset_span ⟨l, rfl⟩))
      (LinearMap.proj k ∘ₗ ρ ∘ₗ LinearMap.single A (fun _ => B) l)
  · obtain ⟨w, hw⟩ := mem_span_iff.1 (hα.ge hs)
    obtain ⟨c, hc⟩ := form (head ∘ₗ dot w ∘ₗ i)
    refine mem_span_iff.2 ⟨c, ?_⟩
    rw [dotProduct_comm, ← hc]
    change head (i _ ⬝ᵥ w) = s
    rw [i_a, smul_dotProduct, dotProduct_comm, hw, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul,
      head_N, smul_eq_mul, mul_one]
  · obtain ⟨c, rfl⟩ := mem_span_iff.1 hs
    exact hβ.le (mem_span_iff.2 ⟨_, i_β c⟩)
  · obtain ⟨w, hw⟩ := mem_span_iff.1 (hβ.ge hs)
    obtain ⟨c, t, hc⟩ := reach w (by rw [hw, tail_alg])
    refine mem_span_iff.2 ⟨c, ?_⟩
    rw [← head_alg (c ⬝ᵥ b), ← i_β, hc]
    simp [hαβ, hw, head_alg]
  · rintro ⟨s, hs⟩
    have := congrArg Prod.snd (θ_i c)
    rw [hθ, hs, smul_dotProduct _ _ α', hα'] at this
    exact ⟨head s, by rw [← map_smul, ← smul_assoc, ← eq_N s this, ← hs, ρ_i]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s • N, by rw [map_smul, i_a, smul_assoc]⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic
