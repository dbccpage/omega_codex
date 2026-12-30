import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

variable {S L M : Type} [CommRing S] [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M]
  {n : ℕ}

structure IsDualExact (f : L →ₗ[S] M) (g : M →ₗ[S] Fin n → S) : Prop where
  comp : ∀ x, g (f x) = 0
  exists_dual : ∀ l : Module.Dual S M, (∀ x, l (f x) = 0) →
    ∃ l' : Module.Dual S (Fin n → S), ∀ y, l' (g y) = l y

theorem exists_isDualExact [IsNoetherianRing S] [Module.Finite S M] (f : L →ₗ[S] M) :
    ∃ (n : ℕ) (g : M →ₗ[S] Fin n → S), IsDualExact f g := by
  obtain ⟨n, l, hl⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker f.dualMap))
  refine ⟨n, LinearMap.pi l, fun x => funext fun i => ?_, fun k hk => ?_⟩
  · exact LinearMap.congr_fun (hl.le (Submodule.subset_span ⟨i, rfl⟩)) x
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 (hl.ge (x := k) (LinearMap.ext hk))
    exact ⟨∑ i, c i • LinearMap.proj i, fun y => by simp⟩

namespace IsDualExact

variable {f : L →ₗ[S] M} {g : M →ₗ[S] Fin n → S} {m : ℕ}

theorem exists_comp (h : IsDualExact f g) (k : M →ₗ[S] Fin m → S) (hk : ∀ x, k (f x) = 0) :
    ∃ k' : (Fin n → S) →ₗ[S] Fin m → S, ∀ y, k' (g y) = k y := by
  choose l hl using fun i => h.exists_dual (LinearMap.proj i ∘ₗ k) fun x => by simp [hk]
  exact ⟨LinearMap.pi l, fun y => funext fun i => hl i y⟩

theorem exists_semilinear_comp (h : IsDualExact f g) (σ : S ≃+* S)
    (k : M →ₛₗ[(σ : S →+* S)] Fin m → S) (hk : ∀ x, k (f x) = 0) :
    ∃ k' : (Fin n → S) →ₛₗ[(σ : S →+* S)] Fin m → S, ∀ y, k' (g y) = k y := by
  obtain ⟨l, hl⟩ := h.exists_comp
    ⟨⟨fun y i => σ.symm (k y i), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
    fun x => by ext; simp [hk]
  exact ⟨⟨⟨fun y i => σ (l y i), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩,
    fun y => by ext; simp [hl]⟩

end IsDualExact

variable (S M) in
structure Coresolution where
  (n₀ n₁ n₂ n₃ : ℕ)
  ι : M →ₗ[S] Fin n₀ → S
  d₀ : (Fin n₀ → S) →ₗ[S] Fin n₁ → S
  d₁ : (Fin n₁ → S) →ₗ[S] Fin n₂ → S
  d₂ : (Fin n₂ → S) →ₗ[S] Fin n₃ → S
  dual : IsDualExact (0 : M →ₗ[S] M) ι
  dual₀ : IsDualExact ι d₀
  dual₁ : IsDualExact d₀ d₁
  dual₂ : IsDualExact d₁ d₂

namespace Coresolution

instance instNonemptyOfIsNoetherianRingOfFinite [IsNoetherianRing S] [Module.Finite S M] : Nonempty (Coresolution S M) := by
  obtain ⟨n₀, ι, h⟩ := exists_isDualExact (0 : M →ₗ[S] M)
  obtain ⟨n₁, d₀, h₀⟩ := exists_isDualExact ι
  obtain ⟨n₂, d₁, h₁⟩ := exists_isDualExact d₀
  obtain ⟨n₃, d₂, h₂⟩ := exists_isDualExact d₁
  exact ⟨⟨n₀, n₁, n₂, n₃, ι, d₀, d₁, d₂, h, h₀, h₁, h₂⟩⟩

variable (F : Coresolution S M)

structure Cone (p : S) (I J : Ideal S) (d : ℕ) where
  a : Fin d → S
  b : Fin d → S
  v : (Fin d → S) →ₗ[S] Fin F.n₀ → S
  x : Fin F.n₁ → S
  span_a : Ideal.span (Set.range a) ⊔ J = I
  span_b : Ideal.span (Set.range b) ⊔ J = I
  a_b : a ⬝ᵥ b ∈ J
  v_a : v a ∈ J • (⊤ : Submodule S _)
  d_v : ∀ c, F.d₀ (v c) - (c ⬝ᵥ b) • x ∈ J • (⊤ : Submodule S _)
  d_x : F.d₁ x ∈ J • (⊤ : Submodule S _)
  exact₁ : ∀ c, c ⬝ᵥ b ∈ J → v c ∈ J • (⊤ : Submodule S _) →
    ∃ s : S, c - s • a ∈ J • (⊤ : Submodule S _)
  exact₂ : ∀ (s : S) u, F.d₀ u - s • x ∈ J • (⊤ : Submodule S _) →
    ∃ c, s - c ⬝ᵥ b ∈ J ∧ u - v c ∈ J • (⊤ : Submodule S _)
  exact₃ : ∀ y, F.d₁ y ∈ J • (⊤ : Submodule S _) → ∃ s : S, y - s • x ∈ LinearMap.range F.d₀ ⊔ J • ⊤
  torsionFree : ∀ z, p • z ∈ LinearMap.range F.d₁ ⊔ J • ⊤ → z ∈ LinearMap.range F.d₁ ⊔ J • ⊤
  scalar : ∀ (Φ₁ : Module.End S (Fin F.n₁ → S)) (Φ₂ : Module.End S (Fin F.n₂ → S)),
    (∀ y, Φ₂ (F.d₁ y) - F.d₁ (Φ₁ y) ∈ J • (⊤ : Submodule S _)) →
    ∃ β : S, ∀ z, F.d₂ z ∈ J • (⊤ : Submodule S _) → Φ₂ z - β • z ∈ LinearMap.range F.d₁ ⊔ J • ⊤

end Coresolution

end MainClauses.AnabelianReciprocity.Tower.Cyclic
