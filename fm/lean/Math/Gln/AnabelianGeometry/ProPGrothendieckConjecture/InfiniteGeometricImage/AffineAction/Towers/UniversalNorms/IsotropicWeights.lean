import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module
theorem weights_of_stable_isotropic {𝕜 V ι : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (ω : LinearMap.BilinForm 𝕜 V) (nd : ω.Nondegenerate) (sk : ∀ u v, ω u v = -ω v u)
    (T A : End 𝕜 V) (L M : 𝕜) (k : ℕ) (c : ι → V →ₗ[𝕜] 𝕜) (N : Submodule 𝕜 V)
    (hT : ∀ u v, ω (T u) v = -ω u (T v)) (hA : ∀ u v, ω (A u) v + ω u (A v) = M * ω u v) (br : ∀ u, T (A u) - A (T u) = L • T u)
    (r1 : ∀ g, T g = 0 → ∀ i, c i (A g) = L * c i g) (r2 : ∀ f, (∀ i, c i ((T ^ k) f) = 0) → (T ^ k) f = 0) (b4 : ∀ f, (T ^ k) f = 0 → ∃ f', T f = T (T f'))
    (n1 : ∀ l ∈ N, T l = 0 ∧ ∀ i, c i l = 0) (n2 : ∀ l ∈ N, A l ∈ N)
    (n3 : ∀ l ∈ N, ∀ g, T g = 0 → (∀ i, c i g = 0) → (∀ m, g ∈ LinearMap.range (A ^ m)) → ω l g = 0) :
    ∃ a : ℕ, ∀ l ∈ N, (A - (M - L) • 1) (((A - M • 1) ^ a) l) = 0 := by
  obtain ⟨a, ha⟩ := (LinearMap.eventually_iInf_range_pow_eq A).exists
  refine ⟨a, fun l hl => ?_⟩
  have TA : ∀ g, T g = 0 → T (A g) = 0 := fun g t => by simpa [t] using br g
  have Rp : ∀ (m : ℕ) g, T g = 0 → (∀ i, c i g = 0) → T ((A ^ m) g) = 0 ∧ ∀ i, c i ((A ^ m) g) = 0 := fun m g t z => by
    induction m with
    | zero => exact ⟨t, z⟩
    | succ m ih =>
      rw [pow_succ', End.mul_apply]
      exact ⟨TA _ ih.1, fun i => by rw [r1 _ ih.1, ih.2, mul_zero]⟩
  have a1 : ∀ u v, ω ((A - M • 1) u) v = -ω u (A v) := fun u v => by
    have := hA u v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul, smul_eq_mul]
    linear_combination this
  have ad : ∀ (m : ℕ) u v, ω (((A - M • 1) ^ m) u) v = (-1) ^ m * ω u ((A ^ m) v) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro u v
      rw [pow_succ, End.mul_apply, ih, a1, pow_succ' A, End.mul_apply, pow_succ]
      ring
  have N1 : ∀ (β : 𝕜), ∀ l ∈ N, (A - β • 1) l ∈ N := fun β l h => sub_mem (n2 l h) (N.smul_mem β h)
  have Np : ∀ (m : ℕ), ∀ l ∈ N, ((A - M • 1) ^ m) l ∈ N := fun m => by
    induction m with
    | zero => exact fun l h => h
    | succ m ih => exact fun l h => by rw [pow_succ, End.mul_apply]; exact ih _ (N1 M l h)
  obtain ⟨l₁, e1⟩ : ∃ l₁, l₁ = ((A - M • 1) ^ a) l := ⟨_, rfl⟩
  have m1 : l₁ ∈ N := e1 ▸ Np a l hl
  have s1 : ∀ g, T g = 0 → (∀ i, c i g = 0) → ω l₁ g = 0 := fun g t z => by
    rw [e1, ad, n3 l hl _ (Rp a g t z).1 (Rp a g t z).2 fun m => (Submodule.mem_iInf _).1 (ha.symm ▸ LinearMap.mem_range_self _ g) m, mul_zero]
  rw [← e1]
  obtain ⟨l₂, e2⟩ : ∃ l₂, l₂ = (A - (M - L) • 1) l₁ := ⟨_, rfl⟩
  have m2 : l₂ ∈ N := e2 ▸ N1 _ l₁ m1
  have s2 : ∀ g, T g = 0 → ω l₂ g = 0 := fun g t => by
    have h1 := s1 (L • g - A g) (by rw [map_sub, map_smul, t, TA g t, smul_zero, sub_zero]) fun i => by rw [map_sub, map_smul, r1 g t, smul_eq_mul, sub_self]
    have h2 := hA l₁ g
    rw [map_sub, map_smul, smul_eq_mul] at h1
    rw [e2]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul, smul_eq_mul]
    linear_combination h1 + h2
  have s3 : ∀ f, (T ^ k) f = 0 → ω l₂ f = 0 := fun f h => by
    obtain ⟨f', e⟩ := b4 f h
    have h1 := s2 (f - T f') (by rw [map_sub, e, sub_self])
    have h2 := hT l₂ f'
    rw [(n1 l₂ m2).1, map_zero, LinearMap.zero_apply] at h2
    rw [map_sub] at h1
    linear_combination h1 + h2
  have hS : ∀ (m : ℕ) u v, ω ((T ^ m) u) v = (-1) ^ m * ω u ((T ^ m) v) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro u v
      rw [pow_succ, End.mul_apply, ih, hT, ← End.mul_apply, ← pow_succ', ← pow_succ]
      ring
  have le : LinearMap.range (T ^ k) ≤ ω.orthogonal (LinearMap.ker (T ^ k)) := by
    rintro _ ⟨u, rfl⟩
    refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => ?_
    have := hS k n u
    rw [LinearMap.mem_ker.1 hn, map_zero, LinearMap.zero_apply] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  have fr := LinearMap.BilinForm.finrank_orthogonal nd (LinearMap.ker (T ^ k))
  have rk := (T ^ k).finrank_range_add_finrank_ker
  obtain ⟨f, e⟩ : l₂ ∈ LinearMap.range (T ^ k) := Submodule.eq_of_le_of_finrank_eq le (by omega) ▸
    LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => by rw [sk, s3 n hn, neg_zero]
  rw [← e2, ← e]
  exact r2 f fun i => e ▸ (n1 l₂ m2).2 i
end ProPGrothendieck.SO.A.B
