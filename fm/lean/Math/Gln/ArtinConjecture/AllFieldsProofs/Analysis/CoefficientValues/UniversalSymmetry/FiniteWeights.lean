import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core.ValDirac

theorem exists_weights {X R L : Type} [CommRing R] [IsPrincipalIdealRing R] [NormedField L] (j : R →+* L)
    (inj : Function.Injective j) (f : (X → R) → L) (B : ℝ) (T : Finset X) : ∀ H : Submodule R (X → R),
    (∀ x ∈ H, ∀ y ∈ H, f (x + y) = f x + f y) → (∀ (c : R), ∀ x ∈ H, f (c • x) = j c * f x) →
    (∀ x ∈ H, (∀ t ∈ T, x t = 0) → ‖f x‖ ≤ B) →
    ∃ w : X →₀ L, ∀ x ∈ H, ‖(w.sum fun k z => z * j (x k)) - f x‖ ≤ B := by
  induction T using Finset.cons_induction with
  | empty => exact fun H _ _ b => ⟨0, fun x hx => by simpa using b x hx fun t ht => absurd ht (Finset.notMem_empty t)⟩
  | cons t T _ ih =>
    intro H add smul b
    let H' := H ⊓ LinearMap.ker (LinearMap.proj t : (X → R) →ₗ[R] R)
    obtain ⟨w, hw⟩ := ih H' (fun x hx y hy => add x hx.1 y hy.1) (fun c x hx => smul c x hx.1)
      fun x hx z => b x hx.1 (Finset.forall_mem_cons _ _ |>.2 ⟨hx.2, z⟩)
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (H.map (LinearMap.proj t : (X → R) →ₗ[R] R))).principal
    by_cases g0 : g = 0
    · refine ⟨w, fun x hx => hw x ⟨hx, ?_⟩⟩
      have : x t ∈ H.map (LinearMap.proj t : (X → R) →ₗ[R] R) := ⟨x, hx, rfl⟩
      simpa [hg, g0] using this
    obtain ⟨x₀, m₀, e₀⟩ : g ∈ H.map (LinearMap.proj t : (X → R) →ₗ[R] R) := hg ▸ Submodule.mem_span_singleton_self g
    let S (w : X →₀ L) (x : X → R) : L := w.sum fun k z => z * j (x k)
    have Sadd (w x y) : S w (x + y) = S w x + S w y := by simp [S, mul_add, Finsupp.sum_add]
    have Ssmul (w) (c : R) (x : X → R) : S w (c • x) = j c * S w x := by
      simp [S, Finsupp.mul_sum, mul_left_comm]
    set z := (f x₀ - S w x₀) / j g with hz
    have Sw (x) : S (w + Finsupp.single t z) x = S w x + z * j (x t) := by
      refine (Finsupp.sum_add_index' (fun k => zero_mul _) fun k a a' => add_mul _ _ _).trans ?_
      rw [Finsupp.sum_single_index (zero_mul _)]
    refine ⟨w + Finsupp.single t z, fun x hx => ?_⟩
    have mx : x t ∈ H.map (LinearMap.proj t : (X → R) →ₗ[R] R) := ⟨x, hx, rfl⟩
    rw [hg, Submodule.mem_span_singleton] at mx
    obtain ⟨c, hc⟩ := mx
    have m₁ : x + (-c) • x₀ ∈ H' := by
      refine ⟨H.add_mem hx (H.smul_mem (-c) m₀), ?_⟩
      simp only [LinearMap.proj_apply] at e₀
      simp [← hc, e₀]
    refine le_of_eq_of_le (congrArg norm ?_) (hw _ m₁)
    change S (w + Finsupp.single t z) x - f x = S w (x + (-c) • x₀) - f (x + (-c) • x₀)
    simp only [LinearMap.proj_apply] at e₀
    rw [Sw, Sadd, Ssmul, add x hx _ (H.smul_mem _ m₀), smul _ _ m₀, ← hc, smul_eq_mul, map_mul, map_neg, hz]
    field_simp [(map_ne_zero_iff j inj).2 g0]
    ring

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core.ValDirac
