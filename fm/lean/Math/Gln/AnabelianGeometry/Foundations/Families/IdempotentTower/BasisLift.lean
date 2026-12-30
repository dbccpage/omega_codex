import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace BasisLifting

theorem lift_basis {R R' M M' : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] [Module.Projective R' M']
    (f : R' →+* R) (hf : Function.Surjective f) (t : R') (ht : t * t = 0)
    (hker : ∀ c, f c = 0 → ∃ d, c = t * d)
    (ψ : M' →+ M) (hψ : ∀ (c : R') (x : M'), ψ (c • x) = f c • ψ x)
    (hsurj : Function.Surjective ψ) (hk : ∀ x, ψ x = 0 → ∃ y, x = t • y)
    {n : ℕ} (b : Module.Basis (Fin n) R M) :
    ∃ b' : Module.Basis (Fin n) R' M', ∀ i, ψ (b' i) = b i := by
  choose y hy using fun i => hsurj (b i)
  set φ : (Fin n → R') →ₗ[R'] M' := Fintype.linearCombination R' y with hφ
  have hφa : ∀ c, φ c = ∑ i, c i • y i := fun c => Fintype.linearCombination_apply R' y c
  have hψφ : ∀ c, ψ (φ c) = ∑ i, f (c i) • b i := by
    intro c; rw [hφa, map_sum]; simp only [hψ, hy]
  have step : ∀ x : M', ∃ c z, x = φ c + t • z := by
    intro x
    choose c hc using fun i => hf (b.repr (ψ x) i)
    obtain ⟨z, hz⟩ := hk (x - φ c) (by
      rw [map_sub, hψφ]; simp only [hc]; rw [b.sum_repr]; exact sub_self _)
    exact ⟨c, z, by rw [← hz]; abel⟩
  have hφs : Function.Surjective φ := by
    intro x
    obtain ⟨c, z, rfl⟩ := step x
    obtain ⟨c', z', rfl⟩ := step z
    refine ⟨c + t • c', ?_⟩
    rw [map_add, map_smul, smul_add, smul_smul, ht, zero_smul, add_zero]
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ LinearMap.id hφs
  have hσa : ∀ x, φ (σ x) = x := fun x => by
    have := congrArg (fun g => g x) hσ; simpa using this
  have kerf : ∀ c, φ c = 0 → ∀ i, f (c i) = 0 := by
    intro c h0
    have h1 : ∑ i, f (c i) • b i = 0 := by rw [← hψφ, h0, map_zero]
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ h1
  have kert : ∀ c, φ c = 0 → ∃ c', φ c' = 0 ∧ c = t • c' := by
    intro c h0
    choose d hd using fun i => hker (c i) (kerf c h0 i)
    have hcd : c = t • d := funext fun i => by simp [hd i]
    refine ⟨d - σ (φ d), by rw [map_sub, hσa, sub_self], ?_⟩
    rw [smul_sub, ← map_smul, ← map_smul, ← hcd, h0, map_zero, sub_zero]
  have hinj : ∀ c, φ c = 0 → c = 0 := by
    intro c h0
    obtain ⟨c', h0', rfl⟩ := kert c h0
    obtain ⟨c'', _, rfl⟩ := kert c' h0'
    rw [smul_smul, ht, zero_smul]
  have hli : LinearIndependent R' y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := hinj g (by rw [hφa]; exact hg)
    intro i; rw [this]; rfl
  have hsp : ⊤ ≤ Submodule.span R' (Set.range y) := by
    intro x _
    obtain ⟨c, rfl⟩ := hφs x
    rw [hφa]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun i => by rw [Module.Basis.mk_apply, hy]⟩

end BasisLifting
end G
end PadicSections
