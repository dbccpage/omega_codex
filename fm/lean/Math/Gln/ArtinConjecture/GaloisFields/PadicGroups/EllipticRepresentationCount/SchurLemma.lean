import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1f

section schur
variable {Γ W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem schur_bij (r : Γ → Module.End ℂ W) (r' : Γ → Module.End ℂ W')
    (hirr : ∀ S : Submodule ℂ W, (∀ g, ∀ a ∈ S, r g a ∈ S) → S = ⊥ ∨ S = ⊤)
    (hirr' : ∀ S : Submodule ℂ W', (∀ g, ∀ a ∈ S, r' g a ∈ S) → S = ⊥ ∨ S = ⊤)
    (T : W →ₗ[ℂ] W') (hT : ∀ g a, T (r g a) = r' g (T a)) (h0 : T ≠ 0) : Function.Bijective T := by
  constructor
  · rcases hirr (LinearMap.ker T) (fun g a ha => by
      rw [LinearMap.mem_ker] at ha ⊢; rw [hT, ha, map_zero]) with h | h
    · exact LinearMap.ker_eq_bot.1 h
    · exact absurd (LinearMap.ker_eq_top.1 h) h0
  · rcases hirr' (LinearMap.range T) (fun g a ha => by
      obtain ⟨b, rfl⟩ := ha; exact ⟨r g b, hT g b⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.1 h) h0
    · exact LinearMap.range_eq_top.1 h

theorem schur_scalar [FiniteDimensional ℂ W] [Nontrivial W] (r : Γ → Module.End ℂ W)
    (hirr : ∀ S : Submodule ℂ W, (∀ g, ∀ a ∈ S, r g a ∈ S) → S = ⊥ ∨ S = ⊤)
    (T : Module.End ℂ W) (hT : ∀ g a, T (r g a) = r g (T a)) : ∃ c : ℂ, T = c • 1 := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  refine ⟨c, ?_⟩
  have key := hirr (LinearMap.ker (T - c • 1)) (fun g a ha => by
    rw [LinearMap.mem_ker] at ha ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at ha ⊢
    rw [hT, ← map_smul, ← map_sub, ha, map_zero])
  rcases key with h | h
  · exfalso
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have : v ∈ LinearMap.ker (T - c • 1) := by
      rw [LinearMap.mem_ker]; simp [hv.apply_eq_smul]
    rw [h, Submodule.mem_bot] at this; exact hv.2 this
  · ext a
    have : a ∈ LinearMap.ker (T - c • 1) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at this
    simpa [sub_eq_zero] using this
end schur

section main
variable {ι Γ : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]

theorem endo_diag (A : Subalgebra ℂ (∀ i, Module.End ℂ (V i))) (ρ : ∀ i, Γ → Module.End ℂ (V i))
    (hnt : ∀ i, Nontrivial (V i))
    (hgen : ∀ g, (fun i => ρ i g : ∀ i, Module.End ℂ (V i)) ∈ A)
    (hirr : ∀ i (S : Submodule ℂ (V i)), (∀ g, ∀ a ∈ S, ρ i g a ∈ S) → S = ⊥ ∨ S = ⊤)
    (hdist : ∀ i j, i ≠ j → ∀ T : V i →ₗ[ℂ] V j, (∀ g a, T (ρ i g a) = ρ j g (T a)) → T = 0)
    (φ : Module.End A (∀ i, V i)) : ∃ c : ι → ℂ, ∀ m i, φ m i = c i • m i := by
  have hsm : ∀ (a : A) (m : ∀ i, V i) i, (a • m) i = (a : ∀ i, Module.End ℂ (V i)) i (m i) :=
    fun _ _ _ => rfl
  have hc : ∀ (c : ℂ) (m : ∀ i, V i), (algebraMap ℂ A c) • m = c • m := by
    intro c m; funext i; rw [hsm]; simp [Algebra.algebraMap_eq_smul_one]
  have hg : ∀ g j (v : V j), (⟨_, hgen g⟩ : A) • Pi.single j v = Pi.single j (ρ j g v) := by
    intro g j v; funext k; rw [hsm]
    by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  let φij : ∀ i j, V j →ₗ[ℂ] V i := fun i j =>
    { toFun := fun v => φ (Pi.single j v) i
      map_add' := by intro a b; rw [Pi.single_add, map_add]; rfl
      map_smul' := by
        intro c v
        have e : (Pi.single j (c • v) : ∀ i, V i) = c • (Pi.single j v : ∀ i, V i) := by
          funext k; by_cases h : k = j
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        rw [RingHom.id_apply, e, ← hc, map_smul, hc]; rfl }
  have hint : ∀ i j g (v : V j), φij i j (ρ j g v) = ρ i g (φij i j v) := by
    intro i j g v
    show φ (Pi.single j (ρ j g v)) i = ρ i g (φ (Pi.single j v) i)
    rw [← hg, map_smul, hsm]
  have hsc : ∀ i, ∃ c : ℂ, φij i i = c • 1 := fun i =>
    haveI := hnt i; schur_scalar (ρ i) (hirr i) (φij i i) (fun g a => hint i i g a)
  choose c hc' using hsc
  refine ⟨c, fun m i => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single m]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · show φij i i (m i) = _
    rw [hc' i]; rfl
  · intro j _ hji
    show φij i j (m j) = 0
    rw [hdist j i hji (φij i j) (fun g a => hint i j g a)]; rfl
  · intro h; exact absurd (Finset.mem_univ i) h

end main
end ArtinGaloisProofs.a5_e1f
