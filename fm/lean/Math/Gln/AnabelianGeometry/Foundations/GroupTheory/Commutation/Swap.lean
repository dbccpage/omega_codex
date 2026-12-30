import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.StablePart

namespace PadicSections.G.StableImageCommutation

open PadicSections.G.StableImageTrace Filter

theorem comm_pow {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (g : N →ₗ[R] M) (m : ℕ) (x : M) :
    f (((g ∘ₗ f) ^ m) x) = ((f ∘ₗ g) ^ m) (f x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    rfl

theorem maps {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (g : N →ₗ[R] M) (x : M) (hx : x ∈ stab (g ∘ₗ f)) :
    f x ∈ stab (f ∘ₗ g) := by
  unfold stab at hx ⊢
  rw [Submodule.mem_iInf] at hx ⊢
  intro m
  obtain ⟨y, rfl⟩ := hx m
  exact ⟨f y, (comm_pow f g m y).symm⟩

theorem surj {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [IsArtinian R M]
    (T : M →ₗ[R] M) (x : M) (hx : x ∈ stab T) : ∃ z ∈ stab T, T z = x := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp T.eventually_iInf_range_pow_eq
  have h1 : stab T = LinearMap.range (T ^ n) := hn n le_rfl
  have h2 : stab T = LinearMap.range (T ^ (n + 1)) := hn (n + 1) (Nat.le_succ n)
  rw [h2] at hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(T ^ n) y, ?_, ?_⟩
  · rw [h1]; exact LinearMap.mem_range_self _ y
  · rw [pow_succ', Module.End.mul_apply]

theorem inj {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [IsArtinian R M]
    [IsNoetherian R M] (T : M →ₗ[R] M) (x : M) (hx : x ∈ stab T) (h0 : T x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (T.eventually_iInf_range_pow_eq.and
    (Module.End.eventually_disjoint_ker_pow_range_pow T))
  obtain ⟨e1, e2⟩ := hn (n + 1) (Nat.le_succ n)
  have hr : x ∈ LinearMap.range (T ^ (n + 1)) := by
    have : x ∈ ⨅ m, LinearMap.range (T ^ m) := hx
    rwa [e1] at this
  have hk : x ∈ LinearMap.ker (T ^ (n + 1)) := by
    rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, h0, map_zero]
  exact (Submodule.disjoint_def.mp e2) x hk hr

theorem swap_holds : PadicSections.G.StableImageTrace.Swap := by
  intro R _ M N _ _ _ _ _ _ _ _ f g
  refine ⟨fun x hx => maps f g x hx, ?_, ?_⟩
  · intro x hx x' hx' hxx
    have hs : x - x' ∈ stab (g ∘ₗ f) := Submodule.sub_mem _ hx hx'
    have h0 : (g ∘ₗ f) (x - x') = 0 := by
      simp [LinearMap.comp_apply, map_sub, hxx]
    exact sub_eq_zero.mp (inj (g ∘ₗ f) (x - x') hs h0)
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := surj (f ∘ₗ g) y hy
    exact ⟨g z, maps g f z hz, rfl⟩

end PadicSections.G.StableImageCommutation
