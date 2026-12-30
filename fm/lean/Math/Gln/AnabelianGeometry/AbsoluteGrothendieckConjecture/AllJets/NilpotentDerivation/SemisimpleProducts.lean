import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Defs

namespace AbsoluteGrothendieck.DepthThreeToAllJets.NilpotentDerivation
variable {K N N' N'' : Type} [Field K] [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N']
  [AddCommGroup N''] [Module K N''] {T s : Module.End K N} {T' s' : Module.End K N'} {T'' s'' : Module.End K N''}
  {S : Submodule K N} {S' : Submodule K N'}

theorem mem_maxGenEigenspace_of_sub_smul_mem {μ : K} {x : N} (h : T x - μ • x ∈ T.maxGenEigenspace μ) : x ∈ T.maxGenEigenspace μ := by
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 h
  exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n + 1, by rw [pow_succ, Module.End.mul_apply]; exact hn⟩

theorem maxGenEigenspace_induction_on (hS : ∀ f ∈ S, T f ∈ S) {μ : K} {P : N → Prop} (h0 : P 0)
    (h1 : ∀ x ∈ S, P (T x - μ • x) → P x) : ∀ x ∈ S, x ∈ T.maxGenEigenspace μ → P x := by
  intro x hx h
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 h
  clear h
  induction n generalizing x with
  | zero => rwa [show x = 0 from hn]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hn
    exact h1 x hx (ih _ (S.sub_mem (hS x hx) (S.smul_mem μ hx)) hn)

theorem map_mem_maxGenEigenspace_of_intertwines (ι : N →ₗ[K] N') (hS : ∀ f ∈ S, T f ∈ S) (h : ∀ f ∈ S, T' (ι f) = ι (T f)) {μ : K} :
    ∀ x ∈ S, x ∈ T.maxGenEigenspace μ → ι x ∈ T'.maxGenEigenspace μ :=
  maxGenEigenspace_induction_on hS (P := fun x => ι x ∈ T'.maxGenEigenspace μ) (by simp) fun x hx hP => mem_maxGenEigenspace_of_sub_smul_mem (by
    rwa [h x hx, ← map_smul, ← map_sub])

theorem bilin_mem_maxGenEigenspace_add (β : N →ₗ[K] N' →ₗ[K] N'') (hS : ∀ f ∈ S, T f ∈ S) (hS' : ∀ f ∈ S', T' f ∈ S')
    (h : ∀ a ∈ S, ∀ g ∈ S', T'' (β a g) = β (T a) g + β a (T' g)) {μ ν : K} :
    ∀ a ∈ S, a ∈ T.maxGenEigenspace μ → ∀ g ∈ S', g ∈ T'.maxGenEigenspace ν → β a g ∈ T''.maxGenEigenspace (μ + ν) := by
  refine maxGenEigenspace_induction_on hS (P := fun a => ∀ g ∈ S', g ∈ T'.maxGenEigenspace ν → β a g ∈ T''.maxGenEigenspace (μ + ν))
    (by simp) fun a ha hP => ?_
  have := maxGenEigenspace_induction_on hS' (μ := ν)
    (P := fun g => g ∈ S' → g ∈ T'.maxGenEigenspace ν → β a g ∈ T''.maxGenEigenspace (μ + ν)) (by simp)
    fun g hg hQ _ hgν => mem_maxGenEigenspace_of_sub_smul_mem (by
      have h1 := hQ (S'.sub_mem (hS' g hg) (S'.smul_mem ν hg))
        (Submodule.sub_mem _ (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T') ν hgν)
          (Submodule.smul_mem _ ν hgν))
      convert Submodule.add_mem _ (hP g hg hgν) h1 using 1
      simp only [h a ha g hg, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, add_smul]
      abel)
  exact fun g hg hgν => this g hg hgν hg hgν

variable [IsAlgClosed K]

theorem mem_of_maxGenEigenspace_le [FiniteDimensional K S] (hS : ∀ f ∈ S, T f ∈ S) {Z : Submodule K N}
    (h : ∀ μ : K, ∀ e ∈ S, e ∈ T.maxGenEigenspace μ → e ∈ Z) : ∀ f ∈ S, f ∈ Z := by
  intro f hf
  have h1 : (⟨f, hf⟩ : S) ∈ ⨆ μ : K, Module.End.maxGenEigenspace (T.restrict hS) μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  have h2 : (⨆ μ : K, Module.End.maxGenEigenspace (T.restrict hS) μ) ≤ Z.comap S.subtype := iSup_le fun μ e he =>
    h μ e e.2 (map_mem_maxGenEigenspace_of_intertwines (S := ⊤) (T := T.restrict hS) S.subtype (fun _ _ => trivial) (fun _ _ => rfl) e trivial he)
  exact h2 h1

theorem sub_semisimplePart_apply_mem [FiniteDimensional K S] (hs : IsSemisimplePart₂ T s) (hS : ∀ f ∈ S, T f ∈ S) : ∀ f ∈ S, (T - s) f ∈ S :=
  mem_of_maxGenEigenspace_le hS (Z := S.comap (T - s)) fun μ e he hμ => by
    rw [Submodule.mem_comap, LinearMap.sub_apply, hs μ e hμ]
    exact S.sub_mem (hS e he) (S.smul_mem μ he)

theorem int_nil [FiniteDimensional K S] (hs : IsSemisimplePart₂ T s) (hs' : IsSemisimplePart₂ T' s') (ι : N →ₗ[K] N')
    (hS : ∀ f ∈ S, T f ∈ S) (h : ∀ f ∈ S, T' (ι f) = ι (T f)) : ∀ f ∈ S, (T' - s') (ι f) = ι ((T - s) f) :=
  mem_of_maxGenEigenspace_le hS (Z := LinearMap.eqLocus ((T' - s').comp ι) (ι.comp (T - s))) fun μ e he hμ => by
    show T' (ι e) - s' (ι e) = ι (T e - s e)
    rw [hs μ e hμ, hs' μ _ (map_mem_maxGenEigenspace_of_intertwines ι hS h e he hμ), h e he, map_sub, map_smul]

theorem bil_nil [FiniteDimensional K S] [FiniteDimensional K S'] (hs : IsSemisimplePart₂ T s) (hs' : IsSemisimplePart₂ T' s')
    (hs'' : IsSemisimplePart₂ T'' s'') (β : N →ₗ[K] N' →ₗ[K] N'') (hS : ∀ f ∈ S, T f ∈ S) (hS' : ∀ f ∈ S', T' f ∈ S')
    (h : ∀ a ∈ S, ∀ g ∈ S', T'' (β a g) = β (T a) g + β a (T' g)) :
    ∀ a ∈ S, ∀ g ∈ S', (T'' - s'') (β a g) = β ((T - s) a) g + β a ((T' - s') g) := by
  have h1 : ∀ μ : K, ∀ a ∈ S, a ∈ T.maxGenEigenspace μ → ∀ g ∈ S',
      (T'' - s'') (β a g) = β ((T - s) a) g + β a ((T' - s') g) := fun μ a ha hμ =>
    mem_of_maxGenEigenspace_le hS' (Z := LinearMap.eqLocus ((T'' - s'').comp (β a)) (β ((T - s) a) + (β a).comp (T' - s')))
      fun ν g hg hν => by
        show T'' (β a g) - s'' (β a g) = β (T a - s a) g + β a (T' g - s' g)
        rw [hs μ a hμ, hs' ν g hν, hs'' _ _ (bilin_mem_maxGenEigenspace_add β hS hS' h a ha hμ g hg hν), h a ha g hg]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, add_smul]
        abel
  intro a ha g hg
  exact mem_of_maxGenEigenspace_le hS (Z := LinearMap.eqLocus ((T'' - s'').comp (β.flip g))
    ((β.flip g).comp (T - s) + β.flip ((T' - s') g))) (fun μ e he hμ => h1 μ e he hμ g hg) a ha

end AbsoluteGrothendieck.DepthThreeToAllJets.NilpotentDerivation
