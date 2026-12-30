import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Envelope

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Filter Matrix ProP.Count

variable {G J k : Type} [Field k] {r : ℕ} {F : Filter G} {ρ : J → G → Mat r k}
  {U : Submodule k (J → Mat r k)} {X : J → Mat r k} {i j : J}

structure IsStable (F : Filter G) (ρ : J → G → Mat r k) (U : Submodule k (J → Mat r k)) : Prop where
  trace : ∀ X ∈ U, ∀ i, (X i).trace = 0
  mem : ∀ᶠ σ in F, ∀ X ∈ U, (fun i => adjoint (ρ i σ) (X i)) ∈ U

theorem IsStable.exists_apply_eq (h : IsStable F ρ U) (full : IsFull F (ρ i)) (hX : X ∈ U) (hi : X i ≠ 0)
    {Z : Mat r k} (hZ : Z.trace = 0) : ∃ Y ∈ U, Y i = Z := by
  refine (full (U.map (LinearMap.proj i)) ?_ (h.mem.mono ?_)).resolve_left
    ((Submodule.ne_bot_iff _).2 ⟨_, ⟨X, hX, rfl⟩, hi⟩) Z hZ
  · rintro _ ⟨Y, hY, rfl⟩
    exact h.trace Y hY i
  · rintro σ hσ _ ⟨Y, hY, rfl⟩
    exact ⟨_, hσ Y hY, rfl⟩

theorem exists_factor {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f f' : V →ₗ[k] W) (h : f.ker ≤ f'.ker) : ∃ g : W →ₗ[k] W, ∀ x, g (f x) = f' x := by
  obtain ⟨s, hs⟩ := (f.ker.liftQ f le_rfl).exists_leftInverse_of_injective
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  exact ⟨f.ker.liftQ f' h ∘ₗ s, fun x => congrArg (f.ker.liftQ f' h) (LinearMap.congr_fun hs (f.ker.mkQ x))⟩

variable [CharZero k] (unit : ∀ᶠ σ in F, ∀ i, IsUnit (ρ i σ)) (full : ∀ i, IsFull F (ρ i))
include unit full

theorem IsStable.isLinked (h : IsStable F ρ U) (hX : X ∈ U) (hi : X i ≠ 0)
    (zero : ∀ Y ∈ U, Y j = 0 → Y i = 0) : IsLinked F (ρ j) (ρ i) := by
  obtain ⟨g, hg⟩ := exists_factor (W := Mat r k) (LinearMap.proj j ∘ₗ U.subtype) (LinearMap.proj i ∘ₗ U.subtype)
    fun Y => by exact zero Y Y.2
  obtain ⟨f, hf⟩ : ∃ f : Module.End k (Mat r k), ∀ Y ∈ U, ∀ c : k, f (Y j + c • 1) = Y i + c • 1 := by
    refine ⟨1 + (g - 1) * traceless, fun Y hY c => ?_⟩
    have : g (Y j) = Y i := hg ⟨Y, hY⟩
    simp [(traceless_eq_zero_iff (X := (1 : Mat r k))).2 Commute.one_left, traceless_eq_self (h.trace Y hY j), this]
    abel
  have onto {i} (hi : X i ≠ 0) (Z : Mat r k) : ∃ Y ∈ U, ∃ c : k, Y i + c • 1 = Z := by
    obtain ⟨Y, hY, e⟩ := h.exists_apply_eq (full i) hX hi (trace_traceless Z)
    exact ⟨Y, hY, _, eq_sub_iff_add_eq.1 (e.trans (traceless_apply Z))⟩
  have surjective : Function.Surjective f := fun Z => by
    obtain ⟨Y, hY, c, rfl⟩ := onto hi Z
    exact ⟨_, hf Y hY c⟩
  refine ⟨.ofBijective f ⟨LinearMap.injective_iff_surjective.2 surjective, surjective⟩, ?_⟩
  filter_upwards [unit, h.mem] with σ hu hσ Z
  obtain ⟨Y, hY, c, rfl⟩ := onto (mt (zero X hX) hi) Z
  change f (adjoint _ _) = adjoint _ (f _)
  simp only [hf Y hY, (adjoint _).map_add, (adjoint _).map_smul, adjoint_one (hu _)]
  exact hf _ (hσ Y hY) c

theorem IsStable.single_mem [Fintype J] [DecidableEq J] (unlinked : Pairwise fun i j => ¬IsLinked F (ρ i) (ρ j))
    (h : IsStable F ρ U) (hX : X ∈ U) (hi : X i ≠ 0) {Z : Mat r k} (hZ : Z.trace = 0) : Pi.single i Z ∈ U := by
  obtain ⟨V, le, ⟨hV, X, hX, hi⟩, least⟩ := exists_minimal_le_of_wellFoundedLT
    (fun V => IsStable F ρ V ∧ ∃ X ∈ V, X i ≠ 0) U ⟨h, X, hX, hi⟩
  obtain ⟨Y, hY, rfl⟩ := hV.exists_apply_eq (full i) hX hi hZ
  suffices Pi.single i (Y i) = Y from this.symm ▸ le hY
  refine Function.update_eq_iff.2 ⟨rfl, fun j hj => Eq.symm ?_⟩
  obtain ⟨X', hX', zero, ne⟩ : ∃ X' ∈ V, X' j = 0 ∧ X' i ≠ 0 := by
    simpa using mt (hV.isLinked unit full hX hi) (unlinked hj)
  refine (@least (V ⊓ (LinearMap.proj j).ker) ⟨⟨fun Y hY => hV.trace Y hY.1, ?_⟩, X', ⟨hX', zero⟩, ne⟩
    inf_le_left Y hY).2
  exact hV.mem.mono fun σ hσ Y hY => ⟨hσ Y hY.1, by simp [show Y j = 0 from hY.2]⟩

omit unit full in
theorem frequently_traceless_ne_zero [Nontrivial (Fin r)] {ρ : G → Mat r k} (unit : ∀ᶠ σ in F, IsUnit (ρ σ))
    (full : IsFull F ρ) : ∃ᶠ σ in F, traceless (ρ σ) ≠ 0 := fun h => by
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin r)
  obtain e | e := full (k ∙ single a b 1) (by simp [Submodule.mem_span_singleton, hab]) (by
    filter_upwards [h, unit] with σ hσ hu X hX
    have := hu.invertible
    simpa [(traceless_eq_zero_iff.1 (not_not.1 hσ) X).eq])
  · simpa using Matrix.ext_iff.2 (Submodule.span_singleton_eq_bot.1 e) a b
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (e (single b a 1) (by simp [hab.symm]))
    simpa [hab] using congrFun₂ hc b a

end MainClauses.AnabelianReciprocity.ProP.Index.Large
