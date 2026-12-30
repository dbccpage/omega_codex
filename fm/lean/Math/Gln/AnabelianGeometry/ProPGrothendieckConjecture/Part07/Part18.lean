import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open IntermediateField

def closureEmbeddingProperty (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] : Prop :=
  ∀ ψ : (Ω ≃ₐ[F] Ω) →* ℤ_[p]ˣ, Continuous ψ →
    (∀ (ι : Ω →+* PadicAlgCl p) (s : Ω ≃ₐ[F] Ω) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      (∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1) → (∀ x, ι (s x) = σ (ι x)) → ψ s ^ (p - 1) = 1) →
    ∀ s, ψ s ^ (p - 1) = 1

theorem characterFiniteOfFiniteOnInertia_iff_closureEmbedding (F : Type) [Field F] : CharacterFiniteOfFiniteOnInertia F ↔ ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω], p ≠ 2 → closureEmbeddingProperty p F Ω := by
  constructor
  · intro h p _ Ω _ _ _ hp ψ hψ H
    refine h p Ω ψ hp hψ ?_
    rintro ι s ⟨σ, h1, h2⟩
    have hm : ∀ x : Ω, (RingHom.id Ω) x ∈ algebraicClosure F Ω := fun x =>
      mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic x)
    exact H (ι.comp ((RingHom.id Ω).codRestrict (algebraicClosure F Ω) hm)) s σ h1
      fun x => h2 ⟨x, hm x⟩ ⟨s x, hm _⟩ rfl
  · intro h p _ Ω _ _ _ ψ hp hψ H
    refine h p Ω hp ψ hψ fun ι s σ h1 h2 => ?_
    refine H (ι.comp (algebraicClosure F Ω).val.toRingHom) s ⟨σ, h1, fun x y hy => ?_⟩
    change ι y = σ (ι x)
    rw [hy, h2]

theorem continuous_monoidHom_galois_of_eventually_fixes {G E Ω : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field E]
    [Field Ω] [Algebra E Ω] (φ : G →* (Ω ≃ₐ[E] Ω)) (h : ∀ x, ∀ᶠ g in nhds (1 : G), φ g x = x) :
    Continuous φ := by
  refine continuous_of_continuousAt_one φ (continuousAt_def.2 fun N hN => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨M, hM, hN⟩ := hN
  let b := Module.finBasis E M
  have := Filter.eventually_all.2 fun i => h (b i : Ω)
  filter_upwards [this] with g hg
  apply hN
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have : (φ g).toLinearMap ∘ₗ M.val.toLinearMap = M.val.toLinearMap := b.ext fun i => hg i
  exact LinearMap.congr_fun this ⟨x, hx⟩

theorem eventually_nhds_one_algEquiv_apply_eq {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω] (x : Ω) :
    ∀ᶠ g in nhds (1 : Ω ≃ₐ[E] Ω), g x = x :=
  (stabilizer_isOpen_of_isIntegral (K := E) x).mem_nhds (MulAction.stabilizer _ x).one_mem

def galoisHomOfBaseChange {E E' Ω : Type} [Field E] [Field E'] [Field Ω] [Algebra E Ω] [Algebra E' Ω]
    (h : ∀ a, ∃ b, algebraMap E Ω b = algebraMap E' Ω a) : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[E'] Ω) where
  toFun s := { s.toRingEquiv with
    commutes' := fun a => by
      obtain ⟨b, hb⟩ := h a
      rw [← hb]; exact s.commutes b }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem closureEmbeddingProperty_of_range_algebraMap_eq (p : ℕ) [Fact p.Prime] {E E' Ω : Type} [Field E] [Field E'] [Field Ω] [Algebra E Ω]
    [Algebra E' Ω] [Algebra.IsAlgebraic E Ω]
    (h : ∀ a, ∃ b, algebraMap E Ω b = algebraMap E' Ω a)
    (h' : ∀ a, ∃ b, algebraMap E' Ω b = algebraMap E Ω a) (H : closureEmbeddingProperty p E Ω) : closureEmbeddingProperty p E' Ω := by
  intro ψ hψ hI s
  exact H (ψ.comp (galoisHomOfBaseChange h)) (hψ.comp (continuous_monoidHom_galois_of_eventually_fixes _ fun x => eventually_nhds_one_algEquiv_apply_eq x))
    (fun ι t σ h1 h2 => hI ι (galoisHomOfBaseChange h t) σ h1 h2) (galoisHomOfBaseChange h' s)

theorem isAlgebraic_of_algebraMap_comp_eq {E Ω : Type} (E' : Type) [Field E] [Field E'] [Field Ω] [Algebra E Ω] [Algebra E' Ω]
    [Algebra.IsAlgebraic E Ω] (f : E →+* E') (h : ∀ a, algebraMap E' Ω (f a) = algebraMap E Ω a) :
    Algebra.IsAlgebraic E' Ω :=
  ⟨fun x => (IsIntegral.map_of_comp_eq f (RingHom.id Ω) (RingHom.ext h)
    (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral).isAlgebraic⟩

theorem characterFiniteOfFiniteOnInertia_of_ringEquiv {F F' : Type} [Field F] [Field F'] (e : F ≃+* F') (h : CharacterFiniteOfFiniteOnInertia F) : CharacterFiniteOfFiniteOnInertia F' := by
  rw [characterFiniteOfFiniteOnInertia_iff_closureEmbedding] at h ⊢
  intro p _ Ω _ _ _ hp
  let : Algebra F Ω := ((algebraMap F' Ω).comp e.toRingHom).toAlgebra
  have he : ∀ a, algebraMap F Ω (e.symm a) = algebraMap F' Ω a := fun a =>
    congrArg (algebraMap F' Ω) (e.apply_symm_apply a)
  have : Algebra.IsAlgebraic F Ω := isAlgebraic_of_algebraMap_comp_eq F e.symm.toRingHom he
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F'
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  exact closureEmbeddingProperty_of_range_algebraMap_eq p (fun a => ⟨_, he a⟩) (fun a => ⟨e a, rfl⟩) (h p Ω hp)

theorem exists_algEquiv_comp_eq_of_eq_on_base {E Ω C : Type} [Field E] [Field Ω] [Field C] [Algebra E Ω] [Normal E Ω]
    (ι ι' : Ω →+* C) (h : ∀ a, ι' (algebraMap E Ω a) = ι (algebraMap E Ω a)) :
    ∃ s : Ω ≃ₐ[E] Ω, ∀ x, ι (s x) = ι' x := by
  let : Algebra Ω C := ι.toAlgebra
  let : Algebra E C := (ι.comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ϕ : Ω →ₐ[E] C := { ι' with commutes' := h }
  exact ⟨ϕ.restrictNormal' Ω, fun x => ϕ.restrictNormal_commutes Ω x⟩

theorem exists_ringHom_extension_transcendental_eq {A Ω C : Type} [Field A] [IsAlgClosed A] [Field Ω] [Field C] [IsAlgClosed C]
    [Algebra A Ω] (t : Ω) (ht : Transcendental A t) [Algebra.IsAlgebraic A⟮t⟯ Ω]
    (ι₀ : A →+* C) (τ : C) (hτ : ∀ a, ι₀ a ≠ τ) :
    ∃ ι : Ω →+* C, (∀ a, ι (algebraMap A Ω a) = ι₀ a) ∧ ι t = τ := by
  let : Algebra A C := ι₀.toAlgebra
  have h1 : Transcendental A τ := fun h => by
    obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one A τ
      (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible h.isIntegral))
    exact hτ a ha
  let e := RatFunc.algEquivOfTranscendental t ht
  let f : A⟮t⟯ →ₐ[A] C := A⟮τ⟯.val.comp
    (e.symm.trans (RatFunc.algEquivOfTranscendental τ h1)).toAlgHom
  let : Algebra A⟮t⟯ C := f.toRingHom.toAlgebra
  let ι : Ω →ₐ[A⟮t⟯] C := IsAlgClosed.lift
  refine ⟨ι.toRingHom, fun a => ?_, ?_⟩
  · exact (ι.commutes (algebraMap A A⟮t⟯ a)).trans (f.commutes a)
  · have h2 : (e RatFunc.X : Ω) = t := RatFunc.algEquivOfTranscendental_X t ht
    have h3 := ι.commutes (e RatFunc.X)
    change ι (e RatFunc.X : Ω) = f (e RatFunc.X) at h3
    rw [h2] at h3
    refine h3.trans ?_
    simp [f]

theorem Cv_adjoin_of_transcendental {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (t : Ω) (ht : Transcendental F t)
    [h : Algebra.IsAlgebraic F⟮t⟯ Ω] : Cv F⟮t⟯ ∅ := by
  let e := RatFunc.algEquivOfTranscendental t ht
  refine ⟨fg_adjoin_of_finite (Set.finite_singleton t), ?_, ?_, h, Set.finite_empty⟩
  · have : Algebra.IsAlgebraic (Polynomial F) (RatFunc F) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial F))
    rw [← e.trdeg_eq, ← trdeg_add_eq F (Polynomial F), Polynomial.trdeg_of_isDomain, trdeg_eq_zero,
      add_zero]
  · refine eq_bot_iff.2 fun x hx => ?_
    have h1 : IsAlgebraic F (e.symm x) := (mem_algebraicClosure_iff.1 hx).algHom e.symm.toAlgHom
    by_contra h2
    refine RatFunc.transcendental_of_ne_C (e.symm x) ?_ h1
    rintro ⟨c, hc⟩
    refine h2 ⟨c, ?_⟩
    have := e.commutes c
    rw [RatFunc.algebraMap_eq_C, ← hc, e.apply_symm_apply] at this
    exact this.symm

theorem exists_padic_not_mem_range_embedding (p : ℕ) [Fact p.Prime] {F A : Type} [Field F] [Field A] [Algebra F A]
    [Algebra.IsAlgebraic F A] (h : IsFinitelyGeneratedField F) (ι : A →+* PadicAlgCl p) :
    ∃ τ : ℚ_[p], ∀ a, ι a ≠ algebraMap _ _ τ := by
  by_contra! H
  choose f hf using H
  have h0 : Function.Injective f := fun a b hab =>
    (algebraMap ℚ_[p] (PadicAlgCl p)).injective (by rw [← hf, ← hf, hab])
  obtain ⟨s, hs⟩ := h
  have h1 := Subfield.cardinalMk_closure_le_max (s : Set F)
  rw [hs, Subfield.topEquiv.toEquiv.cardinal_eq, max_eq_right Cardinal.mk_le_aleph0] at h1
  have h2 := Algebra.IsAlgebraic.cardinalMk_le_max F A
  rw [max_eq_right h1] at h2
  exact absurd (((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
    (Cardinal.mk_le_of_injective h0)).trans h2) Cardinal.aleph0_lt_continuum.not_ge

end FinitelyGeneratedFields
end ProPGrothendieck
