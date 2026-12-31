import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open IntermediateField

def auxiliaryFieldProperty (F : Type) [Field F] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (ψ : (Ω ≃ₐ[F] Ω) →* ℤ_[p]ˣ), Continuous ψ →
    (∀ s : Ω ≃ₐ[F] Ω, (∃ ι : algebraicClosure F Ω →+* PadicAlgCl p, IsInducedByPadicInertia F ι s) → (ψ ^ (p - 1)) s = 1) →
    ψ ^ (p - 1) = 1

theorem auxiliaryFieldProperty_iff_characterFiniteOfFiniteOnInertia (F : Type) [Field F] : auxiliaryFieldProperty F ↔ CharacterFiniteOfFiniteOnInertia F := by
  constructor
  · intro h p hp Ω _ _ _ ψ h2 hψ H s
    exact DFunLike.congr_fun (h p (hp.out.odd_of_ne_two h2) Ω ψ hψ fun s ⟨ι, hι⟩ => H ι s hι) s
  · intro h p _ h2 Ω _ _ _ ψ hψ H
    exact MonoidHom.ext (h p Ω ψ (by rintro rfl; exact absurd h2 (by decide)) hψ
      fun ι s hι => H s ⟨ι, hι⟩)

def ZT' : Prop := ∀ (F : Type) [Field F] [CharZero F], (∃ s : Finset F, Subfield.closure (s : Set F) = ⊤) →
  ∀ (E : Type) [Field E] [Algebra F E], (∃ t : E, ¬ IsAlgebraic F t ∧ adjoin F {t} = ⊤) →
    auxiliaryFieldProperty F → auxiliaryFieldProperty E

example : ZT' ↔ CharacterVanishingAuxiliary := by
  simp only [ZT', auxiliaryFieldProperty_iff_characterFiniteOfFiniteOnInertia]
  exact ⟨fun h F E _ _ _ _ t a b c => h F a E ⟨t, b, c⟩,
    fun h F _ _ a E _ _ ⟨t, b, c⟩ => h F E t a b c⟩

theorem ringHom_eq_on_adjoin_simple₂ {F Ω C : Type} [Field F] [Field Ω] [Field C] [Algebra F Ω] (t : Ω)
    (f g : Ω →+* C) (h : ∀ a, f (algebraMap F Ω a) = g (algebraMap F Ω a)) (ht : f t = g t)
    (a : F⟮t⟯) : f (algebraMap _ Ω a) = g (algebraMap _ Ω a) := by
  refine RingHom.eqOn_field_closure (s := Set.range (algebraMap F Ω) ∪ {t}) ?_ a.2
  rintro x (⟨b, rfl⟩ | rfl)
  exacts [h b, ht]

theorem closureEmbeddingProperty_adjoin_simple (hA : FiniteCharactersSeePrincipalUnits) (hG : InvariantCharactersOnLineVanish) (p : ℕ) [hq : Fact p.Prime] {F Ω : Type} [Field F] [CharZero F]
    [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (t : Ω) (ht : Transcendental F t)
    [Algebra.IsAlgebraic F⟮t⟯ Ω] (hF : IsFinitelyGeneratedField F) (hp : p ≠ 2)
    (hZ : closureEmbeddingProperty p F (algebraicClosure F Ω)) : closureEmbeddingProperty p F⟮t⟯ Ω := by
  intro ψ hψ H
  set A := algebraicClosure F Ω with hAdef
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  have : IsAlgClosure F⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  have hle : F⟮t⟯ ≤ A⟮t⟯.restrictScalars F :=
    adjoin_simple_le_iff.2 (mem_adjoin_simple_self A t)
  have : Algebra.IsAlgebraic A⟮t⟯ Ω :=
    isAlgebraic_of_algebraMap_comp_eq (E := F⟮t⟯) A⟮t⟯ ((F⟮t⟯.val.toRingHom).codRestrict A⟮t⟯ fun x => hle x.2) fun _ => rfl
  have htA : Transcendental A t := ht.algebraicClosure
  let r : (Ω ≃ₐ[F⟮t⟯] Ω) →* (A ≃ₐ[F] A) := (AlgEquiv.restrictNormalHom A).comp
    (galoisHomOfBaseChange fun a => ⟨algebraMap F F⟮t⟯ a, rfl⟩)
  have hr : ∀ s (x : A), (r s x : Ω) = s x := fun s x => AlgEquiv.restrictNormal_commutes _ A x
  have hc : Continuous r := continuous_monoidHom_galois_of_eventually_fixes r fun x =>
    (eventually_nhds_one_algEquiv_apply_eq (E := F⟮t⟯) (x : Ω)).mono fun g hg => Subtype.ext ((hr g x).trans hg)
  have hs : Function.Surjective r := fun s₀ => by
    obtain ⟨ι, h1, h2⟩ := exists_ringHom_extension_transcendental_eq t htA ((algebraMap A Ω).comp s₀.toRingEquiv.toRingHom) t
      fun a ha => htA (ha ▸ isAlgebraic_algebraMap (s₀ a))
    obtain ⟨s, h3⟩ := exists_algEquiv_comp_eq_of_eq_on_base (E := F⟮t⟯) (RingHom.id Ω) ι (ringHom_eq_on_adjoin_simple₂ t _ _ (fun a =>
      (h1 (algebraMap F A a)).trans (congrArg (algebraMap A Ω) (s₀.commutes a))) h2)
    exact ⟨s, AlgEquiv.ext fun x => Subtype.ext ((hr s x).trans ((h3 x).trans (h1 x)))⟩
  have hk : r.ker ≤ (ψ ^ (p - 1)).ker := fun s hs => by
    refine hG F Ω F⟮t⟯ (Cv_adjoin_of_transcendental t ht) hF t rfl p ψ hp hψ s ?_
    refine (_root_.mem_fixingSubgroup_iff _).2 fun x hx => ?_
    have := hr s ⟨x, mem_algebraicClosure_iff.2 hx⟩
    rw [MonoidHom.mem_ker.1 hs] at this
    exact this.symm
  let χ := r.liftOfSurjective hs ⟨_, hk⟩
  have hχ : ∀ s, χ (r s) = ψ s ^ (p - 1) := fun s => MonoidHom.liftOfRightInverse_comp_apply ..
  have hχc : Continuous χ := by
    rw [(Topology.IsQuotientMap.of_surjective_continuous hs hc).continuous_iff]
    exact (hψ.pow (p - 1)).congr fun s => (hχ s).symm
  have key := hZ χ hχc fun ι₀ s₀ σ h1 h2 => by
    obtain ⟨τ, hτ⟩ := exists_padic_not_mem_range_embedding p hF ι₀
    obtain ⟨ι, h3, h4⟩ := exists_ringHom_extension_transcendental_eq t htA ι₀ _ hτ
    obtain ⟨s, h5⟩ := exists_algEquiv_comp_eq_of_eq_on_base (E := F⟮t⟯) ι (σ.toRingEquiv.toRingHom.comp ι) (ringHom_eq_on_adjoin_simple₂ t _ _
      (fun a => by
        have h6 : ι (algebraMap F Ω a) = _ := h3 (algebraMap F A a)
        change σ (ι _) = _
        rw [h6, ← h2, s₀.commutes])
      (by
        change σ (ι _) = _
        rw [h4, σ.commutes]))
    have h7 : r s = s₀ := AlgEquiv.ext fun x => ι₀.injective (by
      rw [h2, ← h3, ← h3]
      exact (congrArg ι (hr s x)).trans (h5 x))
    rw [← h7, hχ, H ι s σ h1 h5, one_pow]
  intro s
  by_contra h
  have h0 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq.out.one_lt
  refine (hA p ℂ (ψ s) hp h).1 _ (mul_ne_zero h0 h0) ?_
  rw [pow_mul, ← hχ, key]

theorem zt : FiniteCharactersSeePrincipalUnits → InvariantCharactersOnLineVanish → CharacterVanishingAuxiliary := by
  intro hA hG F E _ _ _ _ t hF ht htop hZ
  rw [characterFiniteOfFiniteOnInertia_iff_closureEmbedding] at hZ ⊢
  intro p _ Ω _ _ _ hp
  let : Algebra F Ω := ((algebraMap E Ω).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have hL : F⟮algebraMap E Ω t⟯ = (IsScalarTower.toAlgHom F E Ω).fieldRange := by
    rw [AlgHom.fieldRange_eq_map, ← htop, adjoin_map, Set.image_singleton]
    rfl
  have hm : ∀ a, algebraMap E Ω a ∈ F⟮algebraMap E Ω t⟯ := fun a => hL ▸ ⟨a, rfl⟩
  have : Algebra.IsAlgebraic F⟮algebraMap E Ω t⟯ Ω :=
    isAlgebraic_of_algebraMap_comp_eq (E := E) _ ((algebraMap E Ω).codRestrict _ hm) fun _ => rfl
  refine closureEmbeddingProperty_of_range_algebraMap_eq p (fun a => ⟨⟨_, hm a⟩, rfl⟩) (fun a => hL.le a.2)
    (closureEmbeddingProperty_adjoin_simple hA hG p (algebraMap E Ω t) ?_ hF hp (hZ p _ hp))
  exact (transcendental_algebraMap_iff (algebraMap E Ω).injective).2 ht

theorem isFinitelyGeneratedField_rat_and_ratFunc_X_generates : IsFinitelyGeneratedField ℚ ∧ ∀ (F : Type) [Field F], Transcendental F (RatFunc.X : RatFunc F) ∧
    F⟮(RatFunc.X : RatFunc F)⟯ = ⊤ :=
  ⟨⟨∅, Subsingleton.elim _ _⟩, fun _ _ => ⟨RatFunc.transcendental_X, RatFunc.adjoin_X⟩⟩

end FinitelyGeneratedFields
end ProPGrothendieck
