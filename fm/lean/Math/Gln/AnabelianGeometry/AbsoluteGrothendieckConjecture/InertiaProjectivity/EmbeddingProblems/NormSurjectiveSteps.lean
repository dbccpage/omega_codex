import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.FixedUnits
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev preimageInAmbient {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ) (Q : Subgroup Γ) :
    Subgroup (padicInertiaSubgroup p) := (Q.comap ρ).map H.subtype

theorem cen_mem_Pre {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (Q : Subgroup Γ) (σ : padicInertiaSubgroup p) :
    σ ∈ preimageInAmbient ρ Q ↔ ∃ n : H, ρ n ∈ Q ∧ (n : padicInertiaSubgroup p) = σ := by
  simp [preimageInAmbient, Subgroup.mem_map, Subgroup.mem_comap]

theorem cen_K_le_Pre {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (Q : Subgroup Γ) : kerInAmbient ρ ≤ preimageInAmbient ρ Q := by
  intro σ hσ
  obtain ⟨n, hn, rfl⟩ := (cen_mem_K ρ _).1 hσ
  exact (cen_mem_Pre ρ Q _).2 ⟨n, hn ▸ Q.one_mem, rfl⟩

theorem cen_Pre_mono {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    {Q' Q : Subgroup Γ} (h : Q' ≤ Q) : preimageInAmbient ρ Q' ≤ preimageInAmbient ρ Q :=
  Subgroup.map_mono (Subgroup.comap_mono h)

theorem cen_Pre_normal {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    {Q' Q : Subgroup Γ} (hn : ∀ g ∈ Q, ∀ h ∈ Q', g * h * g⁻¹ ∈ Q') :
    ∀ g ∈ preimageInAmbient ρ Q, ∀ h ∈ preimageInAmbient ρ Q', g * h * g⁻¹ ∈ preimageInAmbient ρ Q' := by
  intro g hg h hh
  obtain ⟨g, hg', rfl⟩ := (cen_mem_Pre ρ _ _).1 hg
  obtain ⟨h, hh', rfl⟩ := (cen_mem_Pre ρ _ _).1 hh
  refine (cen_mem_Pre ρ _ _).2 ⟨g * h * g⁻¹, ?_, rfl⟩
  simpa using hn _ hg' _ hh'

theorem cen_K_normal {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (Q : Subgroup Γ) :
    ∀ g ∈ preimageInAmbient ρ Q, ∀ h ∈ kerInAmbient ρ, g * h * g⁻¹ ∈ kerInAmbient ρ := by
  intro g hg h hh
  obtain ⟨g, hg', rfl⟩ := (cen_mem_Pre ρ _ _).1 hg
  obtain ⟨h, hh', rfl⟩ := (cen_mem_K ρ _).1 hh
  refine (cen_mem_K ρ _).2 ⟨g * h * g⁻¹, ?_, rfl⟩
  simp [hh']

theorem cen_Pre_relIndex {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (hρ : Function.Surjective ρ) (Q' Q : Subgroup Γ) :
    (preimageInAmbient ρ Q').relIndex (preimageInAmbient ρ Q) = Q'.relIndex Q := by
  rw [Subgroup.relIndex_map_map_of_injective _ _ H.subtype_injective, Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective hρ]

def inflateToAmbient {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (f : Γ → fixedUnitsSubgroup p (kerInAmbient ρ)) (σ : padicInertiaSubgroup p) : PadicAlgebraicClosure p :=
  open Classical in if hσ : σ ∈ H then ((f (ρ ⟨σ, hσ⟩) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) else 1

theorem inflateToAmbient_val {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ] (ρ : H →* Γ)
    (f : Γ → fixedUnitsSubgroup p (kerInAmbient ρ)) (h : H) :
    inflateToAmbient ρ f (h : padicInertiaSubgroup p) = ((f (ρ h) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) := by
  simp [inflateToAmbient]

theorem cen_h1 (h90 : InertiaHilbert90 p) {H : Subgroup (padicInertiaSubgroup p)} {Γ : Type} [Group Γ]
    (ρ : H →* Γ) (hρ : Function.Surjective ρ) (hK : IsOpen (kerInAmbient ρ : Set (padicInertiaSubgroup p)))
    (Q : Subgroup Γ) (f : Γ → fixedUnitsSubgroup p (kerInAmbient ρ))
    (hf : ∀ g ∈ Q, ∀ h ∈ Q, f (g * h) = f g * quotientSmulFixedUnits ρ hρ g (f h)) :
    ∃ γ : fixedUnitsSubgroup p (kerInAmbient ρ), ∀ g ∈ Q, f g * γ = quotientSmulFixedUnits ρ hρ g γ := by
  have hf1 : f 1 = 1 := by
    have h1 := hf 1 Q.one_mem 1 Q.one_mem
    have h2 : quotientSmulFixedUnits ρ hρ 1 (f 1) = f 1 := (quotientActionFixedUnits ρ hρ).one_smul (f 1)
    rw [h2, mul_one] at h1
    exact (mul_eq_left.mp h1.symm)
  obtain ⟨γ, hγ, hγ0, hγf⟩ := h90 (preimageInAmbient ρ Q) (kerInAmbient ρ) hK (cen_K_le_Pre ρ Q)
    (cen_K_normal ρ Q) (inflateToAmbient ρ f)
    (by
      intro g hg
      obtain ⟨g, hg', rfl⟩ := (cen_mem_Pre ρ _ _).1 hg
      rw [inflateToAmbient_val]
      exact ⟨(f (ρ g)).2, Units.ne_zero _⟩)
    (by
      intro h hh
      obtain ⟨h, hh', rfl⟩ := (cen_mem_K ρ _).1 hh
      rw [inflateToAmbient_val, hh', hf1]; rfl)
    (by
      intro g hg h hh
      obtain ⟨g, hg', rfl⟩ := (cen_mem_Pre ρ _ _).1 hg
      obtain ⟨h, hh', rfl⟩ := (cen_mem_Pre ρ _ _).1 hh
      rw [← Subgroup.coe_mul, inflateToAmbient_val, inflateToAmbient_val, inflateToAmbient_val, map_mul,
        hf _ hg' _ hh', ← quotientSmulFixedUnits_val ρ hρ]
      rfl)
  refine ⟨⟨Units.mk0 γ hγ0, hγ⟩, ?_⟩
  intro g hg
  obtain ⟨g, rfl⟩ := hρ g
  apply fixedUnitsSubgroup_ext
  rw [quotientSmulFixedUnits_val]
  have := hγf g ((cen_mem_Pre ρ _ _).2 ⟨g, hg, rfl⟩)
  rw [inflateToAmbient_val] at this
  exact this

theorem fixedUnits_norm_surjective_of_relIndex_eq
    (hN : ∀ (H' H'' : Subgroup (padicInertiaSubgroup p)) (ζ : PadicAlgebraicClosure p) (σ : padicInertiaSubgroup p),
    IsOpen (H'' : Set (padicInertiaSubgroup p)) → H'' ≤ H' → (∀ g ∈ H', ∀ h ∈ H'', g * h * g⁻¹ ∈ H'') →
    H''.relIndex H' = p → IsPrimitiveRoot ζ p → ζ ∈ InertiaFixedElements₂ p H' → σ ∈ H' → σ ∉ H'' → ∀ b ∈ InertiaFixedElements₂ p H', b ≠ 0 →
    ∃ y ∈ InertiaFixedElements₂ p H'', ∏ j ∈ Finset.range p, ((σ ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p) y = b)
    {H : Subgroup (padicInertiaSubgroup p)} {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) (hζH : ζ ∈ InertiaFixedElements₂ p H)
    {Γ : Type} [Group Γ]
    (ρ : H →* Γ) (hρ : Function.Surjective ρ) (hK : IsOpen (kerInAmbient ρ : Set (padicInertiaSubgroup p)))
    (Q Q' : Subgroup Γ) (σ : Γ) (hQ : Q' ≤ Q) (hn : ∀ g ∈ Q, ∀ h ∈ Q', g * h * g⁻¹ ∈ Q')
    (hi : Q'.relIndex Q = p) (hσ : σ ∈ Q) (hσ' : σ ∉ Q') (b : fixedUnitsSubgroup p (kerInAmbient ρ))
    (hb : ∀ g ∈ Q, quotientSmulFixedUnits ρ hρ g b = b) :
    ∃ y : fixedUnitsSubgroup p (kerInAmbient ρ), (∀ h ∈ Q', quotientSmulFixedUnits ρ hρ h y = y) ∧
      ∏ j ∈ Finset.range p, quotientSmulFixedUnits ρ hρ (σ ^ j) y = b := by
  obtain ⟨s, rfl⟩ := hρ σ
  obtain ⟨y, hy, hyb⟩ := hN (preimageInAmbient ρ Q) (preimageInAmbient ρ Q') ζ (s : padicInertiaSubgroup p)
    (Subgroup.isOpen_mono (cen_K_le_Pre ρ Q') hK) (cen_Pre_mono ρ hQ)
    (cen_Pre_normal ρ hn) ((cen_Pre_relIndex ρ hρ Q' Q).trans hi) hζ
    (by
      intro g hg
      obtain ⟨g, hg', rfl⟩ := (cen_mem_Pre ρ _ _).1 hg
      exact hζH _ g.2)
    ((cen_mem_Pre ρ _ _).2 ⟨s, hσ, rfl⟩)
    (by
      intro hs
      obtain ⟨s', hs', hss⟩ := (cen_mem_Pre ρ _ _).1 hs
      rw [Subtype.ext hss] at hs'
      exact hσ' hs')
    ((b : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p)
    (by
      intro g hg
      obtain ⟨g, hg', rfl⟩ := (cen_mem_Pre ρ _ _).1 hg
      rw [← quotientSmulFixedUnits_val ρ hρ, hb _ hg'])
    (Units.ne_zero _)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : ∏ j ∈ Finset.range p, ((((s : padicInertiaSubgroup p) ^ j : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) (0 : PadicAlgebraicClosure p) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hp) (map_zero _)
    exact (Units.ne_zero (b : (PadicAlgebraicClosure p)ˣ)) (hyb ▸ this)
  have hyK : y ∈ InertiaFixedElements₂ p (kerInAmbient ρ) := fun g hg => hy g (cen_K_le_Pre ρ Q' hg)
  refine ⟨⟨Units.mk0 y hy0, hyK⟩, ?_, ?_⟩
  · intro h hh
    obtain ⟨h, rfl⟩ := hρ h
    apply fixedUnitsSubgroup_ext
    rw [quotientSmulFixedUnits_val]
    exact hy _ ((cen_mem_Pre ρ _ _).2 ⟨h, hh, rfl⟩)
  · apply fixedUnitsSubgroup_ext
    rw [← hyb]
    have := map_prod ((Units.coeHom (PadicAlgebraicClosure p)).comp (fixedUnitsSubgroup p (kerInAmbient ρ)).subtype)
      (fun j => quotientSmulFixedUnits ρ hρ (ρ s ^ j) ⟨Units.mk0 y hy0, hyK⟩) (Finset.range p)
    refine this.trans (Finset.prod_congr rfl ?_)
    intro j _
    show (((quotientSmulFixedUnits ρ hρ (ρ s ^ j) ⟨Units.mk0 y hy0, hyK⟩ :
      fixedUnitsSubgroup p (kerInAmbient ρ)) : (PadicAlgebraicClosure p)ˣ) : PadicAlgebraicClosure p) = _
    rw [← map_pow, quotientSmulFixedUnits_val]
    rfl

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
