import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.SpecialDimensionCount
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.NoetherianQuotients

set_option autoImplicit false
namespace AndrePinkZannierTheory.P
open SiegelZilberPink SiegelEffective Matrix

theorem Pas.conj {g N : ℕ} (f : SiegelEffective.SiegelBackgroundResults) {𝒯 : Finset (Finset (LevelCharacteristic g N))} (hl : Lvl g N 𝒯) (γ k : Sp g)
    (hk : k ∈ stab g N) : γ * k * γ⁻¹ ∈ stab g N := by
  obtain ⟨π, ζ, -, hζ⟩ := SpecialDimensionCount.mono_par f.fA2 f.fL2 hl γ
  unfold SiegelZilberPink.stab at hk ⊢
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
    refine Subgroup.subset_closure ?_
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro τ hτ
    have hσ : act γ⁻¹.1 τ ∈ siegel g := SpecialDimensionCount.act_mem f.fL2 _ hτ
    have e1 : act (γ * x * γ⁻¹).1 τ = act γ.1 (act x.1 (act γ⁻¹.1 τ)) := by
      rw [SpecialDimensionCount.act_mul_eq f.fL2 (γ * x) γ⁻¹ hτ, SpecialDimensionCount.act_mul_eq f.fL2 γ x hσ]
    have e2 : act γ.1 (act γ⁻¹.1 τ) = τ := by
      rw [← SpecialDimensionCount.act_mul_eq f.fL2 γ γ⁻¹ hτ, mul_inv_cancel, SpecialDimensionCount.act_one_eq f.fL2]
    obtain ⟨c, hc, hc'⟩ := hx _ hσ
    obtain ⟨a, ha, ha'⟩ := hζ _ (SpecialDimensionCount.act_mem f.fL2 x hσ)
    obtain ⟨b, hb, hb'⟩ := hζ _ hσ
    rw [e2] at hb'
    refine ⟨a * c / b, div_ne_zero (mul_ne_zero ha hc) hb, ?_⟩
    rw [e1, ha', hc', hb']
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    try ring
  | one => rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  | mul x y _ _ hx hy =>
    rw [show γ * (x * y) * γ⁻¹ = (γ * x * γ⁻¹) * (γ * y * γ⁻¹) by group]
    exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    rw [show γ * x⁻¹ * γ⁻¹ = (γ * x * γ⁻¹)⁻¹ by group]
    exact Subgroup.inv_mem _ hx

theorem Pas.img {g N : ℕ} (f : SiegelEffective.SiegelBackgroundResults) {𝒯 : Finset (Finset (LevelCharacteristic g N))} (hl : Lvl g N 𝒯) (γ : Sp g)
    {D : Set (Pt g)} (hD : D ⊆ siegel g) : act γ.1 '' orb (stab g N) D = orb (stab g N) (act γ.1 '' D) := by
  ext x
  constructor
  · rintro ⟨_, ⟨k, hk, τ, hτ, rfl⟩, rfl⟩
    refine ⟨γ * k * γ⁻¹, Pas.conj f hl γ k hk, act γ.1 τ, ⟨τ, hτ, rfl⟩, ?_⟩
    show act γ.1 (act k.1 τ) = act (γ * k * γ⁻¹).1 (act γ.1 τ)
    rw [← SpecialDimensionCount.act_mul_eq f.fL2 (γ * k * γ⁻¹) γ (hD hτ), ← SpecialDimensionCount.act_mul_eq f.fL2 γ k (hD hτ), inv_mul_cancel_right]
  · rintro ⟨k, hk, _, ⟨τ, hτ, rfl⟩, rfl⟩
    have hk' : γ⁻¹ * k * γ ∈ stab g N := by
      have := Pas.conj f hl γ⁻¹ k hk
      rwa [inv_inv] at this
    refine ⟨act (γ⁻¹ * k * γ).1 τ, ⟨γ⁻¹ * k * γ, hk', τ, hτ, rfl⟩, ?_⟩
    show act γ.1 (act (γ⁻¹ * k * γ).1 τ) = act k.1 (act γ.1 τ)
    rw [← SpecialDimensionCount.act_mul_eq f.fL2 k γ (hD hτ), ← SpecialDimensionCount.act_mul_eq f.fL2 γ (γ⁻¹ * k * γ) (hD hτ),
      show γ * (γ⁻¹ * k * γ) = k * γ by group]

theorem Pas.spc {g h N : ℕ} (f : SiegelEffective.SiegelBackgroundResults) {𝒯 : Finset (Finset (LevelCharacteristic g N))} (hl : Lvl g N 𝒯) (hMOV : AndrePinkZannierTheory.FibreSymplecticTranslation)
    (s : Pt h) (S : Set (Pt g)) (hS : SpecialAt (stab g N) s S) (γ : Sp g) :
    SpecialAt (stab g N) s (act γ.1 '' S) := by
  obtain ⟨𝔥, h𝔥, hne, rfl⟩ := hS
  obtain ⟨𝔥', h𝔥', e⟩ := (hMOV g h γ).1 𝔥 h𝔥
  refine ⟨𝔥', h𝔥', ?_, ?_⟩
  · rw [e s]
    exact hne.image _
  · rw [e s]
    exact Pas.img f hl γ fun _ hx => hx.1

theorem quotientPassage_holds (hMOV : AndrePinkZannierTheory.FibreSymplecticTranslation) (hLST : AndrePinkZannierTheory.LeastSpecialSubvariety) (hGNR : AndrePinkZannierTheory.GenericPointSpecialClosure) (f : SiegelEffective.SiegelBackgroundResults) (hQ : SiegelZilberPink.F.FiniteOrbitQuotient) (hALG : SiegelZilberPink.WeaklySpecialAlgebraicity) :
    AndrePinkZannierTheory.QuotientPassage := by
  unfold AndrePinkZannierTheory.QuotientPassage AndrePinkZannierTheory.ForallGoodLevels
  intro g h N hg hgh s hs Γ hΓ
  have hl := hg.1
  have hmod := f.firstAuxiliaryFact g N _ hl
  obtain ⟨-, -, hidx, -, hcl, hinv, -, -⟩ := f.fA2 g N _ hl
  have hno : SiegelZilberPink.F.Noeth (siegel g) (thForms N) := (f.fKR _ _ _ _ _ hmod).1
  have hact : NoetherianQuotients.IsAction (fun (γ : Sp g) τ => act γ.1 τ) Γ (siegel g) :=
    fun τ hτ => ⟨SpecialDimensionCount.act_one_eq f.fL2 τ, fun γ _ => ⟨SpecialDimensionCount.act_mem f.fL2 γ hτ, fun δ _ => SpecialDimensionCount.act_mul_eq f.fL2 δ γ hτ⟩⟩
  have hfin : NoetherianQuotients.FiniteOrbits (fun (γ : Sp g) τ => act γ.1 τ) Γ (siegel g) (thForms N) :=
    fun W hW => ⟨SpecialDimensionCount.finite_translates f.fL2 hidx hinv Γ hW, fun γ _ => hcl γ W hW⟩
  have hcl' : ∀ W, SiegelZilberPink.F.Closed (siegel g) (forms Γ) W ↔
      SiegelZilberPink.F.Closed (siegel g) (thForms N) W ∧ SiegelZilberPink.F.sat (fun (γ : Sp g) τ => act γ.1 τ) Γ W = W :=
    f.closedSetFormsComparison₂ g N _ hl Γ hΓ
  have hspc : ∀ S, SpecialAt (stab g N) s S → ∀ γ ∈ Γ,
      SpecialAt (stab g N) s ((fun (γ : Sp g) τ => act γ.1 τ) γ '' S) :=
    fun S hS γ _ => Pas.spc f hl hMOV s S hS γ
  have hspc' : ∀ S', SpecialAt Γ s S' ↔
      ∃ S, SpecialAt (stab g N) s S ∧ S' = SiegelZilberPink.F.sat (fun (γ : Sp g) τ => act γ.1 τ) Γ S := by
    intro S'
    constructor
    · rintro ⟨𝔥, h𝔥, hne, rfl⟩
      exact ⟨_, ⟨𝔥, h𝔥, hne, rfl⟩, (SpecialDimensionCount.orb_orb_stab f.fL2 hl hΓ fun _ hx => hx.1).symm⟩
    · rintro ⟨_, ⟨𝔥, h𝔥, hne, rfl⟩, rfl⟩
      exact ⟨𝔥, h𝔥, hne, SpecialDimensionCount.orb_orb_stab f.fL2 hl hΓ fun _ hx => hx.1⟩
  have hs0 : SiegelZilberPink.F.Sound0 (siegel g) (thForms N) (SpecialAt (stab g N) s) :=
    ⟨(hLST g h N hg hgh s hs).1, fun W hW =>
      let ⟨_, _, hp, _⟩ := hGNR g h N hg hgh s hs W hW
      ⟨_, hp⟩⟩
  obtain ⟨hno', -, -, hs', -⟩ := hQ (Pt g) (Sp g) (fun γ τ => act γ.1 τ) Γ (siegel g) (thForms N) (forms Γ)
    (SpecialAt (stab g N) s) (SpecialAt Γ s) hno hact hfin hcl' hspc hspc' hs0
  have hweak : ∀ S, Weak Γ S → Subvariety (forms Γ) S := by
    rintro _ ⟨𝔩, τ, hN, rfl⟩
    have h1 := ((hALG g N _ hl).1 𝔩 τ hN).1
    have h2 : SiegelZilberPink.F.Subvariety (siegel g) (forms Γ) (orb Γ (orb (stab g N) (ws 𝔩 τ))) :=
      NoetherianQuotients.subvariety_sat (X := siegel g) (𝓕 := thForms N) (𝓕' := forms Γ) hcl' f.fN1 hno hact hfin h1
    rw [SpecialDimensionCount.orb_orb_stab f.fL2 hl hΓ fun _ hx => hx.1] at h2
    exact h2
  refine ⟨hno', hs', hweak, fun V W' hV hW' => ?_⟩
  obtain ⟨⟨W, h1, h2, -⟩, h3⟩ := NoetherianQuotients.quot_opt (X := siegel g) (𝓕 := thForms N) (𝓕' := forms Γ) hcl' f.fN1 hno hact
    hfin hspc hspc' hs0 hV hW'
  exact ⟨⟨W, h1, h2⟩, h3⟩

end AndrePinkZannierTheory.P
