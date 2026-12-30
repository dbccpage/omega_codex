import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.KrullTopology

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem mem_gal_galoisClosure {F E : Fld} {k : AbsGaloisRat} (h : ∀ g ∈ Gal F, g⁻¹ * k * g ∈ Gal E) : k ∈ Gal (RelativeGaloisClosure F E) := by
  have : RelativeGaloisClosure F E ≤ IntermediateField.fixedField (Subgroup.zpowers k) := by
    refine iSup_le fun g => ?_
    rw [fix_iff]
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (mem_Gal.mp (h g g.2)) y hy
    have h2 : (g : AbsGaloisRat) ((((g : AbsGaloisRat))⁻¹ * k * (g : AbsGaloisRat)) y) = k ((g : AbsGaloisRat) y) := by simp [AlgEquiv.mul_apply]
    rw [h1] at h2
    exact h2.symm
  rw [fix_iff] at this
  exact mem_Gal.mpr this

theorem Gal_conj' {F W : Fld} (hS : Stab F W) {g k : AbsGaloisRat} (hg : g ∈ Gal F) (hk : k ∈ Gal W) : g⁻¹ * k * g ∈ Gal W := by
  have := Gal_conj hS (inv_mem hg) hk
  simpa using this

theorem close_a {F W Ω : Fld} [FiniteDimensional ℚ W] (hFW : F ≤ W) (hSW : Stab F W) {e n : ℕ} (ho : Odd e)
    (hcop : Nat.Coprime e n) (hn : ∀ g ∈ Gal F, g ^ n ∈ Gal W) (hΩ : Allowed F W Ω)
    (hmax : ∀ Ω', Allowed F W Ω' → Ω ≤ Ω' → Ω' ≤ Ω) {F' F'' : Fld} (h2 : F' ≤ Ω) [FiniteDimensional ℚ F']
    (hc : CycExt e F' F'') : F'' ≤ Ω := by
  obtain ⟨hFΩ, hSΩ, hTΩ, hPΩ, hdis⟩ := hΩ
  obtain ⟨m, hm⟩ := exists_derived_le_gal_of_prosoluble hPΩ h2
  have hT' : TotReal F' := fun c hc x hx => hTΩ c hc x (h2 hx)
  have he : ∀ h ∈ Gal Ω, h ^ e ∈ Gal (RelativeGaloisClosure F F'') := by
    intro h hh
    apply mem_gal_galoisClosure
    intro g hg
    have hc' := Gal_conj' hSΩ hg hh
    have := cyc_pow hc _ (Gal_anti h2 hc')
    have hpow : (g⁻¹ * h * g) ^ e = g⁻¹ * h ^ e * g := by
      have := conj_pow (a := g⁻¹) (b := h) (i := e)
      simpa using this
    rw [hpow] at this
    exact this
  have hab := absorb ⟨hFΩ, hSΩ, hTΩ, hPΩ, hdis⟩ hmax (stable_galoisClosure F F'') (totallyReal_galoisClosure (TotReal_cyc ho hT' hc))
    (prosoluble_galoisClosure_of_cyclic hm hc) (disj hFΩ hFW hSW hdis hcop he hn)
  exact (le_galoisClosure F F'').trans hab

end ArtinGaloisProofs.b1_omega
