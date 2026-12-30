import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem loc_inj {w : RamanujanSelberg.Pl F} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} {T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ)}
    (hT0 : T ≠ 0) (hTe : ∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding w g)) : Function.Injective T := by
  let W : Subrepresentation σ.π := ⟨LinearMap.ker T, fun g y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    funext x
    rw [hTe, hy]
    rfl⟩
  haveI := σ.irr
  rcases eq_bot_or_eq_top W with h | h
  · have hk : LinearMap.ker T = ⊥ := by
      have := congrArg Subrepresentation.toSubmodule h
      exact this
    exact LinearMap.ker_eq_bot.1 hk
  · exfalso
    apply hT0
    have hk : LinearMap.ker T = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact LinearMap.ker_eq_top.1 hk

theorem loc_cc (f : RamanujanSelberg.Form F) (w : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (hl : ArtinGalois.Aut.Loc w f.φ σ) :
    ∃ ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ, σ.IsCentralCharacter ω := by
  obtain ⟨hs, T, hT0, hTe, hTc⟩ := hl
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 f.cusp.ne
  have h0' : f.φ g0 ≠ 0 := h0
  set c := ArtinGaloisProofs.F8B_cen.cc f.φ g0 with hc
  have descentField1 : ∀ (y : σ.V) (Z : (RamanujanSelberg.Ad F)ˣ) (x : RamanujanSelberg.G F f.n), T y (RamanujanSelberg.blockScalarDiagonal f.n Z * x) = c Z * T y x := by
    intro y Z x
    by_cases hy : T y = 0
    · rw [hy]; simp
    obtain ⟨g1, h1⟩ := Function.ne_iff.1 hy
    have h1' : T y g1 ≠ 0 := h1
    have hex : ∀ᶠ u in Filter.cofinite, ∃ a, RamanujanSelberg.Sat u f.φ a ∧ RamanujanSelberg.Sat u (T y) a := by
      filter_upwards [hs, (hTc y hy).2] with u hu hu'
      obtain ⟨a, ha⟩ := hu
      exact ⟨a, ha, hu' a ha⟩
    rw [hc, ArtinGaloisProofs.F8B_cen.cc_eq f.cusp (hTc y hy).1 h0' h1' hex Z]
    exact ArtinGaloisProofs.F8B_cen.cc_spec (hTc y hy).1 h1' Z x
  have hinj := loc_inj hT0 hTe
  have hne : ∀ Z : (RamanujanSelberg.Ad F)ˣ, c Z ≠ 0 := by
    intro Z hZ
    have := ArtinGaloisProofs.F8B_cen.cc_mul f.cusp h0' Z Z⁻¹
    rw [mul_inv_cancel, ArtinGaloisProofs.F8B_cen.cc_one h0', ← hc, hZ, zero_mul] at this
    exact one_ne_zero this
  let ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ :=
    { toFun := fun z => Units.mk0 (c (ArtinGaloisProofs.F8B_cen.loc w z)) (hne _)
      map_one' := by
        apply Units.ext
        simp only [map_one, Units.val_mk0, hc]
        exact ArtinGaloisProofs.F8B_cen.cc_one h0'
      map_mul' := fun a b => by
        apply Units.ext
        simp only [map_mul, Units.val_mk0, Units.val_mul, hc]
        exact ArtinGaloisProofs.F8B_cen.cc_mul f.cusp h0' _ _ }
  refine ⟨ω, fun z y => hinj ?_⟩
  funext x
  rw [hTe, ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, descentField1, LinearMap.map_smul]
  rfl

end ArtinGaloisProofs.FamilyCount
