import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.DeepPlaceProduct
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.EllipticComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.TwistedCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Duality.SelfDual
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open DworkFamily.St ArtinGalois.FieldTowers

theorem sc_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (hs : σ.SC) : τ.SC := by
  obtain ⟨e, he⟩ := h
  intro i hi hin
  have hσ := hs i hi hin
  rw [eq_top_iff]
  have hmap : Submodule.map e.toLinearMap (Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a})
      ≤ Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : τ.V), c = τ.π (RamanujanSelberg.uni u) a - a} := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨c, ⟨u, a, rfl⟩, rfl⟩
    refine ⟨u, e a, ?_⟩
    have h1 := he (RamanujanSelberg.uni u) a
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at h1
    simp only [LinearEquiv.coe_coe, map_sub, h1]
  rw [hσ, Submodule.map_top, LinearEquiv.range] at hmap
  exact hmap

theorem le_one_of_pow_bdd {x a C : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (h : ∀ m : ℕ, x ^ m * a ≤ C) : x ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / a) hc
  have := h m
  rw [div_lt_iff₀ ha] at hm
  linarith

theorem norm_centralCharacter_cuspForm {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ)
    (Z : (RamanujanSelberg.Ad F)ˣ) : ‖((ArtinGaloisProofs.FamilyCount.ccU h Z : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨C, hC⟩ := h.bdd
  have hp := ArtinGaloisProofs.FamilyCount.pt_ne h
  have ha : 0 < ‖φ (ArtinGaloisProofs.FamilyCount.pt h)‖ := norm_pos_iff.2 hp
  have key : ∀ Y : (RamanujanSelberg.Ad F)ˣ, ‖((ArtinGaloisProofs.FamilyCount.ccU h Y : ℂˣ) : ℂ)‖ ≤ 1 := by
    intro Y
    refine le_one_of_pow_bdd (C := C) (norm_nonneg _) ha fun m => ?_
    have e1 := ArtinGaloisProofs.FamilyCount.cuspForm_scalar_mul_eq_centralCharacter_mul h (Y ^ m) (ArtinGaloisProofs.FamilyCount.pt h)
    rw [map_pow, Units.val_pow_eq_pow_val] at e1
    rw [← norm_pow, ← norm_mul, ← e1]
    exact hC _
  refine le_antisymm (key Z) ?_
  have h2 := key Z⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h2
  have hpos : 0 < ‖((ArtinGaloisProofs.FamilyCount.ccU h Z : ℂˣ) : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  rwa [inv_le_one₀ hpos] at h2

theorem exists_unitary_centralCharacter_component {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (w : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n)
    (hl : ArtinGalois.Aut.Loc w f.φ σ) : ∃ ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ, σ.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1 :=
  ⟨_, ArtinGaloisProofs.FamilyCount.isCentralCharacter_local_component f w σ hl, fun a => norm_centralCharacter_cuspForm f.cusp _⟩

theorem generic_of_whittaker_ne_zero₂ {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ₀ : AddChar x.K Circle) (hc : Continuous ψ₀) (hne : ψ₀ ≠ 1)
    (W : x.G n → ℂ) (hW : W ∈ σ.Wh ψ₀) (hW0 : W ≠ 0) : σ.Generic := by
  intro ψ hψc hψne
  obtain ⟨a, ha, rfl⟩ := ArtinGalois.F3G.selfDual_holds x ψ₀ ψ hc hne hψc hψne
  exact ArtinGalois.F3G.genTwist_holds x n σ ψ₀ a ha ⟨W, hW, hW0⟩

theorem inv_cont {x : LocalCorrespondence.LF} (ψ : AddChar x.K Circle) (hc : Continuous ψ) : Continuous ⇑(ψ⁻¹) := by
  have : ⇑(ψ⁻¹) = fun y => (ψ y)⁻¹ := by
    funext y; exact AddChar.inv_apply' ψ y
  rw [this]
  exact hc.inv

theorem inv_ne {x : LocalCorrespondence.LF} (ψ : AddChar x.K Circle) (hne : ψ ≠ 1) : ψ⁻¹ ≠ 1 := fun h => hne (inv_eq_one.1 h)

theorem centralCharacter_dual_inv {x : LocalCorrespondence.LF} {n : ℕ} {σ₁ σ₂ : LocalCorrespondence.Irr x n} (hd : σ₁.IsDual σ₂) {ω : x.Kˣ →* ℂˣ}
    (h : σ₁.IsCentralCharacter ω) : σ₂.IsCentralCharacter ω⁻¹ := by
  obtain ⟨B, hB0, hBi⟩ := hd
  let R : Subrepresentation σ₂.π := ⟨LinearMap.ker B.flip, fun g b hb => by
    rw [LinearMap.mem_ker] at hb ⊢
    ext a
    have e1 := hBi g (σ₁.π g⁻¹ a) b
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e1
    simp only [LinearMap.flip_apply, LinearMap.zero_apply]
    rw [e1]
    have := LinearMap.congr_fun hb (σ₁.π g⁻¹ a)
    simpa using this⟩
  haveI := σ₂.irr
  intro z b
  rcases eq_bot_or_eq_top R with hR | hR
  · have hk : LinearMap.ker B.flip = ⊥ := congrArg Subrepresentation.toSubmodule hR
    apply LinearMap.ker_eq_bot.1 hk
    ext a
    simp only [LinearMap.flip_apply]
    have e2 : σ₁.π (RamanujanSelberg.blockScalarDiagonal n z) (((ω z : ℂ))⁻¹ • a) = a := by
      rw [map_smul, h z a, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    have e1 := hBi (RamanujanSelberg.blockScalarDiagonal n z) (((ω z : ℂ))⁻¹ • a) b
    rw [e2] at e1
    rw [e1]
    simp [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  · exfalso
    apply hB0
    have hk : LinearMap.ker B.flip = ⊤ := congrArg Subrepresentation.toSubmodule hR
    ext a b
    have := LinearMap.congr_fun (LinearMap.ker_eq_top.1 hk ▸ (rfl : B.flip b = B.flip b)) a
    have hb : b ∈ LinearMap.ker B.flip := hk ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hb
    have := LinearMap.congr_fun hb a
    simpa using this

end ArtinGaloisProofs.SplitPlacesMass
