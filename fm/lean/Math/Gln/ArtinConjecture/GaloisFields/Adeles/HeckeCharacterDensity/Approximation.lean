import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.IdeleSplitting
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterDensity.ArchimedeanApproximation
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterDensity.FiniteApproximation
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.e_dens
open ArtinGalois.LocalGlobalCompatibilityInputs ArtinGaloisProofs.HeckeCharacterExtension₂

variable {F : Type} [Field F] [NumberField F]

theorem rS_mem_AS (S : Finset (RamanujanSelberg.Pl F)) (y : (RamanujanSelberg.Ad F)ˣ) : ArtinGaloisProofs.GrunwaldWangTheorem.rS S y ∈ IdelesSupportedOn S := fun v hv => by
  have := ArtinGaloisProofs.GrunwaldWangTheorem.eval_ideleTruncation S y v
  rw [if_neg hv] at this
  exact this

theorem clause1 (S : Finset (RamanujanSelberg.Pl F)) (B : Subgroup (RamanujanSelberg.Ad F)ˣ) (ξ : B →* Circle)
    (hBS : (B : Set (RamanujanSelberg.Ad F)ˣ) = IdelesSupportedOn S) (hξ : Continuous ξ) (C : Set B) {δ : ℝ} (hC : IsCompact C) (hδ : 0 < δ) :
    ∃ χ, IsUnitaryHeckeCharacter₇ χ ∧ ∀ y ∈ C, dist (χ y.1) (ξ y) < δ := by
  have memB : ∀ y, ArtinGaloisProofs.GrunwaldWangTheorem.rS S y ∈ B := fun y => by
    show ArtinGaloisProofs.GrunwaldWangTheorem.rS S y ∈ (B : Set (RamanujanSelberg.Ad F)ˣ)
    rw [hBS]; exact rS_mem_AS S y
  let ξt : (RamanujanSelberg.Ad F)ˣ →* Circle := ξ.comp ((ArtinGaloisProofs.GrunwaldWangTheorem.rS S).codRestrict B memB)
  have ξtc : Continuous ξt := hξ.comp ((ArtinGaloisProofs.GrunwaldWangTheorem.continuous_ideleTruncation S).subtype_mk _)
  have ξtB : ∀ y : B, ξt y.1 = ξ y := fun y => by
    show ξ ⟨ArtinGaloisProofs.GrunwaldWangTheorem.rS S y.1, _⟩ = ξ y
    congr 1
    refine Subtype.ext (ArtinGaloisProofs.GrunwaldWangTheorem.rS_eq_self_of_trivial_outside S y.1 fun v hv => ?_)
    have h := y.2
    change y.1 ∈ (B : Set (RamanujanSelberg.Ad F)ˣ) at h
    rw [hBS] at h
    exact h v hv
  let η : AutomorphicRepresentationsGL.IdeleGroup₃ F →* ℂˣ := Circle.toUnits.comp (ξt.comp (Φ (F := F)).symm.toMulEquiv.toMonoidHom)
  have ηv : ∀ x, (η x : ℂ) = ξt ((Φ (F := F)).symm x) := fun x => rfl
  have ηn : ∀ x, ‖(η x : ℂ)‖ = 1 := fun x => by rw [ηv]; exact Circle.norm_coe _
  have ηc : Continuous η := by
    have h : Continuous fun x => (η x : ℂ) :=
      continuous_subtype_val.comp (ξtc.comp (Φ (F := F)).symm.toHomeomorph.continuous)
    exact Units.continuous_iff.2 ⟨h, h.inv₀ fun x => by rw [ηv]; exact Circle.coe_ne_zero _⟩
  let cinf : (AutomorphicRepresentationsGL.RP F → ℝˣ) × (AutomorphicRepresentationsGL.CP F → ℂˣ) →* ℂˣ := η.comp (MonoidHom.inl _ _)
  have cinfc : Continuous cinf := ηc.comp (continuous_id.prodMk continuous_const)
  have hCc : IsCompact ((fun y : B => Φ (F := F) y.1) '' C) :=
    hC.image ((Φ (F := F)).continuous.comp continuous_subtype_val)
  obtain ⟨χa, χau, χah⟩ := arch cinf cinfc (fun x => ηn _) (Prod.fst '' ((fun y : B => Φ (F := F) y.1) '' C))
    (hCc.image continuous_fst) (half_pos hδ)
  have χan : ∀ x, ‖((χa.χ x : ℂˣ) : ℂ)‖ = 1 := χau
  let τ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* ℂˣ := η.comp (MonoidHom.inr _ _) * ((χa.χ.comp (MonoidHom.inr _ _)).comp (pS S))⁻¹
  have τv : ∀ a, (τ a : ℂ) = (η (1, a) : ℂ) * ((χa.χ (1, pS S a) : ℂˣ) : ℂ)⁻¹ := fun a => by
    show ((η (1, a) * (χa.χ (1, pS S a))⁻¹ : ℂˣ) : ℂ) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
  have τc : Continuous τ :=
    (ηc.comp (continuous_const.prodMk continuous_id)).mul
      ((χa.cont.comp (continuous_const.prodMk continuous_id)).comp (pS_cont S)).inv
  have τn : ∀ a, ‖(τ a : ℂ)‖ = 1 := fun a => by rw [τv, norm_mul, norm_inv, ηn, χan, inv_one, mul_one]
  have hSupp : ∀ a ∈ Prod.snd '' ((fun y : B => Φ (F := F) y.1) '' C), ∀ v ∉ S, a.val v = 1 := by
    rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩ v hv
    have h := y.2
    change y.1 ∈ (B : Set (RamanujanSelberg.Ad F)ˣ) at h
    rw [hBS] at h
    exact h v hv
  obtain ⟨μ, μu, μinf, μh⟩ := fin S τ τc τn (Prod.snd '' ((fun y : B => Φ (F := F) y.1) '' C))
    (hCc.image continuous_snd) hSupp (half_pos hδ)
  have μn : ∀ x, ‖((μ.χ x : ℂˣ) : ℂ)‖ = 1 := μu
  let χ : AutomorphicRepresentationsGL.Hecke F := ⟨χa.χ * μ.χ, χa.cont.mul μ.cont, fun a => by
    show χa.χ _ * μ.χ _ = 1
    rw [χa.triv, μ.triv, mul_one]⟩
  have χn : ∀ x, ‖((χ.χ x : ℂˣ) : ℂ)‖ = 1 := fun x => by
    show ‖((χa.χ x * μ.χ x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, χan, μn, one_mul]
  let χ' : (RamanujanSelberg.Ad F)ˣ →* Circle := SolubleTowers.Xc.toC (χ.χ.comp (Φ (F := F)).toMulEquiv.toMonoidHom) fun g => χn _
  have χ'v : ∀ g, (χ' g : ℂ) = χ.χ (Φ g) := fun g => rfl
  refine ⟨χ', ⟨SolubleTowers.Xc.continuous_toCircle_character _ _ (χ.cont.comp (Φ (F := F)).toHomeomorph.continuous), fun y => Circle.ext ?_⟩,
    fun y hy => ?_⟩
  · rw [χ'v, Φ_rat, χ.triv, Units.val_one, Circle.coe_one]
  · set x := Φ (F := F) y.1 with hx
    have hx1 : x.1 ∈ Prod.fst '' ((fun y : B => Φ (F := F) y.1) '' C) := ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    have hx2 : x.2 ∈ Prod.snd '' ((fun y : B => Φ (F := F) y.1) '' C) := ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    have hsplit : x = (x.1, 1) * (1, x.2) := by ext <;> simp
    have hpx : pS S x.2 = x.2 := pS_fix S x.2 (hSupp x.2 hx2)
    have e1 : (χ' y.1 : ℂ) = ((χa.χ (x.1, 1) : ℂˣ) : ℂ) * ((χa.χ (1, x.2) : ℂˣ) : ℂ) * ((μ.χ (1, x.2) : ℂˣ) : ℂ) := by
      rw [χ'v, ← hx]
      show ((χa.χ x * μ.χ x : ℂˣ) : ℂ) = _
      conv_lhs => rw [hsplit]
      rw [map_mul, map_mul, μinf, one_mul, Units.val_mul, Units.val_mul]
    have e2 : (ξ y : ℂ) = (cinf x.1 : ℂ) * ((τ x.2 : ℂˣ) : ℂ) * ((χa.χ (1, x.2) : ℂˣ) : ℂ) := by
      have h1 : (ξ y : ℂ) = (η x : ℂ) := by
        rw [ηv, ← ξtB y, hx, ContinuousMulEquiv.symm_apply_apply]
      rw [h1, τv, hpx]
      conv_lhs => rw [hsplit]
      have h0 : ((χa.χ (1, x.2) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      rw [map_mul, Units.val_mul]
      show (η (x.1, 1) : ℂ) * (η (1, x.2) : ℂ) = (η (x.1, 1) : ℂ) * ((η (1, x.2) : ℂ) * ((χa.χ (1, x.2) : ℂˣ) : ℂ)⁻¹) *
        ((χa.χ (1, x.2) : ℂˣ) : ℂ)
      field_simp
    have hA := χah x.1 hx1
    have hM := μh x.2 hx2
    show dist (χ' y.1 : ℂ) (ξ y : ℂ) < δ
    rw [dist_eq_norm, e1, e2]
    set A := ((χa.χ (x.1, 1) : ℂˣ) : ℂ)
    set P := ((χa.χ (1, x.2) : ℂˣ) : ℂ)
    set M := ((μ.χ (1, x.2) : ℂˣ) : ℂ)
    set c := (cinf x.1 : ℂ)
    set T := ((τ x.2 : ℂˣ) : ℂ)
    have hP : ‖P‖ = 1 := χan _
    have hc : ‖c‖ = 1 := ηn _
    have hMn : ‖M‖ = 1 := μn _
    calc ‖A * P * M - c * T * P‖ = ‖P‖ * ‖(A - c) * M + c * (M - T)‖ := by
          rw [← norm_mul]; congr 1; ring
      _ ≤ ‖P‖ * (‖A - c‖ * ‖M‖ + ‖c‖ * ‖M - T‖) := by
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ = ‖A - c‖ + ‖M - T‖ := by rw [hP, hMn, hc]; ring
      _ < δ / 2 + δ / 2 := add_lt_add hA hM
      _ = δ := add_halves δ

end ArtinGaloisProofs.e_dens
