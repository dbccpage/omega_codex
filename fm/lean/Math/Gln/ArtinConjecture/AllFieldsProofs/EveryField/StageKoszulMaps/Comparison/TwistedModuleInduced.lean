import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.TwistedWeightCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModuleNaturality
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedCoefficientModule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Op.DualOperator ArtinAllFieldsProofs.FineGroupModule ArtinAllFieldsProofs.StepFrameModP Topology
variable {p n M : ℕ} [Fact p.Prime] {K R F : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup F] [Module R F]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)}

abbrev cθ (S : Set (Pl K)) (θ : (Af K)ˣ →* Rˣ) : GA K n →* Rˣ := (θ.comp X.cls).comp (part S)

theorem unit_smul_eq (u : Rˣ) (v : F) : u • v = (u : R) • v := rfl

theorem tsub_piZero (θ : (Af K)ˣ →* Rˣ) (hθ : IsLocallyConstant θ) (w : GA K n → Rˣ) :
    tsub X S θ (piZero X 𝔫 S R F w) = piZero X 𝔫 S R F (fun x => w x * (cθ X S θ x)⁻¹) := by
  have hc : ∀ᶠ z : GA K n in 𝓝 1, cθ X S θ z = 1 := by
    have c : IsLocallyConstant fun x : GA K n => θ (X.cls (part S x)) :=
      hθ.comp_continuous (f := fun x : GA K n => X.cls (part S x)) (by fun_prop)
    exact (c.isOpen_fiber 1).mem_nhds (by simp)
  have inv1 : ∀ u : Rˣ, (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := fun u => by simp
  ext f
  rw [mem_tsub]
  constructor
  · rintro ⟨h1, h2, C, hC, h3⟩
    refine ⟨fun b hb g => ?_, (h2.and hc).mono fun z hz a => ?_, C, hC, fun g hg => ?_⟩
    · have h := h1 (b.1, (), (w b.1 : R)) ⟨hb.1, rfl⟩ g
      change (w b.1 : R) • (((cθ X S θ (g * b.1))⁻¹ : Rˣ) : R) • f (g * b.1) = (((cθ X S θ g)⁻¹ : Rˣ) : R) • f g at h
      rw [hb.2]
      change ((w b.1 * (cθ X S θ b.1)⁻¹ : Rˣ) : R) • f (g * b.1) = f g
      have e := congrArg (fun v => (cθ X S θ g : R) • v) h
      simp only [smul_smul, inv1, one_smul] at e
      rw [← e]
      congr 1
      rw [map_mul, mul_inv_rev, Units.val_mul, Units.val_mul]
      linear_combination (-(↑(w b.1) * ↑(cθ X S θ b.1)⁻¹)) * inv1 (cθ X S θ g)
    · have e := hz.1 a
      change (((cθ X S θ (z * a))⁻¹ : Rˣ) : R) • f (z * a) = (((cθ X S θ a)⁻¹ : Rˣ) : R) • f a at e
      rw [map_mul, hz.2, one_mul] at e
      have e2 := congrArg (fun v => (cθ X S θ a : R) • v) e
      simpa only [smul_smul, inv1, one_smul] using e2
    · have e := h3 g (fun b hb => hg (b.1, b.2.1, ((w b.1 * (cθ X S θ b.1)⁻¹ : Rˣ) : R)) ⟨hb.1, rfl⟩)
      change (((cθ X S θ g)⁻¹ : Rˣ) : R) • f g = 0 at e
      have e2 := congrArg (fun v => (cθ X S θ g : R) • v) e
      simpa only [smul_smul, inv1, one_smul, smul_zero] using e2
  · rintro ⟨h1, h2, C, hC, h3⟩
    refine ⟨fun b hb g => ?_, (h2.and hc).mono fun z hz a => ?_, C, hC, fun g hg => ?_⟩
    · have h := h1 (b.1, (), ((w b.1 * (cθ X S θ b.1)⁻¹ : Rˣ) : R)) ⟨hb.1, rfl⟩ g
      change ((w b.1 * (cθ X S θ b.1)⁻¹ : Rˣ) : R) • f (g * b.1) = f g at h
      rw [hb.2]
      change (w b.1 : R) • (((cθ X S θ (g * b.1))⁻¹ : Rˣ) : R) • f (g * b.1) = (((cθ X S θ g)⁻¹ : Rˣ) : R) • f g
      rw [← h, smul_smul, smul_smul]
      congr 1
      rw [map_mul, mul_inv_rev, Units.val_mul, Units.val_mul]
      ring
    · change (((cθ X S θ (z * a))⁻¹ : Rˣ) : R) • f (z * a) = (((cθ X S θ a)⁻¹ : Rˣ) : R) • f a
      rw [map_mul, hz.2, one_mul, hz.1 a]
    · change (((cθ X S θ g)⁻¹ : Rˣ) : R) • f g = 0
      rw [h3 g (fun b hb => hg (b.1, b.2.1, (w b.1 : R)) ⟨hb.1, rfl⟩), smul_zero]


theorem piTw_eq_piZero_weight (δ : Fin n → (Af K)ˣ →* Rˣ) (θ : (Af K)ˣ →* Rˣ) (hθ : IsLocallyConstant θ) (nil : IsNilpotent (p : R))
    (sm : ∀ i, IsLocallyConstant (δ i ∘ part S)) :
    piTw X S S θ (piZero X 𝔫 S R F (blockDiagonalScalar X 𝔫 S δ)) = piZero X 𝔫 S R F (fun x => blockDiagonalScalar X 𝔫 S δ x * (cθ X S θ x)⁻¹) := by
  show tsub X S θ (pi p S S _) = _
  rw [pi_piZero_self X 𝔫 (exists_nhds_weight_eq_one X 𝔫 δ nil sm), tsub_piZero X 𝔫 θ hθ]

end ArtinAllFieldsProofs.StageKoszulMapReduction
