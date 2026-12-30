import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedCoefficientModule
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.TwistedFunctionSpaces
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.CharacterTwist
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.InducedFaceModule
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.TwistedQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory ArtinAllFields ArtinAllFields.Cx ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Op.DualOperator ArtinAllFieldsProofs.FineGroupModule ArtinAllFieldsProofs.StepFrameModP

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (S : Set (Pl K))

variable (p) in
abbrev thH (χ : (Af K)ˣ →* Rˣ) : (Af K)ˣ →* Rˣ := χ / eps p .univ R

abbrev highLastCharacter (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (χ : (Af K)ˣ →* Rˣ) : (Af K)ˣ →* Rˣ := (δ (Fin.last n) / χ).comp (part S)

abbrev piZ (F : Type) [AddCommGroup F] [Module R F] (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) : Submodule R (GA K n → F) :=
  piZero X 𝔫 S R F (blockDiagonalScalar X 𝔫 S (Fin.init δ))

def mapRangeQ (ι : Type) {R₂ : Type} [CommRing R₂] (φ : R →+* R₂) : (ι →₀ R) →ₛₗ[φ] (ι →₀ R₂) :=
  Finsupp.mapRange.linearMap { toFun := φ, map_add' := φ.map_add, map_smul' := fun a x => φ.map_mul a x }

variable {S}

theorem tH (lev : IsLev p S) (nil : IsNilpotent (p : R)) {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {χ : (Af K)ˣ →* Rˣ}
    (cl : IsClassFn S χ) (F : Type) [AddCommGroup F] [Module R F] :
    IsCoeffTwist X S χ (X.ind S (Face.twSub X S 1 (piZ X 𝔫 S F δ)) (δ (Fin.last n))) (X.ind S (piTw X S S (thH p χ) (piZ X 𝔫 S F δ)) (highLastCharacter S δ χ)) := by
  have e : ∀ x, highLastCharacter S δ χ (part S x) * χ (part S x) = δ (Fin.last n) (part S x) := fun x => by
    simp only [highLastCharacter, MonoidHom.comp_apply, _root_.ArtinAllFields.Cx.part_part, Set.inter_self, MonoidHom.div_apply, div_mul_cancel]
  have h1 := tw_tsub X (X.ind S (Face.twSub X S 1 (piZ X 𝔫 S F δ)) (δ (Fin.last n))) cl
  rw [tw_ind e, tsub_twSub] at h1
  have hπ : piTw X S S (thH p χ) (piZ X 𝔫 S F δ) = tsub X S (χ / eps p .univ R) (piZ X 𝔫 S F δ) := by
    rw [piTw, pi_piZero_self X 𝔫 (exists_nhds_weight_eq_one X 𝔫 (Fin.init δ) nil fun i => hδ.smooth i.castSucc)]
  rw [hπ]
  exact h1

theorem qH [IsSt p R] (pos : n ≠ 0) (lev : IsLev p S) {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {χ : (Af K)ˣ →* Rˣ}
    (cl : IsClassFn S χ) (ι : Type) (𝔟 : Ideal R) (ne : 𝔟 ≠ ⊤) (hp : (p : R) ∈ 𝔟)
    (hb : ∀ a, (δ (Fin.last n) (part S a) : R) - χ (part S a) ∈ 𝔟) :
    FrameConstruction.Quo (⟨ι →₀ R, piTw X S S (thH p χ) (piZ X 𝔫 S (ι →₀ R) δ), ⟨∅, ∅⟩⟩ : Hyp n R X S)
      (⟨ι →₀ R ⧸ 𝔟, piTw X S S ((Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp χ)
        (piZero X 𝔫 S (R ⧸ 𝔟) (ι →₀ R ⧸ 𝔟) fun x => Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟) (blockDiagonalScalar X 𝔫 S (Fin.init δ) x)), ⟨∅, ∅⟩⟩ :
        Hyp n (R ⧸ 𝔟) X S)
      (highLastCharacter S δ χ) 1 (mapRangeQ ι (Ideal.Quotient.mk 𝔟)) := by
  have nil := hδ.nil
  have hδ' : IsChar p S (Fin.init δ) := ⟨hδ.lev, hδ.nil, fun i => hδ.smooth i.castSucc⟩
  have clθ : IsClassFn S ⇑(thH p χ) := cls_map₂ cl (cls_eps X lev nil) (· / ·)
  have ch : ((p : R ⧸ 𝔟)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔟), Ideal.Quotient.eq_zero_iff_mem]; exact hp
  have sχ : IsLocallyConstant (highLastCharacter S δ χ ∘ part S) := by
    have e : highLastCharacter S δ χ ∘ part S = fun x => δ (Fin.last n) (part S x) / χ (part S x) := funext fun x => by
      simp only [Function.comp_apply, highLastCharacter, MonoidHom.coe_comp, part_part, Set.inter_self, MonoidHom.div_apply]
    rw [e]
    exact IsLocallyConstant.div (hδ.smooth (Fin.last n)) (cl.smooth.comp_continuous (Lc.continuous_part ..))
  have hχ : ∀ x, Ideal.Quotient.mk 𝔟 (highLastCharacter S δ χ x : R) = 1 := fun x => by
    show Ideal.Quotient.mk 𝔟 (((δ (Fin.last n) / χ) (part S x) : Rˣ) : R) = 1
    rw [MonoidHom.div_apply, div_eq_mul_inv, Units.val_mul, map_mul, Ideal.Quotient.eq.mpr (hb x), ← map_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have e1 : ∀ x, Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟) (eps p .univ R x) = 1 := fun x => Units.ext (by
    rw [Units.coe_map, Units.val_one]
    exact (FrameConstruction.eps_map nil (Ideal.Quotient.mk 𝔟) .univ x).trans (by rw [FrameConstruction.eps_one X ch .univ x]; rfl))
  have hε : (Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp (thH p χ) = (Units.map (Ideal.Quotient.mk 𝔟 : R →* R ⧸ 𝔟)).comp χ := by
    ext1 x
    simp only [MonoidHom.comp_apply, thH, MonoidHom.div_apply, map_div, e1, div_one]
  have q := quo_core_gen X 𝔫 pos lev le_rfl hδ' clθ ι (Ideal.Quotient.mk 𝔟) Ideal.Quotient.mk_surjective sχ hχ
  rw [hε] at q
  exact q

end ArtinAllFieldsProofs.StageKoszulMapReduction
