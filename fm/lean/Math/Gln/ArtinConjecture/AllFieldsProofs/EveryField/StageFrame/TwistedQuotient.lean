import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedCoefficientModule
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocity
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.WeightCharacter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.InducedQuotient
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Basic
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.CharacterTwist
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.FineGroupModule

variable {p n M : ℕ} [Fact p.Prime] {K R R₂ : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  [CommRing R₂] [Algebra ℤ_[p] R₂]

variable (ι : Type) in
def mapRangeSL (φ : R →+* R₂) : (ι →₀ R) →ₛₗ[φ] (ι →₀ R₂) :=
  Finsupp.mapRange.linearMap { toFun := φ, map_add' := φ.map_add, map_smul' := fun a x => φ.map_mul a x }

theorem quo_mapRangeSL (ι : Type) (φ : R →+* R₂) (surj : Function.Surjective φ) :
    FrameConstruction.IsQuo (RingHom.ker φ) (mapRangeSL ι φ) := by
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := Finsupp.mapRange_surjective φ φ.map_zero surj y
    exact ⟨x, rfl⟩
  · have k (i : ι) : x i ∈ RingHom.ker φ := by
      have := DFunLike.congr_fun hx i
      simpa [mapRangeSL] using this
    rw [← Finsupp.sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [show Finsupp.single i (x i) = x i • Finsupp.single i (1 : R) by simp]
    exact Submodule.smul_mem_smul (k i) trivial

open ArtinAllFields.Cx.Ind ArtinAllFields.Cx.Lc in
theorem quo_core_gen [IsSt p R] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) {S T : Set (Pl K)}
    (lev : IsLev p T) (le : S ⊆ T) {δ : Fin n → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {θ : (Af K)ˣ →* Rˣ}
    (cl : IsClassFn T θ) (ι : Type) (φ₂ : R →+* R₂) (surj : Function.Surjective φ₂) {χ : (Af K)ˣ →* Rˣ}
    (sχ : IsLocallyConstant (χ ∘ part T)) (hχ : ∀ x, φ₂ (χ x : R) = 1) :
    Quo (⟨ι →₀ R, piTw X S T θ (piZero X 𝔫 S R (ι →₀ R) (blockDiagonalScalar X 𝔫 S δ)), ⟨∅, ∅⟩⟩ : Hyp n R X T)
      (⟨ι →₀ R₂, piTw X S T ((Units.map (φ₂ : R →* R₂)).comp θ)
        (piZero X 𝔫 S R₂ (ι →₀ R₂) fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x)), ⟨∅, ∅⟩⟩ : Hyp n R₂ X T)
      χ 1 (mapRangeSL ι φ₂) := by
  have lS : IsLev p S := hδ.lev
  have nil : IsNilpotent (p : R) := IsSt.nil
  have nil₂ : IsNilpotent (p : R₂) := by simpa using nil.map φ₂
  have mul := weight_mul_on_fine X 𝔫 δ lS
  have sm := exists_nhds_weight_eq_one_of_isChar X 𝔫 δ hδ
  have mul₂ : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, (fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x)) (a * b) =
      (fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x)) a * (fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x)) b :=
    fun a ha b hb => by simp only [mul a ha b hb, map_mul]
  have sm₂ : ∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U →
      (fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x)) a = 1 := by
    obtain ⟨U, hU, k⟩ := sm
    exact ⟨U, hU, fun a ha m => by simp only [k a ha m, map_one]⟩
  have sθ : IsLocallyConstant (θ ∘ part T) := cl.smooth.comp_continuous (continuous_part T)
  have sθ₂ : IsLocallyConstant ((Units.map (φ₂ : R →* R₂)).comp θ ∘ part T) := sθ.comp (Units.map (φ₂ : R →* R₂))
  have hi := isIndAt_twist X (isIndAt_pi X 𝔫 lS mul sm le (F := ι →₀ R)) sθ
    (π' := piTw X S T θ (piZero X 𝔫 S R (ι →₀ R) (blockDiagonalScalar X 𝔫 S δ))) fun f => by
      rw [piTw, ArtinAllFields.EF.Op.DualOperator.mem_tsub]; simp only [twChr, MonoidHom.comp_apply, cls_part']
  have hi₂ := isIndAt_twist X (isIndAt_pi X 𝔫 lS mul₂ sm₂ le (F := ι →₀ R₂)) sθ₂
    (π' := piTw X S T ((Units.map (φ₂ : R →* R₂)).comp θ)
      (piZero X 𝔫 S R₂ (ι →₀ R₂) fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x))) fun f => by
      rw [piTw, ArtinAllFields.EF.Op.DualOperator.mem_tsub]; simp only [twChr, MonoidHom.comp_apply, cls_part']
  have eu (h : piGrp X 𝔫 lS T) : (piChr X 𝔫 lS (w := fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x)) mul₂ T * (twChr T X ((Units.map (φ₂ : R →* R₂)).comp θ)).comp
      (piGrp X 𝔫 lS T).subtype) h = Units.map (φ₂ : R →* R₂) ((piChr X 𝔫 lS (w := blockDiagonalScalar X 𝔫 S δ) mul T * (twChr T X θ).comp (piGrp X 𝔫 lS T).subtype) h) := by
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul]
    congr 1
  have e (h : piGrp X 𝔫 lS T) : ((piChr X 𝔫 lS (w := fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x)) mul₂ T * (twChr T X ((Units.map (φ₂ : R →* R₂)).comp θ)).comp
      (piGrp X 𝔫 lS T).subtype) h : R₂) = φ₂ ((piChr X 𝔫 lS (w := blockDiagonalScalar X 𝔫 S δ) mul T * (twChr T X θ).comp (piGrp X 𝔫 lS T).subtype) h) := by
    rw [eu]; rfl
  have hom : Hom (⟨ι →₀ R, piTw X S T θ (piZero X 𝔫 S R (ι →₀ R) (blockDiagonalScalar X 𝔫 S δ)), ⟨∅, ∅⟩⟩ : Hyp n R X T)
      (⟨ι →₀ R₂, piTw X S T ((Units.map (φ₂ : R →* R₂)).comp θ)
        (piZero X 𝔫 S R₂ (ι →₀ R₂) fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x)), ⟨∅, ∅⟩⟩ : Hyp n R₂ X T)
      χ 1 (mapRangeSL ι φ₂) :=
    { src := ⟨⟨lev, nil, fun _ => sχ⟩, pos, ⟨by simp, by simp⟩, .inr rfl⟩
      tgt := ⟨⟨lev, nil₂, fun _ => IsLocallyConstant.of_constant _ fun _ _ => rfl⟩, pos, ⟨by simp, by simp⟩, .inr rfl⟩
      types := rfl
      π := fun f hf => (hi₂.mem _).2 (ind_map e (mapRangeSL ι φ₂) ((hi.mem f).1 hf))
      chr := fun x => by simp [hχ] }
  obtain ⟨m, tm⟩ := pi_triv X 𝔫 lS mul sm (T := T)
  have : NeZero m.factorial := ⟨m.factorial_ne_zero⟩
  have lu : IsLocallyConstant (twChr T X θ (N := n)) := sθ.comp_continuous (continuous_cls (N := n) X)
  have hU : (cong m.factorial K n : Set (GA K n)) ∩ {x | twChr T X θ x = 1} ∈ nhds (1 : GA K n) := by
    refine Filter.inter_mem (isOpen_cong.mem_nhds (Subgroup.one_mem _)) ?_
    have := lu.eventually_eq 1
    simp only [map_one] at this
    exact this
  obtain ⟨k, hk⟩ := BorelIwasawa.tower.small _ hU
  have : NeZero k.factorial := ⟨k.factorial_ne_zero⟩
  exact quo_gen _ _ hom (quo_mapRangeSL ι φ₂ surj) (fun x => by simp [hχ]) hi hi₂ e (V := cong k.factorial K n)
    isOpen_cong isCompact_cong (fun h mh => by
      obtain ⟨a1, a2⟩ := hk _ mh
      simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, tm h a1, one_mul]
      exact a2)
    (exists_high X lev _)

theorem quo_core [IsSt p R] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) {S T : Set (Pl K)} (lev : IsLev p T)
    (le : S ⊆ T) {δ : Fin n → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {θ : (Af K)ˣ →* Rˣ} (cl : IsClassFn T θ) (ι : Type)
    (φ₂ : R →+* R₂) (surj : Function.Surjective φ₂) (ker₂ : RingHom.ker φ₂ = Ideal.span {(p : R)}) :
    Quo (⟨ι →₀ R, piTw X S T θ (piZero X 𝔫 S R (ι →₀ R) (blockDiagonalScalar X 𝔫 S δ)), ⟨∅, ∅⟩⟩ : Hyp n R X T)
      (⟨ι →₀ R₂, piTw X S T ((Units.map (φ₂ : R →* R₂)).comp θ)
        (piZero X 𝔫 S R₂ (ι →₀ R₂) fun x => Units.map (φ₂ : R →* R₂) (blockDiagonalScalar X 𝔫 S δ x)), ⟨∅, ∅⟩⟩ : Hyp n R₂ X T)
      1 1 (mapRangeSL ι φ₂) := 
  quo_core_gen X 𝔫 pos lev le hδ cl ι φ₂ surj (χ := 1) (IsLocallyConstant.of_constant _ fun _ _ => rfl) fun _ => by simp

end ArtinAllFieldsProofs.StepFrameModP
