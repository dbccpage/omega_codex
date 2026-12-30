import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.TransferReduction
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.DecompositionSurjective

noncomputable section

namespace PadicSections
namespace G

theorem grdR1TransLiftF_dec {L T : Type} [Field L] [Field T] [Algebra L T] [IsGalois L T]
    (V : ValuationSubring T) (E₁ : IntermediateField L T) (σ : T ≃ₐ[L] T)
    (hk : ∀ y ∈ E₁, σ y ∈ V ↔ y ∈ V) :
    ∃ τ₁ : T ≃ₐ[L] T, (∀ y ∈ E₁, τ₁ y = σ y) ∧ ∀ y, τ₁ y ∈ V ↔ y ∈ V := by
  haveI : IsGalois E₁ T := IsGalois.tower_top_of_isGalois L E₁ T
  let V' : ValuationSubring T := V.comap σ.toRingEquiv.toRingHom
  have h : V'.comap (algebraMap E₁ T) = V.comap (algebraMap E₁ T) := by
    ext ⟨y, hy⟩
    simp only [ValuationSubring.mem_comap, V']
    exact hk y hy
  obtain ⟨ρ, hρ⟩ := ValConjTrans.trans V' V h
  refine ⟨σ * ρ.restrictScalars L, fun y hy => ?_, fun y => ?_⟩
  · rw [AlgEquiv.mul_apply]
    congr 1
    exact ρ.commutes ⟨y, hy⟩
  · rw [AlgEquiv.mul_apply]
    have := hρ y
    simp only [ValuationSubring.mem_comap, V'] at this
    exact this


theorem grdR1TransLiftF_res {L E : Type} [Field L] [Field E] [Algebra L E] [FiniteDimensional L E]
    [IsGalois L E] (F : IntermediateField L E) (W : ValuationSubring E) (t : E ≃ₐ[L] E)
    (htk : ∀ y, t y ∈ W ↔ y ∈ W) (hti : ∀ y ∈ F, y ∈ W → W.valuation (t y - y) < 1) :
    ∃ e : E ≃ₐ[L] E, (∀ y ∈ F, e y = t y) ∧ (∀ y, e y ∈ W ↔ y ∈ W) ∧
      ∀ y ∈ W, W.valuation (e y - y) < 1 := by
  haveI : IsGalois F E := IsGalois.tower_top_of_isGalois L F E
  haveI : FiniteDimensional F E := FiniteDimensional.right L F E
  let tW : W ≃+* W :=
    { toFun := fun a => ⟨t a, (htk a).2 a.2⟩
      invFun := fun a => ⟨t.symm a, by
        have h := htk (t.symm (a : E))
        rw [AlgEquiv.apply_symm_apply] at h
        exact h.1 a.2⟩
      left_inv := fun a => by ext; simp
      right_inv := fun a => by ext; simp
      map_mul' := fun a b => by ext; simp
      map_add' := fun a b => by ext; simp }
  let bar : IsLocalRing.ResidueField W ≃+* IsLocalRing.ResidueField W := IsLocalRing.ResidueField.mapEquiv tW
  have hbar : ∀ a : W, bar (IsLocalRing.residue W a) = IsLocalRing.residue W (tW a) := fun a => rfl
  letI := (grdResGalMap (K := F) W).toAlgebra
  have hcomm : ∀ r : IsLocalRing.ResidueField (W.comap (algebraMap F E)),
      bar (grdResGalMap (K := F) W r) = grdResGalMap (K := F) W r := by
    intro r
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective r
    unfold grdResGalMap
    rw [IsLocalRing.ResidueField.map_residue, hbar]
    apply (Ideal.Quotient.eq).2
    rw [ValuationSubring.valuation_lt_one_iff]
    have hb : ((b : F) : E) ∈ F := (b : F).2
    have := hti _ hb b.2
    convert this using 2
    rfl
  let τb : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap F E))]
      IsLocalRing.ResidueField W := { bar with commutes' := hcomm }
  obtain ⟨δ, hδk, hδr⟩ := (GrdResSurj_holds F E W).2 τb
  refine ⟨t * (δ.restrictScalars L)⁻¹, fun y hy => ?_, fun y => ?_, fun y hy => ?_⟩
  · rw [AlgEquiv.mul_apply]
    congr 1
    have : δ y = y := δ.commutes ⟨y, hy⟩
    show δ.symm y = y
    rw [AlgEquiv.symm_apply_eq]
    exact this.symm
  · rw [AlgEquiv.mul_apply, htk]
    show δ.symm y ∈ W ↔ y ∈ W
    have h := hδk (δ.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  · set b := δ.symm y with hbdef
    have hbW : b ∈ W := by
      have h := hδk b
      rw [hbdef, AlgEquiv.apply_symm_apply] at h
      exact h.1 hy
    have hyb : δ b = y := by rw [hbdef, AlgEquiv.apply_symm_apply]
    have hs : δ b ∈ W := hyb ▸ hy
    have e1 := hδr b hbW hs
    have e2 : τb (IsLocalRing.residue W ⟨b, hbW⟩) = IsLocalRing.residue W (tW ⟨b, hbW⟩) := rfl
    rw [e2] at e1
    have e3 := (Ideal.Quotient.eq).1 e1.symm
    rw [ValuationSubring.valuation_lt_one_iff] at e3
    have e4 : ((tW ⟨b, hbW⟩ - ⟨δ b, hs⟩ : W) : E) = t b - y := by
      rw [← hyb]; rfl
    rw [e4] at e3
    show W.valuation (t (δ.symm y) - y) < 1
    rw [← hbdef]
    exact e3


theorem grdR1TransLiftF_val {L T : Type} [Field L] [Field T] [Algebra L T] (V : ValuationSubring T)
    (E : IntermediateField L T) (x : E) :
    (V.comap E.val.toRingHom).valuation x < 1 ↔ V.valuation (x : T) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValConjTrans.nonunits_iff', ValConjTrans.nonunits_iff', ValuationSubring.mem_comap]
  constructor
  · rintro (h | h)
    · left; rw [h]; rfl
    · right; intro h'; apply h; simpa using h'
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; intro h'; apply h; simpa using h'

theorem grdR1TransLiftF_holds : InertiaLiftFiniteGalois := by
  intro L T _ _ _ _ V E₁ E hfd hgal hle σ hk hi
  obtain ⟨τ₁, hτ₁σ, hτ₁k⟩ := grdR1TransLiftF_dec V E₁ σ hk
  let t : E ≃ₐ[L] E := τ₁.restrictNormal E
  have ht : ∀ x : E, (t x : T) = τ₁ x := fun x => AlgEquiv.restrictNormal_apply E τ₁ x
  let W := V.comap E.val.toRingHom
  let F := IntermediateField.restrict hle
  have htk : ∀ y, t y ∈ W ↔ y ∈ W := by
    intro y
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    show (t y : T) ∈ V ↔ (y : T) ∈ V
    rw [ht]
    exact hτ₁k y
  have hti : ∀ y ∈ F, y ∈ W → W.valuation (t y - y) < 1 := by
    intro y hy hyW
    rw [grdR1TransLiftF_val]
    have hy1 : (y : T) ∈ E₁ := (IntermediateField.mem_restrict hle y).1 hy
    push_cast
    rw [ht, hτ₁σ _ hy1]
    exact hi _ hy1 hyW
  obtain ⟨e, heF, hek, hei⟩ := grdR1TransLiftF_res F W t htk hti
  haveI : Normal L T := IsGalois.to_normal
  let τ := e.liftNormal T
  have hτ : ∀ x : E, τ (x : T) = e x := fun x => e.liftNormal_commutes T x
  refine ⟨τ, fun y hy => ?_, fun y hy => ?_, fun y hy hyV => ?_⟩
  · have hyE : y ∈ E := hle hy
    have h1 := hτ ⟨y, hyE⟩
    have h2 := heF ⟨y, hyE⟩ ((IntermediateField.mem_restrict hle _).2 hy)
    rw [h1, h2, ht]
    exact hτ₁σ y hy
  · have h1 := hτ ⟨y, hy⟩
    have h2 := hek ⟨y, hy⟩
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap] at h2
    change τ y ∈ V ↔ y ∈ V
    rw [h1]
    exact h2
  · have h1 := hτ ⟨y, hy⟩
    have h2 := hei ⟨y, hy⟩ hyV
    rw [grdR1TransLiftF_val] at h2
    push_cast at h2
    change V.valuation (τ y - y) < 1
    rw [h1]
    exact h2

end G
end PadicSections
