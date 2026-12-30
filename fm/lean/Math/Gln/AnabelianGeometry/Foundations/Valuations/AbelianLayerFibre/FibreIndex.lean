import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.Restriction
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

section Gen

variable {L T : Type} [Field L] [Field T] [Algebra L T]

def grdOne2AbvFibG_D (W : ValuationSubring T) : Subgroup (T ≃ₐ[L] T) where
  carrier := {σ | ∀ y, σ y ∈ W ↔ y ∈ W}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ y => (hσ (τ y)).trans (hτ y)
  inv_mem' := fun {σ} hσ y => by
    have := hσ (σ⁻¹ y)
    rw [show σ (σ⁻¹ y) = y from AlgEquiv.apply_symm_apply σ y] at this
    exact this.symm

theorem grdOne2AbvFibG_inv_apply (σ : T ≃ₐ[L] T) (x : T) : σ (σ⁻¹ x) = x :=
  AlgEquiv.apply_symm_apply σ x

theorem grdOne2AbvFibG_apply_inv (σ : T ≃ₐ[L] T) (x : T) : σ⁻¹ (σ x) = x :=
  AlgEquiv.symm_apply_apply σ x

theorem grdOne2AbvFibG_stable (N : IntermediateField L T) (H0 : Subgroup (T ≃ₐ[L] T))
    (hcomm : ∀ a ∈ N.fixingSubgroup, ∀ b ∈ N.fixingSubgroup, a * b * a⁻¹ * b⁻¹ ∈ H0)
    (hH0 : H0 ≤ N.fixingSubgroup) (σ : T ≃ₐ[L] T) (hσ : σ ∈ N.fixingSubgroup) (y : T)
    (hy : y ∈ IntermediateField.fixedField H0) : σ y ∈ IntermediateField.fixedField H0 := by
  rw [IntermediateField.mem_fixedField_iff] at hy ⊢
  intro h hh
  have hc := hcomm σ⁻¹ (inv_mem hσ) h (hH0 hh)
  have hm : σ⁻¹ * h * σ ∈ H0 := by
    have : σ⁻¹ * h * σ = (σ⁻¹ * h * σ⁻¹⁻¹ * h⁻¹) * h := by group
    rw [this]; exact H0.mul_mem hc hh
  have := hy _ hm
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
  calc h (σ y) = σ (σ⁻¹ (h (σ y))) := (grdOne2AbvFibG_inv_apply σ _).symm
    _ = σ y := by rw [this]

def grdOne2AbvFibG_St (N N0 : IntermediateField L T) (W : ValuationSubring T)
    (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ N0, σ y ∈ N0) : Subgroup (T ≃ₐ[L] T) where
  carrier := {σ | σ ∈ N.fixingSubgroup ∧ ∀ y ∈ N0, σ y ∈ W ↔ y ∈ W}
  one_mem' := ⟨one_mem _, fun _ _ => Iff.rfl⟩
  mul_mem' := fun {σ τ} hσ hτ => ⟨mul_mem hσ.1 hτ.1, fun y hy => by
    rw [AlgEquiv.mul_apply]; exact (hσ.2 _ (hst τ hτ.1 y hy)).trans (hτ.2 y hy)⟩
  inv_mem' := fun {σ} hσ => ⟨inv_mem hσ.1, fun y hy => by
    have hy' := hst _ (inv_mem hσ.1) y hy
    have := hσ.2 _ hy'
    rw [grdOne2AbvFibG_inv_apply] at this
    exact this.symm⟩

end Gen

section Gen2

variable {L T : Type} [Field L] [Field T] [Algebra L T]

theorem grdOne2AbvFibG_St_eq [IsGalois L T] (N : IntermediateField L T) (H0 : Subgroup (T ≃ₐ[L] T))
    (hcl : IsClosed (H0 : Set (T ≃ₐ[L] T))) (hH0 : H0 ≤ N.fixingSubgroup) (W : ValuationSubring T)
    (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ IntermediateField.fixedField H0,
      σ y ∈ IntermediateField.fixedField H0) :
    grdOne2AbvFibG_St N (IntermediateField.fixedField H0) W hst =
      (grdOne2AbvFibG_D W ⊓ N.fixingSubgroup) ⊔ H0 := by
  apply le_antisymm
  · rintro σ ⟨hσN, hσW⟩
    set N0 := IntermediateField.fixedField H0
    let W₂ : ValuationSubring T := W.comap (σ : T →+* T)
    have hW₂ : ∀ y, y ∈ W₂ ↔ σ y ∈ W := fun y => Iff.rfl
    have hG : IsGalois N0 T := IsGalois.tower_top_of_isGalois L N0 T
    have hc : W.comap (algebraMap N0 T) = W₂.comap (algebraMap N0 T) := by
      ext z
      simp only [ValuationSubring.mem_comap]
      rw [hW₂]
      exact (hσW _ z.2).symm
    obtain ⟨ρ, hρ⟩ := galoisTransitiveOnValuationSubrings_holds N0 T hG W W₂ hc
    let ρ' : T ≃ₐ[L] T := ρ.restrictScalars L
    have hρ'H : ρ' ∈ H0 := by
      have hfix := InfiniteGalois.fixingSubgroup_fixedField (⟨H0, hcl⟩ : ClosedSubgroup (T ≃ₐ[L] T))
      have : ρ' ∈ (IntermediateField.fixedField H0).fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        exact ρ.commutes ⟨x, hx⟩
      rw [hfix] at this; exact this
    have hD : σ * ρ'⁻¹ ∈ grdOne2AbvFibG_D W := by
      intro y
      rw [AlgEquiv.mul_apply]
      have h1 := hρ (ρ'⁻¹ y)
      rw [hW₂] at h1
      have h2 : ρ (ρ'⁻¹ y) = y := grdOne2AbvFibG_inv_apply ρ' y
      rw [h2] at h1
      exact h1.symm
    have hσeq : σ = (σ * ρ'⁻¹) * ρ' := by group
    rw [hσeq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hD, Subgroup.mul_mem _ hσN (Subgroup.inv_mem _ (hH0 hρ'H))⟩)
      (Subgroup.mem_sup_right hρ'H)
  · refine sup_le (fun σ hσ => ⟨hσ.2, fun y _ => hσ.1 y⟩) (fun σ hσ => ⟨hH0 hσ, fun y hy => ?_⟩)
    rw [(IntermediateField.mem_fixedField_iff _ _).1 hy σ hσ]

end Gen2

section Gen3

variable {L T : Type} [Field L] [Field T] [Algebra L T]

theorem grdOne2AbvFibG_card [IsGalois L T] (N : IntermediateField L T) (H0 : Subgroup (T ≃ₐ[L] T))
    (hcl : IsClosed (H0 : Set (T ≃ₐ[L] T))) (hH0 : H0 ≤ N.fixingSubgroup)
    (hcomm : ∀ a ∈ N.fixingSubgroup, ∀ b ∈ N.fixingSubgroup, a * b * a⁻¹ * b⁻¹ ∈ H0)
    (hle : N ≤ IntermediateField.fixedField H0) (W : ValuationSubring T) :
    Nat.card {u : ValuationSubring (IntermediateField.fixedField H0) //
        u.comap (IntermediateField.inclusion hle).toRingHom = W.comap N.val.toRingHom} =
      ((grdOne2AbvFibG_D W ⊓ N.fixingSubgroup) ⊔ H0).relIndex N.fixingSubgroup := by
  classical
  set N0 := IntermediateField.fixedField H0 with hN0
  have hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ N0, σ y ∈ N0 :=
    fun σ hσ y hy => grdOne2AbvFibG_stable N H0 hcomm hH0 σ hσ y hy
  have hfixN : ∀ σ ∈ N.fixingSubgroup, ∀ x ∈ N, σ x = x :=
    fun σ hσ => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
  rw [← grdOne2AbvFibG_St_eq N H0 hcl hH0 W hst]
  set St := grdOne2AbvFibG_St N N0 W hst
  let Fib := {u : ValuationSubring N0 //
        u.comap (IntermediateField.inclusion hle).toRingHom = W.comap N.val.toRingHom}
  let Φ : N.fixingSubgroup → Fib := fun τ =>
    ⟨(W.comap (((τ.1)⁻¹ : T ≃ₐ[L] T) : T →+* T)).comap N0.val.toRingHom, by
      ext x
      simp only [ValuationSubring.mem_comap]
      show (τ.1)⁻¹ (x : T) ∈ W ↔ (x : T) ∈ W
      rw [hfixN _ (inv_mem τ.2) x x.2]⟩
  have hΦ : ∀ τ (y : N0), y ∈ (Φ τ).1 ↔ (τ.1)⁻¹ (y : T) ∈ W := fun τ y => Iff.rfl
  let S' := St.subgroupOf N.fixingSubgroup
  have hwd : ∀ a b : N.fixingSubgroup, a⁻¹ * b ∈ S' → Φ a = Φ b := by
    intro a b hab
    rw [Subgroup.mem_subgroupOf] at hab
    apply Subtype.ext
    ext y
    rw [hΦ, hΦ]
    have hz := hst _ (inv_mem b.2) y y.2
    have := hab.2 _ hz
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, grdOne2AbvFibG_inv_apply] at this
    exact this
  let F : N.fixingSubgroup ⧸ S' → Fib := Quotient.lift (s := QuotientGroup.leftRel S') Φ
    (fun a b h => hwd a b (QuotientGroup.leftRel_apply.1 h))
  have hF : ∀ a : N.fixingSubgroup, F (QuotientGroup.mk a) = Φ a := fun a => rfl
  have hinj : Function.Injective F := by
    intro q1 q2 h
    induction q1 using QuotientGroup.induction_on with | H a => ?_
    induction q2 using QuotientGroup.induction_on with | H b => ?_
    rw [hF, hF] at h
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ a.2) b.2, fun z hz => ?_⟩
    have h1 := congrArg Subtype.val h
    have h2 : (⟨b.1 z, hst _ b.2 z hz⟩ : N0) ∈ (Φ a).1 ↔ (⟨b.1 z, hst _ b.2 z hz⟩ : N0) ∈ (Φ b).1 := by
      rw [h1]
    rw [hΦ, hΦ] at h2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
    rw [h2]
    simp only [grdOne2AbvFibG_apply_inv]
  have hsurj : Function.Surjective F := by
    rintro ⟨u, hu⟩
    obtain ⟨W', hW'⟩ := exists_valuationSubring_comap_eq₆ N0.val.toRingHom u
    have hG : IsGalois N T := IsGalois.tower_top_of_isGalois L N T
    have hc : W.comap (algebraMap N T) = W'.comap (algebraMap N T) := by
      ext x
      have h1 : x ∈ u.comap (IntermediateField.inclusion hle).toRingHom ↔ x ∈ W.comap N.val.toRingHom := by
        rw [hu]
      rw [← hW'] at h1
      simp only [ValuationSubring.mem_comap] at h1 ⊢
      exact h1.symm
    obtain ⟨ρ, hρ⟩ := galoisTransitiveOnValuationSubrings_holds N T hG W W' hc
    let ρ' : T ≃ₐ[L] T := ρ.restrictScalars L
    have hρN : ρ' ∈ N.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact ρ.commutes ⟨x, hx⟩
    refine ⟨((⟨ρ', hρN⟩ : N.fixingSubgroup)⁻¹ : N.fixingSubgroup), ?_⟩
    rw [hF]
    apply Subtype.ext
    show (Φ _).1 = u
    rw [← hW']
    ext y
    rw [hΦ]
    simp only [ValuationSubring.mem_comap, Subgroup.coe_inv, inv_inv]
    exact hρ y
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  exact (Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)).symm

end Gen3

end G
end PadicSections
