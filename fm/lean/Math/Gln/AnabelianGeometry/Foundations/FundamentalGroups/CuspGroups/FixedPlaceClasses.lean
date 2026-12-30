import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.HurwitzStep
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.GaloisLayerFinite

noncomputable section

namespace PadicSections
namespace G

open B

theorem fixedPlacesEqCuspClassCount_holds : FixedPlacesEqCuspClassCount := by
  intro k L A _ _ _ _ _ l n g hk hl hlk S hC H hHo hHn _ x hx
  letI : Algebra k (IntermediateField.fixedField H) := layerConstantAlgebra H
  haveI := tower_isGalois₂ (k := k) (A := A) (l := l) (Set.range S)
  haveI : IsGalois (IntermediateField.fixedField H) (twT k L A l (Set.range S)) :=
    IsGalois.tower_top_of_isGalois L (IntermediateField.fixedField H) _
  have hb : twBase k L A l := ⟨hk, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
  have hUnr := (towerUnramifiedOutside_holds k L A l (Set.range S) hb).2.1
  have hHc : IsClosed (H : Set (towerGaloisGroup₂ k L A l (Set.range S))) := H.isClosed_of_isOpen hHo
  have hPointStabilizer : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩
  have hmemH : ∀ ρ : towerGaloisGroup₂ k L A l (Set.range S),
      (∀ y ∈ IntermediateField.fixedField H, ρ y = y) → ρ ∈ H := by
    intro ρ hρ
    rw [← hPointStabilizer]
    intro y
    exact hρ y.1 y.2
  have hHfixes : ∀ ρ ∈ H, ∀ y ∈ IntermediateField.fixedField H, ρ y = y :=
    fun ρ hρ y hy => (IntermediateField.mem_fixedField_iff _ _).1 hy ρ hρ
  let σ := x.restrictNormal (IntermediateField.fixedField H)
  have hσ : ∀ y : (IntermediateField.fixedField H), (σ y : (twT k L A l (Set.range S))) = x y := fun y => AlgEquiv.restrictNormal_apply (IntermediateField.fixedField H) x y
  let φ : towerPlace k L A l (Set.range S) → HPlace k (IntermediateField.fixedField H) := fun W =>
    ⟨W.1.comap (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S))), fun c => W.2.2 c, fun h => W.2.1 ((comap_valuationSubring_eq_top_iff W.1).1 h)⟩
  have hφrel : ∀ W W' : CuspPlace k L A l (Set.range S), cuspPlaceConjugate H W W' → φ W.1 = φ W'.1 := by
    rintro W W' ⟨ρ, hρ, e⟩
    apply Subtype.ext
    show W.1.1.comap (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S))) = W'.1.1.comap (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S)))
    rw [e]
    ext y
    simp only [ValuationSubring.mem_comap]
    show _ ↔ ρ (y : (twT k L A l (Set.range S))) ∈ W.1.1
    rw [hHfixes ρ hρ _ y.2]
    rfl
  let gq : Quot (cuspPlaceConjugate H) → HPlace k (IntermediateField.fixedField H) := Quot.lift (fun W => φ W.1) hφrel
  have key1 : ∀ W : towerPlace k L A l (Set.range S), x ∈ twStab W ⊔ H →
      σ ∈ galoisPlaceStabilizer (F := L) (φ W) := by
    intro W hxW
    have hx' : x ∈ ((twStab W ⊔ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S))) : Set (towerGaloisGroup₂ k L A l (Set.range S))) := hxW
    rw [Subgroup.mul_normal] at hx'
    obtain ⟨a, ha, b, hb', hab⟩ := hx'
    intro y
    show (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S)) (σ y)) ∈ W.1 ↔ (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S)) y) ∈ W.1
    show (σ y : (twT k L A l (Set.range S))) ∈ W.1 ↔ (y : (twT k L A l (Set.range S))) ∈ W.1
    rw [hσ, ← hab, AlgEquiv.mul_apply, hHfixes b hb' _ y.2]
    exact ha (y : (twT k L A l (Set.range S)))
  have key2 : ∀ W₁ W₂ : ValuationSubring (twT k L A l (Set.range S)), W₁.comap (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S))) = W₂.comap (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S))) →
      ∃ ρ ∈ H, ∀ b, ρ b ∈ W₁ ↔ b ∈ W₂ := by
    intro W₁ W₂ h
    obtain ⟨ρ, hρ⟩ := ValConjTrans.trans W₁ W₂ h
    refine ⟨ρ.restrictScalars L, hmemH _ fun y hy => ρ.commutes ⟨y, hy⟩, hρ⟩
  rw [← Nat.card_coe_set_eq]
  unfold fixedCuspClassCount
  symm
  let R := {c : Quot (cuspPlaceConjugate H) // ∃ W : CuspPlace k L A l (Set.range S), Quot.mk _ W = c ∧
    Subgroup.closure {x} ⊔ H ≤ twStab W.1 ⊔ H}
  have hF : ∀ c : R, gq c.1 ∈ galoisFixedPlaces (K := k) σ := by
    rintro ⟨c, W, rfl, hX⟩
    exact key1 W.1 (hX (Subgroup.mem_sup_left (Subgroup.subset_closure rfl)))
  let Fm : R → galoisFixedPlaces (K := k) σ := fun c => ⟨gq c.1, hF c⟩
  apply Nat.card_congr (Equiv.ofBijective Fm ⟨?_, ?_⟩)
  · intro a₁ a₂ hEq
    obtain ⟨W₁, hc₁, -⟩ := a₁.2
    obtain ⟨W₂, hc₂, -⟩ := a₂.2
    have h'' : gq a₁.1 = gq a₂.1 := congrArg Subtype.val hEq
    rw [← hc₁, ← hc₂] at h''
    have h' : φ W₁.1 = φ W₂.1 := h''
    obtain ⟨ρ, hρ, hρW⟩ := key2 W₁.1.1 W₂.1.1 (congrArg Subtype.val h')
    apply Subtype.ext
    rw [← hc₁, ← hc₂]
    apply Quot.sound
    refine ⟨ρ, hρ, ?_⟩
    apply Subtype.ext
    ext b
    show b ∈ W₂.1.1 ↔ ρ b ∈ W₁.1.1
    exact (hρW b).symm
  · rintro ⟨P, hP⟩
    obtain ⟨W₀, hW₀⟩ := exists_valuationSubring_comap_eq₆ (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S))) P.1
    have hW₀top : W₀ ≠ ⊤ := by
      intro h
      apply P.2.2
      rw [← hW₀, h]
      ext; simp
    have hW₀k : ∀ c : k, algebraMap L (twT k L A l (Set.range S)) (algebraMap k L c) ∈ W₀ := by
      intro c
      have := P.2.1 c
      rw [← hW₀, ValuationSubring.mem_comap] at this
      exact this
    let Wp : towerPlace k L A l (Set.range S) := ⟨W₀, hW₀top, hW₀k⟩
    have hcx : (W₀.comap x.toRingEquiv.toRingHom).comap (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S))) = W₀.comap (algebraMap (IntermediateField.fixedField H) (twT k L A l (Set.range S))) := by
      ext y
      simp only [ValuationSubring.mem_comap]
      show x (y : (twT k L A l (Set.range S))) ∈ W₀ ↔ (y : (twT k L A l (Set.range S))) ∈ W₀
      rw [← hσ]
      have e1 : (σ y : (twT k L A l (Set.range S))) ∈ W₀ ↔ σ y ∈ P.1 := by rw [← hW₀]; rfl
      have e2 : (y : (twT k L A l (Set.range S))) ∈ W₀ ↔ y ∈ P.1 := by rw [← hW₀]; rfl
      rw [e1, e2]
      exact hP y
    obtain ⟨ρ, hρ, hρW⟩ := key2 _ W₀ hcx
    have hst : x * ρ ∈ twStab Wp := by
      intro b
      rw [AlgEquiv.mul_apply]
      exact hρW b
    have hxs : x ∈ twStab Wp ⊔ H := by
      have : x = (x * ρ) * ρ⁻¹ := by group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hst) (Subgroup.mem_sup_right (H.inv_mem hρ))
    have hover : twOverSet k L (Set.range S) _ Wp.1 := by
      by_contra hno
      have h1 := hUnr Wp hno
      rw [h1, Subgroup.mem_bot] at hst
      apply hx
      have : x = ρ⁻¹ := eq_inv_of_mul_eq_one_left hst
      rw [this]
      exact H.inv_mem hρ
    refine ⟨⟨Quot.mk _ ⟨Wp, hover⟩, ⟨Wp, hover⟩, rfl, sup_le ?_ le_sup_right⟩, ?_⟩
    · rw [Subgroup.closure_le, Set.singleton_subset_iff]
      exact hxs
    · apply Subtype.ext
      apply Subtype.ext
      exact hW₀

end G
end PadicSections
