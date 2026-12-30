import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.FinitePlacesOverS
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.CountOverPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace LayerFixedPlaces₂

open B FiniteLevelTraceDefs LayerFrobenius LayerPlacesOver SUnitsModPowers TwistedConjugacySolutions CurveTraceFormula

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem alg_layer {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) :
    Algebra.IsAlgebraic L (towerLayerField U) := by
  haveI := finiteDimensional_openLayer U hU
  infer_instance

def down {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hA : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (V : HPlace k (towerLayerField U)) :
    HPlace k L :=
  ⟨V.1.comap (algebraMap L (towerLayerField U)), fun c => V.2.1 c, valuationSubring_comap_ne_top_of_isAlgebraic (alg_layer hA) V.1 V.2.2⟩

theorem down_not_mem_of_not_mem_layerPlaces {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hA : IsOpen (U : Set (towerGaloisGroup₂ k L A l S)))
    (V : HPlace k (towerLayerField U)) (hV : V ∉ layerPlaces₂ U) : down hA V ∉ S := fun h => hV ⟨_, h, rfl⟩

theorem down_fix [IsAlgClosed k] {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    (hF : twFrob Q ph) (hQ : 0 < Q) (U : Subgroup (towerGaloisGroup₂ k L A l S)) (hA : IsOpen (U : Set (towerGaloisGroup₂ k L A l S)))
    (g : towerGaloisGroup₂ k L A l S) (hst : ptStab U (psi ph g)) (V : HPlace k (towerLayerField U))
    (hV : HPlace.push (sU hF hQ U g hst) V = V) : phFix ph (down hA V) := by
  intro a b hab
  rw [push_fix_iff] at hV
  have e : (sU hF hQ U g hst).σ (algebraMap L (towerLayerField U) a) = algebraMap L (towerLayerField U) b := by
    apply Subtype.ext
    rw [coe_layerFrobenius_apply]
    change g (ph (algebraMap L _ a)) = algebraMap L _ b
    rw [hab]; exact g.commutes b
  show algebraMap L (towerLayerField U) a ∈ V.1 ↔ algebraMap L (towerLayerField U) b ∈ V.1
  rw [hV (algebraMap L (towerLayerField U) a), e]

open Classical in
theorem card_off [IsAlgClosed k] [CompactSpace (towerGaloisGroup₂ k L A l S)] {Q : ℕ}
    {ph : twT k L A l S ≃+* twT k L A l S}
    {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S} (hα : ∀ g, twIsConj ph g (α g))
    (hF : twFrob Q ph) (hQ : 0 < Q) (hA : Algebra.IsAlgebraic L A) (hb : twBase k L A l)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} [U.Normal]
    (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (hS : Stable α U) (g : towerGaloisGroup₂ k L A l S)
    (hst : ptStab U (psi ph g)) {Sf : Finset (HPlace k (towerLayerField U))}
    (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (W : HPlace k L → towerPlace k L A l S) (gx : HPlace k L → towerGaloisGroup₂ k L A l S)
    (hW : ∀ x, x ∉ S → phFix ph x → lies (W x) x ∧ keeps ph (gx x) (W x))
    (hfin : {V : HPlace k (towerLayerField U) | HPlace.push (sU hF hQ U g hst) V = V}.Finite) :
    Nat.card {V : HPlace k (towerLayerField U) // V ∉ Sf ∧ HPlace.push (sU hF hQ U g hst) V = V} =
      twistedCentralizerCard α U g * Nat.card {x : HPlace k L // x ∉ S ∧ phFix ph x ∧ TwSim α U (gx x) g} := by
  haveI : Finite (towerGaloisGroup₂ k L A l S ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have hfree : ∀ x, x ∉ S → phFix ph x → twStab (W x) = ⊥ := fun x hx hp =>
    (towerUnramifiedOutside_holds k L A l S hb).2.1 (W x) (by
      rintro ⟨V0, hV0, e⟩
      apply hx
      have : x = V0 := Subtype.ext ((hW x hx hp).1.symm.trans e)
      rw [this]; exact hV0)
  have hcent : 0 < twistedCentralizerCard α U g := by
    unfold twistedCentralizerCard
    haveI : Nonempty {h : towerGaloisGroup₂ k L A l S ⧸ U // ∃ h' : towerGaloisGroup₂ k L A l S,
        (h' : towerGaloisGroup₂ k L A l S ⧸ U) = h ∧ g⁻¹ * (h' * g * (α h')⁻¹) ∈ U} :=
      ⟨⟨1, 1, rfl, by simp⟩⟩
    exact Nat.card_pos
  let X := {x : HPlace k L // x ∉ S ∧ phFix ph x ∧ TwSim α U (gx x) g}
  let OF := {V : HPlace k (towerLayerField U) // V ∉ Sf ∧ HPlace.push (sU hF hQ U g hst) V = V}
  have hOF : Finite OF := by
    refine Finite.of_injective (fun V : OF => (⟨V.1, hfin.mem_toFinset.2 V.2.2⟩ : hfin.toFinset)) ?_
    intro a b h; apply Subtype.ext; have h' := congrArg Subtype.val h; exact h'
  have hcard : ∀ x : HPlace k L, ∀ hx : x ∉ S, ∀ hp : phFix ph x,
      Nat.card {V : HPlace k (towerLayerField U) // HPlace.push (sU hF hQ U g hst) V = V ∧
        V.1.comap (algebraMap L (towerLayerField U)) = x.1} =
        if TwSim α U (gx x) g then twistedCentralizerCard α U g else 0 := fun x hx hp =>
    card_over hα hF hQ hA hb hU hS (hW x hx hp).1 (hW x hx hp).2 (hfree x hx hp) hst
  let f : OF → X := fun V => ⟨down hU V.1, down_not_mem_of_not_mem_layerPlaces hU V.1 (by rw [← hSf]; exact V.2.1),
    down_fix hF hQ U hU g hst V.1 V.2.2, by
      have hx := down_not_mem_of_not_mem_layerPlaces hU V.1 (by rw [← hSf]; exact V.2.1)
      have hp := down_fix hF hQ U hU g hst V.1 V.2.2
      by_contra hT
      have h0 := hcard _ hx hp
      rw [if_neg hT] at h0
      have hfin' : Finite {V' : HPlace k (towerLayerField U) // HPlace.push (sU hF hQ U g hst) V' = V' ∧
          V'.1.comap (algebraMap L (towerLayerField U)) = (down hU V.1).1} :=
        Finite.of_injective (fun V' => (⟨V'.1, hfin.mem_toFinset.2 V'.2.1⟩ : hfin.toFinset))
          (fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
      haveI : Nonempty {V' : HPlace k (towerLayerField U) // HPlace.push (sU hF hQ U g hst) V' = V' ∧
          V'.1.comap (algebraMap L (towerLayerField U)) = (down hU V.1).1} := ⟨⟨V.1, V.2.2, rfl⟩⟩
      exact (Nat.card_pos (α := {V' : HPlace k (towerLayerField U) // HPlace.push (sU hF hQ U g hst) V' = V' ∧
          V'.1.comap (algebraMap L (towerLayerField U)) = (down hU V.1).1})).ne' h0⟩
  have exists_place_above₆ : ∀ x : X, Nat.card {v : OF // f v = x} = twistedCentralizerCard α U g := by
    intro x
    have hc := hcard x.1 x.2.1 x.2.2.1
    rw [if_pos x.2.2.2] at hc
    rw [← hc]
    refine Nat.card_congr
      { toFun := fun v => ⟨v.1.1, v.1.2.2, by
          have h' := congrArg (fun y : X => (y.1 : HPlace k L).1) v.2
          exact h'⟩
        invFun := fun V => ⟨⟨V.1, by
            rw [← Finset.mem_coe, hSf]
            rintro ⟨V0, hV0, e⟩
            apply x.2.1
            have : x.1 = V0 := Subtype.ext (V.2.2.symm.trans e)
            rw [this]; exact hV0, V.2.1⟩, by
            apply Subtype.ext; apply Subtype.ext; exact V.2.2⟩
        left_inv := fun v => rfl
        right_inv := fun V => rfl }
  have hsurj : Function.Surjective f := by
    intro x
    have h := exists_place_above₆ x
    have hpos : 0 < Nat.card {v : OF // f v = x} := by rw [h]; exact hcent
    obtain ⟨⟨v, hv⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    exact ⟨v, hv⟩
  haveI : Finite X := Finite.of_surjective f hsurj
  letI : Fintype X := Fintype.ofFinite X
  rw [show Nat.card {V : HPlace k (towerLayerField U) // V ∉ Sf ∧ HPlace.push (sU hF hQ U g hst) V = V} =
    Nat.card (Σ x : X, {v : OF // f v = x}) from Nat.card_congr (Equiv.sigmaFiberEquiv f).symm]
  rw [Nat.card_sigma]
  simp only [exists_place_above₆, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm, Nat.card_eq_fintype_card]

end LayerFixedPlaces₂
end G
end PadicSections
