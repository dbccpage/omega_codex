import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAbove.Finiteness
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.FieldConstruction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.MaximalProLExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.AlgebraicClosure

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open B GeometricTowerFields

theorem placesOverFiniteNonempty_holds : PadicSections.G.PlacesOverFiniteNonempty := by
  intro p hp ka K _ _ _ _ _ hK f hf s L' _ hcoe _ hFun
  have hk := GeometricTowerConstants.constantsClosure_eq p ka K hp
  haveI : IsAlgClosed (kk p K) := by rw [hk]; exact isAlgClosed_closureConstantSubfield ka K
  have hq : 2 ≤ Nat.card ka := by
    haveI := Fintype.ofFinite ka
    rw [Nat.card_eq_fintype_card]
    have := Fintype.one_lt_card (α := ka); omega
  have hc : ∀ (W : ValuationSubring L') (c : kk p K), algebraMap (kk p K) L' c ∈ W := by
    intro W c
    have hmem : (c : HE.Cl K) ∈ closureConstantSubfield ka K := hk ▸ c.2
    obtain ⟨n, hn, hpow⟩ := exists_constant_pow_card_pow_eq_self ka K ⟨(c : HE.Cl K), hmem⟩
    refine ConstantsAlgebraicClosure.mem_valSub W (N := Nat.card ka ^ n)
      (le_trans hq (Nat.le_self_pow (by omega) _)) ?_
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hcoe c]
    exact hpow
  let v : HPlace ka K → ValuationSubring K := fun y => y.1
  have hne : ∀ y, v y ≠ ⊤ := fun y => y.2.2
  have hv : Function.Injective v := Subtype.val_injective
  have hfin := finite_places_above_finset (k := kk p K) (F := L') hFun v hne f
  have hcard := card_le_ncard_places_above (k := kk p K) (F := L') v hne hv f hc hfin
  have hS : PlacesOverFinsetOfPlaces (p := p) f L' =
      {x : HPlace (kk p K) L' | ∃ i ∈ f, x.1.comap (algebraMap K L') = v i} := rfl
  rw [hS]
  obtain ⟨-, -, -, hL0, -⟩ := PadicSections.V.CBaseT_base (kk p K) L' hFun
  refine ⟨⟨hfin, fun g hg => ?_⟩, ?_⟩
  · have h0 := (hg.1 0).2
    rw [hL0] at h0
    simp [HDiv.deg] at h0
    have : (3 : ℤ) ≤ _ := le_trans (by exact_mod_cast hf) (Nat.cast_le.2 hcard)
    omega
  · apply Set.nonempty_of_ncard_ne_zero
    omega

end G
end PadicSections
