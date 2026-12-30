import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.Layer

noncomputable section

namespace PadicSections
namespace G
namespace LayerFrobenius

open B FiniteLevelTraceDefs

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

abbrev psi (ph : twT k L A l S ≃+* twT k L A l S) (g : towerGaloisGroup₂ k L A l S) :
    twT k L A l S ≃+* twT k L A l S :=
  ph.trans g.toRingEquiv

theorem psi_apply (ph : twT k L A l S ≃+* twT k L A l S) (g : towerGaloisGroup₂ k L A l S)
    (y : twT k L A l S) : psi ph g y = g (ph y) := rfl

theorem stab_psi {ph : twT k L A l S ≃+* twT k L A l S} {U : Subgroup (towerGaloisGroup₂ k L A l S)}
    (hN : U.Normal) (hst : ptStab U ph) (g : towerGaloisGroup₂ k L A l S) : ptStab U (psi ph g) := by
  intro y
  rw [hst y, psi_apply]
  constructor
  · exact apply_mem_fixedField_of_normal U hN g (ph y)
  · intro h
    have := apply_mem_fixedField_of_normal U hN g⁻¹ _ h
    simpa using this

theorem psi_const {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hF : twFrob Q ph)
    (g : towerGaloisGroup₂ k L A l S) (c : k) :
    psi ph g (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q := by
  rw [psi_apply, hF.2.2.2.1 c, map_pow]
  congr 1
  exact g.commutes _

theorem psi_L {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hF : twFrob Q ph)
    (g : towerGaloisGroup₂ k L A l S) (x : L) : psi ph g (algebraMap L _ x) = ph (algebraMap L _ x) := by
  obtain ⟨y, hy⟩ := hF.2.1 x
  rw [psi_apply, hy]
  exact g.commutes y

theorem psi_iter_L {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hF : twFrob Q ph)
    (g : towerGaloisGroup₂ k L A l S) (m : ℕ) (x : L) :
    (⇑(psi ph g))^[m] (algebraMap L _ x) = (⇑ph)^[m] (algebraMap L _ x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, psi_L hF]
    obtain ⟨y, hy⟩ := hF.2.1 x
    rw [hy, ih]

theorem psi_orbit {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hF : twFrob Q ph)
    (hAlg : Algebra.IsAlgebraic L A) (g : towerGaloisGroup₂ k L A l S) (y : twT k L A l S) :
    {z | ∃ m : ℕ, (⇑(psi ph g))^[m] y = z}.Finite := by
  apply finite_orbit_of_finite_orbit_algebraMap hAlg (psi ph g)
  intro x
  have := hF.2.2.2.2.1 x
  simpa only [psi_iter_L hF] using this

def sU {Q : ℕ} [IsAlgClosed k] {ph : twT k L A l S ≃+* twT k L A l S} (hF : twFrob Q ph)
    (hQ : 0 < Q) (U : Subgroup (towerGaloisGroup₂ k L A l S)) (g : towerGaloisGroup₂ k L A l S)
    (hst : ptStab U (psi ph g)) : @ConstantPreservingAut₃ k (towerLayerField U) _ _ (layerConstantAlgebra U) :=
  layerRestrictAut U (psi ph g) hst Q hQ (psi_const hF g)

theorem coe_layerFrobenius_apply {Q : ℕ} [IsAlgClosed k] {ph : twT k L A l S ≃+* twT k L A l S}
    (hF : twFrob Q ph) (hQ : 0 < Q) (U : Subgroup (towerGaloisGroup₂ k L A l S)) (g : towerGaloisGroup₂ k L A l S)
    (hst : ptStab U (psi ph g)) (x : towerLayerField U) :
    (((sU hF hQ U g hst).σ x : towerLayerField U) : twT k L A l S) = g (ph x) := rfl

theorem coe_iterate_sU_eq_iterate_psi {Q : ℕ} [IsAlgClosed k] {ph : twT k L A l S ≃+* twT k L A l S}
    (hF : twFrob Q ph) (hQ : 0 < Q) (U : Subgroup (towerGaloisGroup₂ k L A l S)) (g : towerGaloisGroup₂ k L A l S)
    (hst : ptStab U (psi ph g)) (m : ℕ) (x : towerLayerField U) :
    (((⇑(sU hF hQ U g hst).σ)^[m] x : towerLayerField U) : twT k L A l S) =
      (⇑(psi ph g))^[m] (x : twT k L A l S) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coe_layerFrobenius_apply]
    rfl

theorem finite_orbit_sU {Q : ℕ} [IsAlgClosed k] {ph : twT k L A l S ≃+* twT k L A l S}
    (hF : twFrob Q ph) (hQ : 0 < Q) (hAlg : Algebra.IsAlgebraic L A)
    (U : Subgroup (towerGaloisGroup₂ k L A l S)) (g : towerGaloisGroup₂ k L A l S) (hst : ptStab U (psi ph g))
    (x : towerLayerField U) : {y | ∃ m : ℕ, (⇑(sU hF hQ U g hst).σ)^[m] x = y}.Finite := by
  have h := psi_orbit hF hAlg g (x : twT k L A l S)
  refine (h.preimage (Subtype.val_injective.injOn)).subset ?_
  rintro y ⟨m, rfl⟩
  exact ⟨m, (coe_iterate_sU_eq_iterate_psi hF hQ U g hst m x).symm⟩

end LayerFrobenius
end G
end PadicSections
