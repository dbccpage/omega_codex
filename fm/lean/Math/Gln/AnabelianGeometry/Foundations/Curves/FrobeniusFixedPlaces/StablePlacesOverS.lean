import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.ConjugateAction
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension

noncomputable section

namespace PadicSections
namespace G
namespace LayerFixedPlaces₂

open B FiniteLevelTraceDefs LayerFrobenius LayerPlacesOver SUnitsModPowers

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem overS_congr {W W' : ValuationSubring (twT k L A l S)}
    (h : W.comap (algebraMap L (twT k L A l S)) = W'.comap (algebraMap L (twT k L A l S))) :
    twOverSet k L S _ W ↔ twOverSet k L S _ W' := by
  unfold twOverSet; rw [h]

theorem mem_layerPlaces₂_iff {U : Subgroup (towerGaloisGroup₂ k L A l S)} (V : HPlace k (towerLayerField U))
    (W : ValuationSubring (twT k L A l S)) (hW : W.comap (algebraMap (towerLayerField U) (twT k L A l S)) = V.1) :
    V ∈ layerPlaces₂ U ↔ twOverSet k L S _ W := by
  have e : V.1.comap (algebraMap L (towerLayerField U)) = W.comap (algebraMap L (twT k L A l S)) := by
    rw [← hW]; ext x; rfl
  show (∃ V₀ ∈ S, V.1.comap (algebraMap L (towerLayerField U)) = V₀.1) ↔ _
  rw [e]; rfl

theorem overS_psi {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hF : twFrob Q ph)
    (g : towerGaloisGroup₂ k L A l S) (W : ValuationSubring (twT k L A l S)) :
    twOverSet k L S _ (W.comap (psi ph g).symm.toRingHom) ↔ twOverSet k L S _ W := by
  have e : (W.comap (psi ph g).symm.toRingHom).comap (algebraMap L (twT k L A l S)) =
      (W.comap ph.symm.toRingHom).comap (algebraMap L (twT k L A l S)) := by
    ext a
    simp only [ValuationSubring.mem_comap]
    change (psi ph g).symm (algebraMap L _ a) ∈ W ↔ ph.symm (algebraMap L _ a) ∈ W
    have : (psi ph g).symm (algebraMap L _ a) = ph.symm (algebraMap L _ a) := by
      apply (psi ph g).injective
      rw [RingEquiv.apply_symm_apply, psi_apply]
      obtain ⟨y, hy⟩ := hF.2.2.1 a
      rw [hy, ← hy, RingEquiv.apply_symm_apply, AlgEquiv.commutes]
    rw [this]
  rw [overS_congr e, hF.2.2.2.2.2 (W.comap ph.symm.toRingHom)]
  have e2 : (W.comap ph.symm.toRingHom).comap ph.toRingHom = W := by
    ext a; simp [ValuationSubring.mem_comap]
  rw [e2]

theorem keeps_layerPlaces [IsAlgClosed k] {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    (hF : twFrob Q ph) (hQ : 0 < Q) (U : Subgroup (towerGaloisGroup₂ k L A l S)) (g : towerGaloisGroup₂ k L A l S)
    (hst : ptStab U (psi ph g)) {Sf : Finset (HPlace k (towerLayerField U))}
    (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U) : Keeps (sU hF hQ U g hst) Sf := by
  intro V
  obtain ⟨W, hW⟩ := ptCuspB_surj U V
  have h1 : V ∈ Sf ↔ twOverSet k L S _ W.1 := by
    rw [← Finset.mem_coe, hSf]; exact mem_layerPlaces₂_iff V W.1 hW
  have h2 : HPlace.push (sU hF hQ U g hst) V ∈ Sf ↔
      twOverSet k L S _ (W.1.comap (psi ph g).symm.toRingHom) := by
    rw [← Finset.mem_coe, hSf]
    apply mem_layerPlaces₂_iff
    ext x
    show (psi ph g).symm (x : twT k L A l S) ∈ W.1 ↔ (sU hF hQ U g hst).σ.symm x ∈ V.1
    rw [← hW]
    rfl
  rw [h1, h2, overS_psi hF g]

end LayerFixedPlaces₂
end G
end PadicSections
