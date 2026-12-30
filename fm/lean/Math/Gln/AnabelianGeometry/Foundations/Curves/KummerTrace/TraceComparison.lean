import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.KummerEquivariant

noncomputable section

namespace PadicSections
namespace G
namespace LayerKummerTheory

open B FiniteLevelTraceDefs SUnitsModPowers LayerFrobenius LayerPlacesOver

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem trace_unitsModPowers_eq_mul_trace_twistedConjAction [IsAlgClosed k] [IsTopologicalGroup (towerGaloisGroup₂ k L A l S)] (hK : TowerKummerTheory)
    (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S}
    (hα : ∀ g, twIsConj ph g (α g)) (hα' : Continuous α.symm) (hF : twFrob Q ph) (hQ : 0 < Q)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (hN : U.Normal)
    (hS : Stable α U) (g : towerGaloisGroup₂ k L A l S) (hst : ptStab U (psi ph g)) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (hKe : Keeps (sU hF hQ U g hst) Sf)
    [Module.Free (ZMod (l ^ m)) (Xq Sf (l ^ m))] [Module.Finite (ZMod (l ^ m)) (Xq Sf (l ^ m))] :
    LinearMap.trace (ZMod (l ^ m)) (Xq Sf (l ^ m))
        ((sX (sU hF hQ U g hst) hKe (l ^ m)).toZModLinearMap (l ^ m)) =
      (Q : ZMod (l ^ m)) * LinearMap.trace (ZMod (l ^ m)) _ (twistedConjAction α hN hS g (l ^ m) hα') := by
  let κ : Xq Sf (l ^ m) ≃ₗ[ZMod (l ^ m)] ContinuousHomToZMod U (l ^ m) :=
    LinearEquiv.ofBijective ((kap hK hb hz hU m hSf).toZModLinearMap (l ^ m)) (kap_bij hK hb hz hU m hSf)
  haveI : Module.Free (ZMod (l ^ m)) (ContinuousHomToZMod U (l ^ m)) := Module.Free.of_equiv κ
  haveI : Module.Finite (ZMod (l ^ m)) (ContinuousHomToZMod U (l ^ m)) := Module.Finite.equiv κ
  have hc : κ.conj ((sX (sU hF hQ U g hst) hKe (l ^ m)).toZModLinearMap (l ^ m)) =
      (Q : ZMod (l ^ m)) • twistedConjAction α hN hS g (l ^ m) hα' := by
    refine LinearMap.ext fun φ => ?_
    obtain ⟨y, rfl⟩ := κ.surjective φ
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.smul_apply]
    exact kummerMap_frobenius_eq_smul hK hb hz hα hα' hF hQ hU hN hS g hst m hSf hKe y
  rw [← LinearMap.trace_conj' _ κ, hc, map_smul, smul_eq_mul]

end LayerKummerTheory
end G
end PadicSections
