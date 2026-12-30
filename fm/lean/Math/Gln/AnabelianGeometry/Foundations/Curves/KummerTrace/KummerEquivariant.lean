import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.KummerBijective
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.ConjugateAction
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace LayerKummerTheory

open B FiniteLevelTraceDefs SUnitsModPowers LayerFrobenius LayerPlacesOver

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem key_conj {ph : twT k L A l S ≃+* twT k L A l S} {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S}
    (hα : ∀ g, twIsConj ph g (α g)) (g u : towerGaloisGroup₂ k L A l S) (y : twT k L A l S) :
    u (psi ph g y) = psi ph g ((twConj α g u) y) := by
  rw [psi_apply, psi_apply, twConj, ← conj_apply hα]
  simp [AlgEquiv.mul_apply]

def twistedConjCharacter {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S} {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hN : U.Normal)
    (hS : Stable α U) (g : towerGaloisGroup₂ k L A l S) (Q n : ℕ) (ch : U →* Multiplicative (ZMod n)) :
    U →* Multiplicative (ZMod n) where
  toFun u := Multiplicative.ofAdd ((Q : ZMod n) *
    Multiplicative.toAdd (ch ⟨twConj α g u, twConj_mem hN hS g u⟩))
  map_one' := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, toAdd_one]
    have : (⟨twConj α g ((1 : U) : towerGaloisGroup₂ k L A l S), twConj_mem hN hS g 1⟩ : U) = 1 := by
      ext; simp [twConj]
    rw [this, map_one, toAdd_one, mul_zero]
  map_mul' a b := by
    have : (⟨twConj α g ↑(a * b), twConj_mem hN hS g (a * b)⟩ : U) =
        ⟨twConj α g a, twConj_mem hN hS g a⟩ * ⟨twConj α g b, twConj_mem hN hS g b⟩ := by
      ext; simp [twConj, mul_assoc]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, this, map_mul, toAdd_mul, mul_add]

theorem chf_sUn_eq_twCh [IsAlgClosed k] (hK : TowerKummerTheory) (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S}
    (hα : ∀ g, twIsConj ph g (α g)) (hF : twFrob Q ph) (hQ : 0 < Q)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (hN : U.Normal)
    (hS : Stable α U) (g : towerGaloisGroup₂ k L A l S) (hst : ptStab U (psi ph g)) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (hKe : Keeps (sU hF hQ U g hst) Sf) (f : UnitsDivisorDivisibleOff Sf (l ^ m)) :
    chf hK hb hz hU m hSf (sUn (sU hF hQ U g hst) hKe (l ^ m) f) =
      twistedConjCharacter hN hS g Q (l ^ m) (chf hK hb hz hU m hSf f) := by
  apply kummerCharacter_unique₂
  have hl0 : l ≠ 0 := hb.2.2.2.2.1.ne_zero
  haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ hl0⟩
  have hprim : IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z m))) (l ^ m) :=
    (hz m).1.map_of_injective ((algebraMap L (twT k L A l S)).comp (algebraMap k L)).injective
  intro u y hy
  set ψ := psi ph g
  set y0 := ψ.symm y
  have hfy : ((((sUn (sU hF hQ U g hst) hKe (l ^ m) f : UnitsDivisorDivisibleOff Sf (l ^ m)) : (towerLayerField U)ˣ) : towerLayerField U) :
      twT k L A l S) = ψ (((f : (towerLayerField U)ˣ) : towerLayerField U) : twT k L A l S) := rfl
  have hy0 : y0 ^ (l ^ m) = (((f : (towerLayerField U)ˣ) : towerLayerField U) : twT k L A l S) := by
    apply ψ.injective
    rw [map_pow, RingEquiv.apply_symm_apply, hy, hfy]
  have hrel := (kummerCharacter_spec hK hb hz hU m hSf f).2 ⟨twConj α g u, twConj_mem hN hS g u⟩ y0 hy0
  have hyy : y = ψ y0 := (RingEquiv.apply_symm_apply ψ y).symm
  rw [hyy, key_conj hα g u y0]
  change ψ ((twConj α g u) y0) = _
  rw [hrel, map_mul, map_pow, psi_const hF g, ← pow_mul]
  congr 1
  apply (primitiveRoot_pow_eq_pow_iff_zmod hprim _ _).2
  simp [twistedConjCharacter, ZMod.natCast_zmod_val]

theorem kummerMap_frobenius_eq_smul [IsAlgClosed k] [IsTopologicalGroup (towerGaloisGroup₂ k L A l S)] (hK : TowerKummerTheory)
    (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S}
    (hα : ∀ g, twIsConj ph g (α g)) (hα' : Continuous α.symm) (hF : twFrob Q ph) (hQ : 0 < Q)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (hN : U.Normal)
    (hS : Stable α U) (g : towerGaloisGroup₂ k L A l S) (hst : ptStab U (psi ph g)) (m : ℕ)
    {Sf : Finset (HPlace k (towerLayerField U))} (hSf : (Sf : Set (HPlace k (towerLayerField U))) = layerPlaces₂ U)
    (hKe : Keeps (sU hF hQ U g hst) Sf) (y : Xq Sf (l ^ m)) :
    kap hK hb hz hU m hSf (sX (sU hF hQ U g hst) hKe (l ^ m) y) =
      (Q : ZMod (l ^ m)) • twistedConjAction α hN hS g (l ^ m) hα' (kap hK hb hz hU m hSf y) := by
  induction y using QuotientGroup.induction_on with
  | H f =>
    change kap hK hb hz hU m hSf (sX (sU hF hQ U g hst) hKe (l ^ m)
      (Additive.ofMul (f : UnitsDivisorDivisibleOff Sf (l ^ m) ⧸ PowersInDivisibleUnits Sf (l ^ m)))) = _
    rw [sX_mk_eq_mk_sUn, kap_mk]
    have e := chf_sUn_eq_twCh hK hb hz hα hF hQ hU hN hS g hst m hSf hKe f
    rw [toHom_congr hU e _ (by rw [← e]; exact (kummerCharacter_spec hK hb hz hU m hSf _).1)]
    apply Subtype.ext
    funext u
    rfl

end LayerKummerTheory
end G
end PadicSections
