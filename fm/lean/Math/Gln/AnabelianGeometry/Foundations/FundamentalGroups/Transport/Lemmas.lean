import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Towers

noncomputable section

namespace PadicSections
namespace G
namespace StabilizerTransport

open B CompatibleAutomorphismTransport ValuationSubringImage₂ TowerTransport₂

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
  {thK : k ≃+* k'} {thL : L ≃+* L'} {th : A ≃+* A'}

def tT (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') : twT k L A l S ≃+* twT k' L' A' l S' :=
  (ifPreE thL.symm th.symm (compat_symm hL) (twT k L A l S)).symm.trans
    (IntermediateField.equivOfEq (unramifiedTower_transport_eq hk hL l hS)).toRingEquiv

theorem tT_val (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') (y : twT k L A l S) :
    ((tT hk hL l hS y : twT k' L' A' l S') : A') = th (y : A) := rfl

theorem compat_tT (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') : Compat thL (tT hk hL l hS) :=
  fun x => Subtype.ext (hL x)

def deC (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k' L' A' l S' :=
  conjAutMulEquiv thL (tT hk hL l hS) (compat_tT hk hL l hS)

theorem coe_towerConjugation_apply (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') (g : towerGaloisGroup₂ k L A l S) (y : twT k L A l S) :
    ((deC hk hL l hS g (tT hk hL l hS y) : twT k' L' A' l S') : A') = th ((g y : twT k L A l S) : A) := by
  rw [deC, conjAutMulEquiv_apply, RingEquiv.symm_apply_apply]; rfl

theorem coe_towerConjugation_of_eq (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') (g : towerGaloisGroup₂ k L A l S)
    (y : twT k L A l S) (y' : twT k' L' A' l S') (hy : (y' : A') = th (y : A)) :
    ((deC hk hL l hS g y' : twT k' L' A' l S') : A') = th ((g y : twT k L A l S) : A) := by
  have : y' = tT hk hL l hS y := Subtype.ext hy
  rw [this, coe_towerConjugation_apply]

theorem continuous_towerConjugation (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') : Continuous (deC hk hL l hS) :=
  continuous_conjAutMulEquiv _ _ _

theorem continuous_towerConjugation_symm (hk : Compat thK thL) (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') : Continuous (deC hk hL l hS).symm :=
  continuous_conjAutMulEquiv_symm _ _ _

section
variable {l : ℕ} {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
  (tE : twT k L A l S ≃+* twT k' L' A' l S') (hc : Compat thL tE)

def PlR (W : towerPlace k L A l S) (W' : towerPlace k' L' A' l S') : Prop := ∀ x, x ∈ W.1 ↔ tE x ∈ W'.1

include hc in
theorem exists_related_towerPlace_right (hk : Compat thK thL) (W : towerPlace k L A l S) : ∃ W', PlR tE W W' := by
  refine ⟨⟨valuationSubringMap tE W.1, fun h => W.2.1 ((valuationSubring_eq_top_iff_of_mem_iff tE (valuationSubringMap_spec tE W.1)).2 h), fun c' => ?_⟩,
    valuationSubringMap_spec tE W.1⟩
  have h1 := (valuationSubringMap_spec tE W.1 _).1 (W.2.2 (thK.symm c'))
  rwa [hc, hk, RingEquiv.apply_symm_apply] at h1

include hc in
theorem exists_related_towerPlace_left (hk : Compat thK thL) (W' : towerPlace k' L' A' l S') : ∃ W, PlR tE W W' := by
  have hW : ∀ x, x ∈ valuationSubringMap tE.symm W'.1 ↔ tE x ∈ W'.1 := fun x => Iff.rfl
  refine ⟨⟨valuationSubringMap tE.symm W'.1, fun h => W'.2.1 ((valuationSubring_eq_top_iff_of_mem_iff tE hW).1 h), fun c => ?_⟩, hW⟩
  rw [hW, hc, hk]; exact W'.2.2 _

theorem stab_map {W : towerPlace k L A l S} {W' : towerPlace k' L' A' l S'} (hR : PlR tE W W') :
    (twStab W).map (conjAutMulEquiv thL tE hc).toMonoidHom = twStab W' := by
  ext σ'
  constructor
  · rintro ⟨σ, hσ, rfl⟩ a'
    change tE (σ (tE.symm a')) ∈ W'.1 ↔ a' ∈ W'.1
    rw [← hR, hσ, hR, RingEquiv.apply_symm_apply]
  · intro hσ'
    refine ⟨(conjAutMulEquiv thL tE hc).symm σ', fun a => ?_, by simp⟩
    rw [conjAutMulEquiv_symm_apply, hR, RingEquiv.apply_symm_apply, hσ', ← hR]

include hc in
theorem comap_iff {W : towerPlace k L A l S} {W' : towerPlace k' L' A' l S'} (hR : PlR tE W W')
    {V : HPlace k L} {V' : HPlace k' L'} (hV : PlacesCorrespond thL V V') :
    W.1.comap (algebraMap L _) = V.1 ↔ W'.1.comap (algebraMap L' _) = V'.1 := by
  have key : ∀ x, x ∈ W.1.comap (algebraMap L _) ↔ thL x ∈ W'.1.comap (algebraMap L' _) := by
    intro x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hR, hc]
  constructor
  · intro h
    ext y
    have h1 := key (thL.symm y)
    rw [RingEquiv.apply_symm_apply] at h1
    rw [← h1, h, hV, RingEquiv.apply_symm_apply]
  · intro h
    ext x
    rw [key, h, ← hV]

end

end StabilizerTransport
end G
end PadicSections
