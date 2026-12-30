import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Automorphisms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.ValuationSubrings

noncomputable section

namespace PadicSections
namespace G
namespace TowerTransport₂

open B CompatibleAutomorphismTransport ValuationSubringImage₂

section
variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

def PlacesCorrespond (thL : L ≃+* L') (V : HPlace k L) (V' : HPlace k' L') : Prop :=
  ∀ x, x ∈ V.1 ↔ thL x ∈ V'.1

def PlaceSetsCorrespond (thL : L ≃+* L') (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) : Prop :=
  (∀ V ∈ S, ∃ V' ∈ S', PlacesCorrespond thL V V') ∧ ∀ V' ∈ S', ∃ V ∈ S, PlacesCorrespond thL V V'

theorem placesCorrespond_symm {thL : L ≃+* L'} {V : HPlace k L} {V' : HPlace k' L'} (h : PlacesCorrespond thL V V') :
    PlacesCorrespond thL.symm V' V := by
  intro y
  rw [h, RingEquiv.apply_symm_apply]

theorem placeSetsCorrespond_symm {thL : L ≃+* L'} {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
    (h : PlaceSetsCorrespond thL S S') : PlaceSetsCorrespond thL.symm S' S :=
  ⟨fun V' hV' => (h.2 V' hV').imp fun _ hV => ⟨hV.1, placesCorrespond_symm hV.2⟩,
    fun V hV => (h.1 V hV).imp fun _ hV' => ⟨hV'.1, placesCorrespond_symm hV'.2⟩⟩

variable {E E' : Type} [Field E] [Algebra L E] [Field E'] [Algebra L' E']

theorem over_of {thL : L ≃+* L'} {tE : E ≃+* E'} (hc : Compat thL tE) {S : Set (HPlace k L)}
    {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S') {W : ValuationSubring E}
    {W' : ValuationSubring E'} (hW : ∀ x, x ∈ W ↔ tE x ∈ W') :
    twOverSet k L S E W → twOverSet k' L' S' E' W' := by
  rintro ⟨V, hV, hVW⟩
  obtain ⟨V', hV', hp⟩ := hS.1 V hV
  refine ⟨V', hV', ?_⟩
  ext y
  rw [ValuationSubring.mem_comap]
  have h1 := hp (thL.symm y)
  rw [RingEquiv.apply_symm_apply] at h1
  rw [← h1, ← hVW, ValuationSubring.mem_comap, hW, hc, RingEquiv.apply_symm_apply]

theorem cAutE_mem_galoisInertiaSet {thL : L ≃+* L'} {tE : E ≃+* E'} (hc : Compat thL tE) {W : ValuationSubring E}
    {W' : ValuationSubring E'} (hW : ∀ x, x ∈ W ↔ tE x ∈ W') {σ : E ≃ₐ[L] E}
    (hσ : σ ∈ galoisInertiaSet L E W) : conjAutMulEquiv thL tE hc σ ∈ galoisInertiaSet L' E' W' := by
  refine ⟨fun a' => ?_, fun a' ha' => ?_⟩
  · rw [conjAutMulEquiv_apply, ← hW, hσ.1, hW, RingEquiv.apply_symm_apply]
  · rw [conjAutMulEquiv_apply]
    have ha : tE.symm a' ∈ W := by rw [hW, RingEquiv.apply_symm_apply]; exact ha'
    have h2 := (valuation_lt_one_iff_map_of_mem_iff tE hW (σ (tE.symm a') - tE.symm a')).1 (hσ.2 _ ha)
    rwa [map_sub, RingEquiv.apply_symm_apply] at h2

theorem one_mem_galoisInertiaSet (W : ValuationSubring E) : (1 : E ≃ₐ[L] E) ∈ galoisInertiaSet L E W :=
  ⟨fun _ => Iff.rfl, fun a _ => by simp⟩

end

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']

theorem unram_of {thK : k ≃+* k'} {thL : L ≃+* L'} (hk : Compat thK thL)
    {S : Set (HPlace k L)} {S' : Set (HPlace k' L')} (hS : PlaceSetsCorrespond thL S S')
    {E : IntermediateField L A} {E' : IntermediateField L' A'} (tE : E ≃+* E') (hc : Compat thL tE) :
    twUnramOff k L A S E → twUnramOff k' L' A' S' E' := by
  intro hU W' hW'1 hW'2 hW'3
  have hW : ∀ x, x ∈ valuationSubringMap tE.symm W' ↔ tE x ∈ W' := fun x => Iff.rfl
  have hI := hU (valuationSubringMap tE.symm W') (fun h => hW'1 ((valuationSubring_eq_top_iff_of_mem_iff tE hW).1 h)) (fun c => by
      rw [hW, hc, hk]; exact hW'2 (thK c)) (fun h => hW'3 (over_of hc hS hW h))
  ext σ'
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    have hW2 : ∀ y, y ∈ W' ↔ tE.symm y ∈ valuationSubringMap tE.symm W' := fun y => by
      rw [hW, RingEquiv.apply_symm_apply]
    have h3 := cAutE_mem_galoisInertiaSet (compat_symm hc) hW2 h
    rw [hI, Set.mem_singleton_iff] at h3
    have h4 : σ' = conjAutMulEquiv thL tE hc (conjAutMulEquiv thL.symm tE.symm (compat_symm hc) σ') :=
      ((conjAutMulEquiv thL tE hc).apply_symm_apply σ').symm
    rw [h4, h3, map_one]
  · rintro rfl; exact one_mem_galoisInertiaSet W'

variable (k L A) in
def Idx (l : ℕ) (S : Set (HPlace k L)) (E : IntermediateField L A) : Prop :=
  FiniteDimensional L E ∧ IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E

theorem idx_of {thK : k ≃+* k'} {thL : L ≃+* L'} {th : A ≃+* A'} (hk : Compat thK thL)
    (hL : Compat thL th) {l : ℕ} {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
    (hS : PlaceSetsCorrespond thL S S') (E : IntermediateField L A) :
    Idx k L A l S E → Idx k' L' A' l S' (ifPre thL.symm th.symm (compat_symm hL) E) := by
  rintro ⟨h1, h2, ⟨a, ha⟩, h4⟩
  let tE := (ifPreE thL.symm th.symm (compat_symm hL) E).symm
  have hc : Compat thL tE := compat_symm (compat_ifPreE _ _ _ E)
  exact ⟨finite_of thL tE hc, galois_of thL tE hc, ⟨a, (finrank_eq thL tE hc).symm.trans ha⟩,
    unram_of hk hS tE hc h4⟩

theorem unramifiedTower_transport_eq {thK : k ≃+* k'} {thL : L ≃+* L'} {th : A ≃+* A'} (hk : Compat thK thL)
    (hL : Compat thL th) (l : ℕ) {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
    (hS : PlaceSetsCorrespond thL S S') :
    ifPre thL.symm th.symm (compat_symm hL) (twT k L A l S) = twT k' L' A' l S' := by
  apply le_antisymm
  · intro y hy
    rw [mem_ifPre] at hy
    have hle : twT k L A l S ≤ ifPre thL th hL (twT k' L' A' l S') := by
      apply iSup_le
      rintro ⟨E, hE⟩ x hx
      rw [mem_ifPre]
      apply (le_iSup (fun E : {E : IntermediateField L' A' // Idx k' L' A' l S' E} => E.1)
        ⟨_, idx_of hk hL hS E hE⟩ : _ ≤ twT k' L' A' l S')
      rw [mem_ifPre, RingEquiv.symm_apply_apply]; exact hx
    have h2 := hle hy
    rwa [mem_ifPre, RingEquiv.apply_symm_apply] at h2
  · apply iSup_le
    rintro ⟨E', hE'⟩ y hy
    rw [mem_ifPre]
    apply (le_iSup (fun E : {E : IntermediateField L A // Idx k L A l S E} => E.1)
        ⟨_, idx_of (compat_symm hk) (compat_symm hL) (placeSetsCorrespond_symm hS) E' hE'⟩ : _ ≤ twT k L A l S)
    rw [mem_ifPre]
    change th (th.symm y) ∈ E'
    rw [RingEquiv.apply_symm_apply]; exact hy

end

end TowerTransport₂
end G
end PadicSections
