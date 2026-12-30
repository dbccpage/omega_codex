import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusFixingPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.OneSidedCuspStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.KrullHausdorff

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
  {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ne_one_of_twCan (hCan : CanonicalGeneratorExistsUnique) (hSep : InertiaGroupsSeparated) (hT : twTowHyp k L A l S)
    (z : ℕ → k) (hz : twRoots k l z) (W : towerPlace k L A l S) (hW : twOverSet k L S _ W.1)
    (si : towerGaloisGroup₂ k L A l S) (hsi : twCan z W si) : si ≠ 1 := by
  intro h1
  apply (hSep k L A l S hT).1 W hW
  rw [(hCan k L A l S (twBase_of_twTowHyp₂ hT) z hz W).2 si hsi, h1, Subgroup.zpowers_one_eq_bot]
  haveI : T2Space (towerGaloisGroup₂ k L A l S) := t2Space_tower_galois_group k L A l S hT.2.2.2.2.1
  apply SetLike.coe_injective
  rw [Subgroup.coe_topologicalClosure_bot, closure_singleton]
  rfl

theorem exists_map_twStab_le_twStab (hCan : CanonicalGeneratorExistsUnique) (hFC : FrobeniusOnCanonicalGenerator) (hSep : InertiaGroupsSeparated)
    (hTr : TowerTransitiveOnPlaces) (hPF : frobeniusPowFixesPlace) (hCor : FrobeniusEigenMemInertia) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S')
    (hT : twTowHyp k L A l S) (hb' : twBase k' L' A' l) (hC' : PadicSections.V.IsAlgebraicOverFiniteField k')
    (hF : twFrob Q ph) (hF' : twFrob Q ps)
    (hcj : ∀ g g', twIsConj ph g g' → twIsConj ps (al g) (al g'))
    (W : towerPlace k L A l S) (hW : twOverSet k L S _ W.1) :
    ∃ W' : towerPlace k' L' A' l S', twOverSet k' L' S' _ W'.1 ∧
      (twStab W).map al.toMulEquiv.toMonoidHom ≤ twStab W' := by
  have hb := twBase_of_twTowHyp₂ hT
  obtain ⟨n, g, hn, hfixW⟩ := exists_galois_trans_frobenius_pow_fixes_place hPF hTr hT Q ph hF W hW
  have hFf : twFrob (Q ^ n) (g.toRingEquiv.trans (ph ^ n)) :=
    comp_frob g _ _ (twFrob_pow ph Q hF n hn)
  have hFf' : twFrob (Q ^ n) ((al g).toRingEquiv.trans (ps ^ n)) :=
    comp_frob (al g) _ _ (twFrob_pow ps Q hF' n hn)
  have hcjf : ∀ x y, twIsConj (g.toRingEquiv.trans (ph ^ n)) x y →
      twIsConj ((al g).toRingEquiv.trans (ps ^ n)) (al x) (al y) :=
    twIsConj_trans_map g (ph ^ n) (ps ^ n) al.toMulEquiv
      (twIsConj_pow_map ph ps al.toMulEquiv hF.2.2.1 hcj n)
  haveI : IsAlgClosed k := hb.1
  haveI : IsAlgClosed k' := hb'.1
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hb.2.2.2.2.1 hb.2.2.2.2.2
  obtain ⟨z', hz'⟩ := exists_compatible_roots_of_unity₂ (k := k') l hb'.2.2.2.2.1 hb'.2.2.2.2.2
  obtain ⟨⟨si, hsi, -⟩, hgen⟩ := hCan k L A l S hb z hz W
  have hIW := hgen si hsi
  obtain ⟨u, hu⟩ := ptCuspE_conj _ hFf.2.2.1 si
  have hu' := hFC k L A l S hb z hz (Q ^ n) _ hFf.2.1 hFf.2.2.1 (fun a => hFf.2.2.2.1 (z a))
    W hfixW si u hsi hu
  subst hu'
  have hc := hcjf si _ hu
  rw [map_pow] at hc
  have hne : al si ≠ 1 := by
    intro h
    exact ne_one_of_twCan hCan hSep hT z hz W hW si hsi (al.injective (h.trans (map_one al).symm))
  obtain ⟨W', hW'o, hW'm⟩ := hCor k' L' A' l S' hb' hC' (Q ^ n) _ hFf' (al si) hne hc
  obtain ⟨⟨si', hsi', -⟩, hgen'⟩ := hCan k' L' A' l S' hb' z' hz' W'
  have hclosed : IsClosed (twStab W' : Set (towerGaloisGroup₂ k' L' A' l S')) := by
    rw [hgen' si' hsi']
    exact Subgroup.isClosed_topologicalClosure _
  refine ⟨W', hW'o, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  show al τ ∈ twStab W'
  have hsub : ((Subgroup.zpowers si : Subgroup (towerGaloisGroup₂ k L A l S)) : Set (towerGaloisGroup₂ k L A l S)) ⊆
      al ⁻¹' (twStab W' : Set (towerGaloisGroup₂ k' L' A' l S')) := by
    rintro _ ⟨m, rfl⟩
    show al (si ^ m) ∈ twStab W'
    rw [map_zpow]
    exact zpow_mem hW'm m
  have hcl : IsClosed (al ⁻¹' (twStab W' : Set (towerGaloisGroup₂ k' L' A' l S'))) :=
    hclosed.preimage al.continuous
  have hτ' : τ ∈ closure ((Subgroup.zpowers si : Subgroup (towerGaloisGroup₂ k L A l S)) : Set _) := by
    rw [← Subgroup.topologicalClosure_coe, ← hIW]
    exact hτ
  exact closure_minimal hsub hcl hτ'

end G
end PadicSections

end
