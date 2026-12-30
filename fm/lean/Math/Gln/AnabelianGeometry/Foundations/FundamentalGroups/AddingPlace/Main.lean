import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.Compatibility

noncomputable section

namespace PadicSections
namespace G

open B

theorem twStep_of (hPF : frobeniusPowFixesPlace) (hPL : frobeniusPowActsProL) (hC : frobeniusConjIsHomeomorph)
    (hMo : TowerMonotoneRestrictionOnto) (hTr : TowerTransitiveOnPlaces) (hTR : TowerRelativeTransitive) (hSO : InertiaRestrictionSurjective)
    (hE : TowerAutomorphismExtends₂) (hSep : InertiaGroupsSeparated) (hDat : TwDatumC) (hEig : TwEigC) (hPt : matchFixedPlaceTransfer)
    (hTw : matchTwistStable) (hPu : frobeniusPush) (hOut : ∀ l, cuspPreservingIsoLift l) : matchExtendsByPlace := by
  intro k L A k' L' A' _ _ _ _ _ _ _ _ _ _ l S S' Q ph ps al hM x hx
  obtain ⟨hT, hT'⟩ := match_tow hM
  have hB := twTowHyp_twBase hT
  have hB' := twTowHyp_twBase hT'
  haveI := hT.1
  haveI := hT'.1
  haveI := hT.2.2.2.2.1
  haveI := hT'.2.2.2.2.1
  have hl : l.Prime := hT.2.2.2.2.2.1
  have hFn : ∀ n, 1 ≤ n → twFrob (Q ^ n) (ph ^ n) := fun n hn => by
    have := (match_frob (hTw k L A k' L' A' l S S' Q ph ps al hM 1 n hn)).1
    rwa [ringEquiv_trans_one_toRingEquiv] at this
  obtain ⟨n, ga, W0, hn, hW0, hfix0⟩ := exists_place_over_fixed_by_pow_trans hPF hTr hC ph hT hFn x
  have M0 := hTw k L A k' L' A' l S S' Q ph ps al hM ga n hn
  generalize (ph ^ n).trans ga.toRingEquiv = ψ0 at M0 hfix0
  generalize (ps ^ n).trans (al ga).toRingEquiv = ψ0' at M0
  obtain ⟨m1, hm1, hPL1⟩ := hPL k L A l S (Q ^ n) ψ0 hT (match_frob M0).1
  obtain ⟨m2, hm2, hPL2⟩ := hPL k' L' A' l S' (Q ^ n) ψ0' hT' (match_frob M0).2
  have hl1 : 1 ≤ l - 1 := by have := hl.two_le; omega
  obtain ⟨M, hMdef⟩ : ∃ M, M = m1 * (m2 * (l - 1)) := ⟨_, rfl⟩
  have hMM : M = m2 * (m1 * (l - 1)) := by rw [hMdef]; ring
  have hM1 : 1 ≤ M := by rw [hMdef]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have M1 := hTw k L A k' L' A' l S S' (Q ^ n) ψ0 ψ0' al M0 1 M hM1
  rw [ringEquiv_trans_one_toRingEquiv, map_one, ringEquiv_trans_one_toRingEquiv] at M1
  have hfix1 : W0.1.comap (ψ0 ^ M).toRingHom = W0.1 := valuationSubring_comap_pow_eq_of_comap_eq ψ0 W0.1 hfix0 M
  generalize hψ1 : ψ0 ^ M = ψ1 at M1 hfix1
  generalize hψ1' : ψ0' ^ M = ψ1' at M1
  obtain ⟨hψ1F, hψ1F'⟩ := match_frob M1
  have hQ1 : (Q ^ n) ^ M % l = 1 := by
    rw [hMdef, show m1 * (m2 * (l - 1)) = (m1 * m2) * (l - 1) by ring]
    exact fermat_pow_mul_pred_mod_prime hl (frob_coprime hT (match_frob M0).1) _
  obtain ⟨W0', hW0'no, hfix1'⟩ := hPt k L A k' L' A' l S S' _ ψ1 ψ1' al M1
    ⟨W0, over_of_below hx W0 hW0, hfix1⟩
  let x' : HPlace k' L' := towerPlaceBelow₃ W0'
  have hW0' : W0'.1.comap (algebraMap L' _) = x'.1 := rfl
  have hx' : x' ∉ S' := fun h => hW0'no ⟨x', h, hW0'⟩
  have hle := (hMo k L A l S _ hB (Set.subset_insert x S)).1
  have hle' := (hMo k' L' A' l S' _ hB' (Set.subset_insert x' S')).1
  obtain ⟨W, hWW0⟩ := exists_towerPlace_extending hle W0
  obtain ⟨W', hWW0'⟩ := exists_towerPlace_extending hle' W0'
  have hW : W.1.comap (algebraMap L _) = x.1 := (comap_algebraMap_eq_of_extends W0 W hWW0).trans hW0
  have hW' : W'.1.comap (algebraMap L' _) = x'.1 := (comap_algebraMap_eq_of_extends W0' W' hWW0').trans hW0'
  obtain ⟨php, hagp, hphp, hfixW⟩ := exists_frobenius_extension_insert hE hTR hMo hB ψ1 hψ1F W0 hW0 hfix1 W hWW0
  obtain ⟨php', hagp', hphp', hfixW'⟩ :=
    exists_frobenius_extension_insert hE hTR hMo hB' ψ1' hψ1F' W0' hW0' hfix1' W' hWW0'
  obtain ⟨r, Wc, hWc1, hWc2⟩ := exists_towerPlace_enumeration (A := A) (l := l) S (insert x S) hT.2.2.2.2.2.2.2.1
  obtain ⟨r', Wc', hWc1', hWc2'⟩ :=
    exists_towerPlace_enumeration (A := A') (l := l) S' (insert x' S') hT'.2.2.2.2.2.2.2.1
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hl hT.2.2.2.2.2.2.1
  obtain ⟨z', hz'⟩ := exists_compatible_primitive_roots (k := k') hl hT'.2.2.2.2.2.2.1
  have hPL1' : ∀ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal → IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) →
      (∀ g g', twIsConj ψ1 g g' → (g ∈ N ↔ g' ∈ N)) →
      ∃ a : ℕ, ∀ g g', twIsConj (ψ1 ^ (l ^ a)) g g' → g' * g⁻¹ ∈ N := by
    intro N hN hNo hNs
    obtain ⟨a, ha⟩ := hPL1 (m2 * (l - 1)) (Nat.one_le_iff_ne_zero.2 (by positivity)) N hN hNo
      (by rw [← hMdef, hψ1]; exact hNs)
    exact ⟨a, fun g g' h => ha g g' (by rw [← hMdef, pow_mul, hψ1]; exact h)⟩
  have hPL2' : ∀ N : Subgroup (towerGaloisGroup₂ k' L' A' l S'), N.Normal →
      IsOpen (N : Set (towerGaloisGroup₂ k' L' A' l S')) →
      (∀ g g', twIsConj ψ1' g g' → (g ∈ N ↔ g' ∈ N)) →
      ∃ a : ℕ, ∀ g g', twIsConj (ψ1' ^ (l ^ a)) g g' → g' * g⁻¹ ∈ N := by
    intro N hN hNo hNs
    obtain ⟨a, ha⟩ := hPL2 (m1 * (l - 1)) (Nat.one_le_iff_ne_zero.2 (by positivity)) N hN hNo
      (by rw [← hMM, hψ1']; exact hNs)
    exact ⟨a, fun g g' h => ha g g' (by rw [← hMM, pow_mul, hψ1']; exact h)⟩
  obtain ⟨F, e, hr, eb, hdat, hq, -, hphi, hrho⟩ := towerPlace_full hDat hEig hPu hC hMo hx hT z hz
    W hW r Wc hWc1 hWc2 ψ1 hψ1F hQ1 php hagp hphp hfixW hPL1'
  obtain ⟨F', e', hr', eb', hdat', hq', -, hphi', hrho'⟩ := towerPlace_full hDat hEig hPu hC hMo hx'
    hT' z' hz' W' hW' r' Wc' hWc1' hWc2' ψ1' hψ1F' hQ1 php' hagp' hphp' hfixW' hPL2'
  obtain ⟨eC, hkc⟩ := cusps_preserved_insert hTr hSep hSO hT hT' hle hle' al (mem_inertiaGroupsOver_iff_map_mem M1)
    Wc hWc1 hWc2 Wc' hWc1' hWc2' F.D F'.D e hr eb e' hr' eb' hdat.1 hdat'.1
    hdat.2.2.2.2.1 hdat'.2.2.2.2.1
  have hcomm : ∀ u, (eb.trans (al.trans eb'.symm)) (F.ph u) =
      F'.ph ((eb.trans (al.trans eb'.symm)) u) := by
    intro u
    have h1 := match_conj M1 _ _ (hphi u)
    have h2 := hphi' ((eb.trans (al.trans eb'.symm)) u)
    have e1 : eb' ((eb.trans (al.trans eb'.symm)) u) = al (eb u) := eb'.apply_symm_apply _
    rw [e1] at h2
    have h3 := twIsConj_unique₂ h1 h2
    show eb'.symm (al (eb (F.ph u))) = _
    rw [h3, ContinuousMulEquiv.symm_apply_apply]
  obtain ⟨alp, hpi, hde, hc, j, -, hj⟩ := hOut l hl F F' (hq.trans hq'.symm) _ eC hkc hcomm
  obtain ⟨c', hc'⟩ := hC k' L' A' l (insert x' S') _ php' (towHyp_insert hx' hT') hphp'
  refine ⟨x', n * M, hx', Nat.one_le_iff_ne_zero.2 (by positivity), php,
    php'.trans (e' j).toRingEquiv, e.symm.trans (alp.trans e'), ?_,
    over_final hle F.D F'.D e eb e' eb' hdat.1 hdat'.1 al alp hpi⟩
  rw [pow_mul]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hM
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, twHypS_insert hx hT.2.2.2.2.2.2.2,
    twHypS_insert hx' hT'.2.2.2.2.2.2.2, hT.2.1, hT'.2.1, hphp, twFrob_trans_galois hphp' (e' j),
    inertia_twist_of_twStab_eq hTr hB hB' W hW Wc hWc1 hWc2 F.D e hr hdat.2.2.2.1 hdat.2.2.2.2.1 W' hW'
      Wc' hWc1' hWc2' F'.D e' hr' hdat'.2.2.2.1 hdat'.2.2.2.2.1 alp eC hde hc,
    conj_final php php' F F' e e' alp j hrho hrho' hj c' hc'⟩

end G
end PadicSections

end
