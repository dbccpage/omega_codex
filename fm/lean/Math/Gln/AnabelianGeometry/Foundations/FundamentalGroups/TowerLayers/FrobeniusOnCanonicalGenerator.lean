import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.PowerCongruence

noncomputable section

namespace PadicSections
namespace G

open B

theorem twFrobCan (hC : CanonicalGeneratorExistsUnique) : FrobeniusOnCanonicalGenerator := by
  intro k L A _ _ _ _ _ l S hb z hz Q ph h1 h2 hQ W hW si g hsi hg
  have hWm : ∀ x, x ∈ W.1 ↔ ph x ∈ W.1 := fun x => by
    show x ∈ W.1 ↔ x ∈ W.1.comap ph.toRingHom
    rw [hW]
  have hWs : ∀ x, x ∈ W.1 ↔ ph.symm x ∈ W.1 := fun x => by
    rw [hWm (ph.symm x), RingEquiv.apply_symm_apply]
  have hl : l.Prime := hb.2.2.2.2.1
  have hcop : Q.Coprime l := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 ?_)
    rintro ⟨q, rfl⟩
    have hp1 := (hz 1).1
    have hz1 : z 1 ^ (l * q) = 1 := by
      rw [pow_mul, show z 1 ^ l = 1 by simpa using hp1.pow_eq_one, one_pow]
    have h := hQ 1
    rw [← map_pow, ← map_pow, hz1, map_one, map_one] at h
    have h3 : algebraMap L _ (algebraMap k L (z 1)) = (1 : twT k L A l S) :=
      ph.injective (by rw [h, map_one])
    rw [← map_one (algebraMap L (twT k L A l S))] at h3
    have h4 := (algebraMap L (twT k L A l S)).injective h3
    rw [← map_one (algebraMap k L)] at h4
    have h5 := (algebraMap k L).injective h4
    rw [h5] at hp1
    have := hp1.eq_orderOf
    rw [orderOf_one, pow_one] at this
    exact hl.one_lt.ne' this
  let z' : ℕ → k := fun a => z a ^ Q
  have hz' : twRoots k l z' := fun a =>
    ⟨(hz a).1.pow_of_coprime Q (Nat.Coprime.pow_right a hcop), by
      show (z (a + 1) ^ Q) ^ l = z a ^ Q
      rw [← pow_mul, mul_comm, pow_mul, (hz a).2]⟩
  obtain ⟨⟨s0, _, huniq⟩, _⟩ := hC k L A l S hb z' hz' W
  have hst : ∀ a, si a ∈ W.1 ↔ a ∈ W.1 := hsi.1
  have hgc : twCan z' W g := by
    refine ⟨fun a => ?_, fun V hV t ht a m y hy hu => ?_⟩
    · show g a ∈ W.1 ↔ a ∈ W.1
      rw [hg, ← hWm, hst, ← hWs]
    · let R := restrictRingEquivBase ph.symm h2 (by simpa using h1)
      have hRs : ∀ x, algebraMap L _ (R x) = ph.symm (algebraMap L _ x) :=
        restrictRingEquivBase_spec ph.symm h2 (by simpa using h1)
      have hRV : ∀ x, x ∈ V.1 ↔ R x ∈ V.1 := by
        intro x
        rw [← hV]
        simp only [ValuationSubring.mem_comap]
        rw [hRs]
        exact hWs _
      have ht' := isUniformizer_map_ringEquiv V R hRV t ht
      have hu' : W.1.valuation (ph.symm y ^ (l ^ a) * algebraMap L _ (R t) ^ (-m)) = 1 := by
        rw [hRs]
        have := (valuation_eq_one_lt_one_iff_of_ringEquiv W.1 W.1 ph.symm hWs _).1.1 hu
        simpa [map_mul, map_zpow₀] using this
      have key := hsi.2 V hV (R t) ht' a m (ph.symm y) (by simpa using hy) hu'
      refine (valuation_eq_one_lt_one_iff_of_ringEquiv W.1 W.1 ph.symm hWs _).2.2 ?_
      have hc' : ph.symm (algebraMap L _ (algebraMap k L (z' a))) =
          algebraMap L _ (algebraMap k L (z a)) := by
        rw [RingEquiv.symm_apply_eq, hQ a]
        simp [z', map_pow]
      have hgy : ph.symm (g y) = si (ph.symm y) := by rw [hg y, RingEquiv.symm_apply_apply]
      simpa [map_sub, map_div₀, map_zpow₀, hgy, hc'] using key
  have hsc : twCan z' W (si ^ Q) := by
    refine ⟨pow_mem hsi.1 Q, fun V hV t ht a m y hy hu => ?_⟩
    have hza : z a ≠ 0 := (hz a).1.ne_zero (pow_ne_zero _ hl.ne_zero)
    set c : twT k L A l S := algebraMap L _ (algebraMap k L (z a)) with hcdef
    have hc0 : c ≠ 0 := by simpa [hcdef] using hza
    have hci : c⁻¹ ∈ W.1 := by
      rw [hcdef, ← map_inv₀, ← map_inv₀]; exact W.2.2 _
    have hsiW : ∀ x, x ∈ W.1 ↔ si.toRingEquiv x ∈ W.1 := fun x => (hst x).symm
    have main := valuation_pow_apply_div_sub_lt_one W.1 si c hc0 (W.2.2 _) hci m
      (fun y => y ≠ 0 ∧ W.1.valuation (y ^ (l ^ a) * algebraMap L _ t ^ (-m)) = 1)
      (fun y hy => ⟨by simpa using hy.1, by
        have := (valuation_eq_one_lt_one_iff_of_ringEquiv W.1 W.1 si.toRingEquiv hsiW _).1.1 hy.2
        simpa [map_mul, map_zpow₀] using this⟩)
      (fun y hy => hy.1) (fun y hy => hsi.2 V hV t ht a m y hy.1 hy.2) Q y ⟨hy, hu⟩
    have hz'c : algebraMap L (twT k L A l S) (algebraMap k L (z' a)) = c ^ Q := by
      simp [z', hcdef, map_pow]
    rw [hz'c]
    exact main
  exact (huniq g hgc).trans (huniq _ hsc).symm

end G
end PadicSections

end
