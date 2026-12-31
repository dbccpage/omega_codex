import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.DetectionStatements
import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.ValuePower
import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.NoUnitEigenvector
import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.NonzeroResolvent
import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.ResolventDegreeStatement
import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.RootExtractionStatement
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.InertiaSubgroup
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.FiniteFormLemmas

namespace PadicSections
namespace G

theorem tameInertiaDetection_of_degreeBound_of_rootExtraction (hD : ResolventDegreeBound) (hTw : ValueGroupRootExtraction) (p : ℕ) (ka E A : Type)
    [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E] (r : ℕ) [Fact r.Prime] :
    TameInertiaDetection p ka E A r := by
  classical
  intro hS hrp W hW τ t s ζ hI hK a
  have hp : Fact p.Prime := ⟨hS.1⟩
  have : CharP ka p := hS.2.2.1
  have : CharP A p := charP_of_injective_ringHom
    (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p
  have hr : r.Prime := Fact.out
  have hcl := hS.2.2.2.2
  have : Algebra.IsAlgebraic E A := hcl.isAlgebraic
  have hζ : IsPrimitiveRoot (ζ 1) r := by simpa using (hK.2.2 1).2.1
  have ia : IsIntegral E a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have iζ : IsIntegral E (ζ 1) := (Algebra.IsAlgebraic.isAlgebraic (ζ 1)).isIntegral
  obtain ⟨D, hDb⟩ := hD E A r a (ζ 1) ia iζ
  have hv : W.valuation (r : A) = 1 := by simpa using valuation_natCast_prime_pow_eq_one W hr hrp 1
  have hr0 : (r : A) ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  refine ⟨D, fun M hM h hhI hhR hhs => ?_⟩
  by_contra hha
  have hex : ∃ n, (h ^ (r ^ n)) a = a := hhR a
  set n0 := Nat.find hex with hn0
  have hn0a : (h ^ (r ^ n0)) a = a := Nat.find_spec hex
  have hn0z : n0 ≠ 0 := by
    intro h0; rw [h0, pow_zero, pow_one] at hn0a; exact hha hn0a
  set g := h ^ (r ^ (n0 - 1)) with hg
  have hgr : (g ^ r) a = a := by
    rw [hg, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0z)]
    exact hn0a
  have hga : g a ≠ a := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0z) one_pos)
  have hgI : IsInertiaElement g W := (ClosureInertiaSubgroup W).pow_mem hhI _
  have hgs : g (s M) = s M := fix_iter hhs _
  have hgζ : g (ζ 1) = ζ 1 := inert_fix_root hgI hr.ne_zero hv hζ.pow_eq_one
  obtain ⟨k, hk0, hkr, hy0⟩ := exists_eigenvalueResolvent_ne_zero g hr hr0 hζ hga
  set ω := ζ 1 ^ k with hω
  set y := EigenvalueResolvent g r a ω with hy
  have hωr : ω ^ r = 1 := by rw [hω, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hgω : g ω = ω := by rw [hω, map_pow, hgζ]
  have hgy : g y = ω * y := res_eigen g hr.one_lt.le hωr hgω hgr
  obtain ⟨iy, hdeg⟩ := hDb g k
  obtain ⟨N, hN1, hND, k', hk'⟩ := exists_valuation_pow_eq_zpow_of_isIntegral W t hK.2.1 hy0 iy
  have hsM := (hK.2.2 M).1
  have hs0 : s M ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ hr.ne_zero)] at hsM
    exact hK.1 ((map_eq_zero_iff _ (algebraMap E A).injective).mp hsM.symm)
  have hvt : W.valuation (algebraMap E A t) = W.valuation (s M) ^ (r ^ M) := by
    rw [← hsM, map_pow]
  rw [hvt] at hk'
  obtain ⟨n, hn, c, hz⟩ := hTw A W r hr.two_le y (s M) hy0 hs0 M N k' hN1
    (hND.trans (hdeg.trans hM)) hk'
  have hgz : g (y ^ n * s M ^ c) = ω ^ n * (y ^ n * s M ^ c) := by
    rw [map_mul, map_pow, map_zpow₀, hgy, hgs, mul_pow]; ring
  have hωn : (ω ^ n) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hωr, one_pow]
  have h1 := no_eigen hgI hr.ne_zero hv hωn hz hgz
  rw [hω, ← pow_mul, hζ.pow_eq_one_iff_dvd] at h1
  rcases (Nat.Prime.dvd_mul hr).mp h1 with h2 | h2
  · exact Nat.not_dvd_of_pos_of_lt hk0 hkr h2
  · exact hn h2

end G
end PadicSections
