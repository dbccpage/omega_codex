import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.ResidueField

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem wittRing_isDiscreteValuationRing_and_irreducible (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (hom : IsAdditiveModMaximalIdeal om)
    (hR1 : R1) (hR1c : R1c) :
    IsDiscreteValuationRing (WittRingOfSource X om) ∧ Irreducible (p : WittRingOfSource X om) := by
  obtain ⟨⟨hpu, hd⟩, -⟩ := wittCoefficients_isUnit_or_dvd_and_residue_map X hX om hR1
  have hW : WRing X om (TeichmullerWittSubring X.k om (qq X)) :=
    ⟨le_refl _, fun x => Subring.subset_closure (Or.inl ⟨x, trivial, rfl⟩), hpu, hd⟩
  obtain ⟨-, -, hn, -⟩ := hR1c p K X hX om hom _ hW
  have hp0 : (p : WittRingOfSource X om) ≠ 0 := by
    intro h
    have h2 : ((p : WittRingOfSource X om) : PadicAlgCl p) = 0 := by rw [h]; rfl
    push_cast at h2
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h2
  have hirr : Irreducible (p : WittRingOfSource X om) := by
    refine ⟨hpu, fun a b hab => ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨ha, hb⟩ := hc
    obtain ⟨a', rfl⟩ := (hd a).resolve_left ha
    obtain ⟨b', rfl⟩ := (hd b).resolve_left hb
    have h3 : (p : WittRingOfSource X om) * (1 - p * (a' * b')) = 0 := by linear_combination hab
    rcases mul_eq_zero.mp h3 with h | h
    · exact hp0 h
    · exact hpu (isUnit_iff_exists_inv.mpr ⟨a' * b', by linear_combination -h⟩)
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have h := hn 1 1
    have hnd : ¬ (p : WittRingOfSource X om) ^ 1 ∣ 1 := fun h' => hpu (isUnit_of_dvd_one (by simpa using h'))
    rw [← h] at hnd
    push Not at hnd
    simpa using hnd
  refine ⟨IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨p, hirr, fun {x} hx => ?_⟩, hirr⟩
  have hx0 : 0 < ‖(x : PadicAlgCl p)‖ := by
    rw [norm_pos_iff]
    exact fun h => hx (Subtype.ext (by simpa using h))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hx0 hp1
  have hex : ∃ n, ¬ (p : WittRingOfSource X om) ^ n ∣ x := by
    refine ⟨N, fun h => ?_⟩
    have := (hn N x).mpr h
    rw [norm_pow] at this
    exact absurd this (not_le.mpr hN)
  classical
  set n0 := Nat.find hex with hn0
  have hspec : ¬ (p : WittRingOfSource X om) ^ n0 ∣ x := Nat.find_spec hex
  have hn0pos : n0 ≠ 0 := by
    intro h; rw [h, pow_zero] at hspec; exact hspec (one_dvd _)
  have hmin : (p : WittRingOfSource X om) ^ (n0 - 1) ∣ x := by
    have := Nat.find_min hex (show n0 - 1 < n0 by omega)
    push Not at this
    exact this
  obtain ⟨u, hu⟩ := hmin
  have huu : IsUnit u := by
    refine (hd u).resolve_right fun ⟨v, hv⟩ => hspec ⟨v, ?_⟩
    rw [hu, hv, show n0 = n0 - 1 + 1 by omega, pow_succ]
    ring_nf
    simp
  exact ⟨n0 - 1, huu.unit, by rw [IsUnit.unit_spec, hu]⟩

end Hzk
end G
end PadicSections
