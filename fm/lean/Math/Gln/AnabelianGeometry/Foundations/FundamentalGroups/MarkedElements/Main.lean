import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.LastMarkedElement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.Centralizers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.Marks
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedElements.TorsionFree
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.DeterminantLaw.LinearCoordinates

noncomputable section

namespace PadicSections
namespace G
namespace TypeZeroMarkedElements

theorem ty2_unit {l : ℕ} [Fact l.Prime] (z : ℤ_[l]) (h : IsUnit (PadicInt.toZModPow 1 z)) : IsUnit z := by
  have hl : l.Prime := Fact.out
  have : Fact (1 < l ^ 1) := ⟨by rw [pow_one]; exact hl.one_lt⟩
  by_contra hz
  have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[l] := (IsLocalRing.mem_maximalIdeal z).2 hz
  rw [PadicInt.maximalIdeal_eq_span_p] at hm
  have hk : z ∈ RingHom.ker (PadicInt.toZModPow (p := l) 1) := by
    rw [PadicInt.ker_toZModPow, pow_one]; exact hm
  rw [RingHom.mem_ker] at hk
  rw [hk] at h
  exact not_isUnit_zero h

theorem lastMarkedUnitValue_of_dualCharacters (hK : InertiaDualCharacters) : LastMarkedUnitValue := by
  intro l _ n hn E' _ _ _ _ _ _ F hF c' hty ch hD i
  obtain ⟨p, k, _, hp, hpl, hch, hac, hfin, a, ha, al, hmk⟩ := hty
  have hl : l.Prime := Fact.out
  have hl0 : (l : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hx := mk_eq l a _ (mk_holds l a E' F c' al hmk)
  have hD' := tr_holds l F (HR.MarkedLineGaloisGroup l a) _ ch al.symm hD
  obtain ⟨-, -, -, -, -, ⟨hc, hv, -⟩, -, -⟩ := hD'
  obtain ⟨⟨δ, hδc, hδv, hδu⟩, huniq⟩ := hK k l n a hl hl0 hn ha _ hx 1 le_rfl
  let χ : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ 1)) :=
    (PadicInt.toZModPow (p := l) 1).toAddMonoidHom.toMultiplicative.comp
      ((ch i).comp al.symm.symm.toMulEquiv.toMonoidHom)
  have hχc : Continuous χ :=
    (continuous_ofAdd.comp ((GenusOneDeterminantLaw.DetL.toZModPow_cont l 1).comp (continuous_toAdd.comp (hc i))))
  have hχ : χ = δ i := by
    refine huniq χ (δ i) hχc (hδc i) (fun m => ?_)
    rw [hδv i m]
    have h1 := hv i m
    show Multiplicative.ofAdd (PadicInt.toZModPow 1 (Multiplicative.toAdd
      (((ch i).comp al.symm.symm.toMulEquiv.toMonoidHom) (al.symm (c' (Fin.castLE (Nat.sub_le n 1) m)))))) = _
    rw [h1]
    split_ifs <;> simp
  have hu := hδu i
  rw [← hχ] at hu
  apply ty2_unit
  have e2 : (al.symm.symm.toMulEquiv.toMonoidHom) (al.symm (c' ⟨n - 1, by omega⟩)) = c' ⟨n - 1, by omega⟩ :=
    al.apply_symm_apply _
  have hu' : IsUnit (PadicInt.toZModPow 1 (Multiplicative.toAdd (((ch i).comp al.symm.symm.toMulEquiv.toMonoidHom)
      (al.symm (c' ⟨n - 1, by omega⟩))))) := hu
  rwa [MonoidHom.comp_apply, e2] at hu'

end TypeZeroMarkedElements

theorem typeZeroMarkedProperties_of_inertiaDualCharacters (hK : TypeZeroMarkedElements.InertiaDualCharacters) : TypeZeroMarkedProperties :=
  TypeZeroMarkedElements.typeZeroMarkedProperties_of_transport TypeZeroMarkedElements.mk_holds TypeZeroMarkedElements.tr_holds (TypeZeroMarkedElements.markedElementsHypotheses_of_torsionFree hK TypeZeroMarkedElements.lowerCentralGradedTorsionFree_holds)

theorem lastMarkedUnitValue_of_inertiaDualCharacters (hK : TypeZeroMarkedElements.InertiaDualCharacters) : LastMarkedUnitValue := TypeZeroMarkedElements.lastMarkedUnitValue_of_dualCharacters hK

end G
end PadicSections
