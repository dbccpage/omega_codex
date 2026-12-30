import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.PlaceExistence

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem uniformizerNotQthPowerUnconditional_holds (q : ℕ) : UniformizerNotQthPowerUnconditional.{u} q := by
  intro k F _ _ _ hq V t ht g hg
  have h0 := Voc_unif_ne_zero V ht
  have hv : V.1.valuation g ^ q = V.1.valuation t := by rw [← map_pow, hg]
  have hg1 : V.1.valuation g < 1 := by
    by_contra h
    rw [not_lt] at h
    have h2 : (1 : V.1.ValueGroup) ≤ V.1.valuation g ^ q := one_le_pow₀ h
    rw [hv] at h2
    exact absurd ht.1 (not_lt.2 h2)
  have hgt := ht.2 g hg1
  have hA : V.1.valuation g ^ q ≤ V.1.valuation g ^ 2 :=
    pow_le_pow_right_of_le_one' hg1.le hq
  have hB : V.1.valuation g ^ 2 ≤ V.1.valuation t ^ 2 := pow_le_pow_left' hgt 2
  have hC : V.1.valuation t ^ 2 < V.1.valuation t := by
    rw [pow_two]
    calc V.1.valuation t * V.1.valuation t < 1 * V.1.valuation t :=
          mul_lt_mul_of_pos_right ht.1 (zero_lt_iff.2 h0)
      _ = V.1.valuation t := one_mul _
  have := hv ▸ (hA.trans hB)
  exact absurd (this.trans_lt hC) (lt_irrefl _)

theorem valueZPowUniformizerImplication_holds (q : ℕ) : ValueZPowUniformizerImplication.{u} q := by
  intro hD k F _ _ _ _ _ hq hF V t ht h hh
  obtain ⟨t0, ht0, hpow⟩ := hD k F hq hF V
  have he : V.1.valuation t = V.1.valuation t0 := le_antisymm (ht0.2 t ht.1) (ht.2 t0 ht0.1)
  rw [he]; exact hpow h hh

theorem OCaInPlaceLOf_pf (q : ℕ) : OCaInPlaceLOf.{u} q := by
  intro hD k F _ _ _ _ _ hq hF
  obtain ⟨V⟩ := functionFieldHasPlace_holds.{u} k F hF
  obtain ⟨t, ht, -⟩ := hD k F hq hF V
  exact ⟨V, t, ht⟩

theorem placesDiscreteImplication_holds (q : ℕ) : PlacesDiscreteImplication.{u} q := by
  intro hM hA hC hB k F _ _ _ _ _ hq hF V
  obtain ⟨a, ha0, ha1, hat⟩ := hM k F hq hF V
  have hfin := hA k F hq hF a hat
  exact hB k F hq hF V a _ ha0 ha1 (fun m y hy hd => hC k F hq hF V a ha0 ha1 hfin m y hy hd)

theorem formPullbackInjCoprimeDegImplication_holds (q : ℕ) : FormPullbackInjCoprimeDegImplication.{u} q := by
  intro hS hP k F E _ _ _ _ _ _ _ _ _ hq hF hE l hl hcop hrank
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hrank ▸ hl)
  exact hP k F E inferInstance (hS F E hq l hl hcop hrank)

end Z
end PadicSections
