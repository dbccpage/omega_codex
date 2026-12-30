import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumIndependence
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlacesAbove

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical ComplexConjugate NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeMultisetPowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.PrimePowerMeans GeneralLinearForms.EisensteinSums

theorem bind_pow (hrt : NthRootPowerSum) (f i : ℕ) (hi : 0 < i) (a : Multiset ℂ) :
    ((a.bind (Polynomial.nthRoots f)).map (· ^ i)).sum = if f ∣ i then (f : ℂ) * (a.map (· ^ (i / f))).sum else 0 := by
  rw [Multiset.map_bind, Multiset.sum_bind]
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · have : ¬ (0 ∣ i) := fun h => hi.ne' (Nat.eq_zero_of_zero_dvd h)
    simp [this, Polynomial.nthRoots_zero]
  · simp only [hrt f i _ hf hi]
    split_ifs with h
    · rw [Multiset.sum_map_mul_left]
    · simp

theorem main : NthRootPowerSum → St_pi := by
  intro hrt k K _ _ _ _ _ b v i hi
  have hfin : {w : Pl K | w.under (𝓞 k) = v}.Finite :=
    (PlacesAbove₅.finite_over ({v} : Finset (Pl k))).subset fun w hw => by
      simpa using hw
  unfold ind
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [show ∀ m : Multiset ℂ, (m.map (· ^ i)).sum = (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ i))) m from fun _ => rfl, map_sum]
  exact Finset.sum_congr rfl fun w _ => bind_pow hrt _ i hi (b w)

end GeneralLinearForms.Proofs₂.SatakeMultisetPowers
