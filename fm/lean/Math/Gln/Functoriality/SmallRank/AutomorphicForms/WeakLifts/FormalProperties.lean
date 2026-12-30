import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem isobaricSatake_add₅ (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) : satI (A + B) v = satI A v + satI B v := by
  simp [satI, Multiset.add_bind]
theorem eulerPoly_add₈ (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by
  simp [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
theorem isWeakInduction_add {h : k ≤ k'} {A B : Isob k} {A' B' : Isob k'} (ha : IsWeakAutomorphicInduction h A' A) (hb : IsWeakAutomorphicInduction h B' B) :
    IsWeakAutomorphicInduction h (A' + B') (A + B) := by
  filter_upwards [ha, hb] with v ea eb
  rw [isobaricSatake_add₅, eulerPoly_add₈, ea, eb]
  simp only [isobaricSatake_add₅, eulerPoly_add₈, map_mul]
  exact (finprod_mem_mul_distrib (fib_finite h v)).symm
theorem weakBaseChange_add₃ {h : k ≤ k'} {A B : Isob k} {A' B' : Isob k'} (ha : WBC h A A') (hb : WBC h B B') :
    WBC h (A + B) (A' + B') := by
  filter_upwards [ha, hb] with w ea eb
  rw [isobaricSatake_add₅, isobaricSatake_add₅, ea, eb, Multiset.map_add]
theorem weakBaseChange_trans₃ {h : k ≤ k'} {h' : k' ≤ k''} {A : Isob k} {A' : Isob k'} {A'' : Isob k''} (ha : WBC h A A')
    (hb : WBC h' A' A'') : WBC (h.trans h') A A'' := by
  filter_upwards [hb, eventually_placeUnder (h := h') ha] with w e1 e2
  rw [e1, e2, Multiset.map_map, placeUnder_trans₂ h h' w, fd_trans h h' w]
  congr 1; funext a; simp [pow_mul]
end BaseChangeAndInduction
