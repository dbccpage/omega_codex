import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.StableField
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.RootsFieldCardinality

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] (D : Datum K)

theorem exists_primitiveRoot_mem_constantsRatFuncField [CharP D.Om p] (hl : l.Prime) (hpl : p ≠ l) (e1 : D.Om → RatFuncZModClosure p)
    (hE : IsConstantFieldEmbedding p D e1) (m b : ℕ) (r : ℕ) (hr : r.Prime) (hrQ : r ∣ Qb l D b - 1) :
    ∃ ζ : RatFuncZModClosure p, ζ ∈ constantsRatFuncField p l D e1 m b ∧ IsPrimitiveRoot ζ r := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  have := finite_rootsField p l D hl hpl b
  let _ : Fintype (rootsField D.Om l b) := Fintype.ofFinite _
  have hcard : Fintype.card (rootsField D.Om l b)ˣ = Qb l D b - 1 := by
    rw [Fintype.card_units]; unfold Qb; rw [Nat.card_eq_fintype_card]
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card r (hcard ▸ hrQ)
  have hu' : IsPrimitiveRoot (u : rootsField D.Om l b) r := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hu]; exact IsPrimitiveRoot.orderOf u
  have hz : IsPrimitiveRoot ((u : rootsField D.Om l b) : D.Om) r :=
    IsPrimitiveRoot.coe_submonoidClass_iff.2 hu'
  set z : D.Om := ((u : rootsField D.Om l b) : D.Om)
  have hzF : z ∈ rootsField D.Om l b := (u : rootsField D.Om l b).2
  have hk := HE.rootsField_mem_constants (p := p) (D := D) l hp.out hl hpl b
  have hzk : z ∈ algebraicConstants p D := hk z hzF
  have h1 : (1 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, one_pow _⟩
  refine ⟨e1 z, IntermediateField.subset_adjoin _ _
    ⟨z, ⟨(le_sup_right : rootsField D.Om l b ≤ LevelCompositumField l D m b) hzF, hzk⟩, rfl⟩, ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [← FrobeniusValueDerivation.e1_pow p D e1 hE hzk, hz.pow_eq_one, hE.2.2.1], fun j hj => ?_⟩
  rw [← FrobeniusValueDerivation.e1_pow p D e1 hE hzk, ← hE.2.2.1] at hj
  exact hz.dvd_of_pow_eq_one j (hE.1 (FrobeniusValueDerivation.algebraicConstants_pow_mem p D hzk j) h1 hj)

end G
end PadicSections
