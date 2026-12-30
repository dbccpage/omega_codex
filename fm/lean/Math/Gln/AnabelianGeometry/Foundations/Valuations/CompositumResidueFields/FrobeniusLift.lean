import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.SplittingField

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem residuePowFixedOfGenerated_proof : ResiduePowFixedOfGenerated := by
  intro M _ p hp _ L v e N he hN hgen hcard hL u hu
  have hF : Fact p.Prime := ⟨hp⟩
  have heN : e * N ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hq : p ∣ p ^ (e * N) := dvd_pow_self p heN
  have hq1 : 1 < p ^ (e * N) := Nat.one_lt_pow heN hp.one_lt
  have hs := isSplittingField_X_pow_sub_X_of_card M p L (p ^ (e * N)) hq hq1 hgen hcard
  have : FiniteDimensional L M := IsSplittingField.finiteDimensional M (X ^ (p ^ (e * N)) - X : L[X])
  have hsep : (X ^ (p ^ (e * N)) - X : L[X]).Separable := by
    rw [← separable_map (algebraMap L M)]
    simpa [Polynomial.map_sub, Polynomial.map_pow] using
      (galois_poly_separable p (p ^ (e * N)) hq : (X ^ (p ^ (e * N)) - X : M[X]).Separable)
  have : IsGalois L M := IsGalois.of_separable_splitting_field hsep
  refine residueFieldPowFixed_holds M (M ≃ₐ[L] M) p hp v e N he hN ?_ ?_ u hu
  · intro x hx hfix
    have hr : x ∈ Set.range (algebraMap L M) :=
      (IsGalois.mem_range_algebraMap_iff_fixed x).2 (fun f => by
        have := hfix f
        rwa [AlgEquiv.smul_def] at this)
    obtain ⟨l, rfl⟩ := hr
    exact hL _ l.2 hx
  · intro g hg x
    rw [AlgEquiv.smul_def]
    have hle : Subfield.closure ((L : Set M) ∪ {c | c ^ (p ^ (e * N)) = c}) ≤
        RingHom.eqLocusField (g : M →+* M) (RingHom.id M) := by
      rw [Subfield.closure_le]
      rintro y (hy | hy)
      · exact g.commutes ⟨y, hy⟩
      · have := hg y hy
        rw [AlgEquiv.smul_def] at this
        exact this
    exact hle (hgen x)

end KummerReductionSourceData
end G
end PadicSections
