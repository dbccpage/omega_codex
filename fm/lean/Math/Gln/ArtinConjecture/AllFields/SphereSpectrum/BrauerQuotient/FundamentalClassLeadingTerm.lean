import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.GoodLattices
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.SmithExactness
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.LowDegreeExactness
noncomputable section
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K L R G G₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G]
  [MulSemiringAction G L] [Group G₀] {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G}

theorem IsLayer.exists_fundamental_staircase [MulSemiringAction G₀ K] (h : IsLayer X T Y S i σ) {f f₀} (hf : IsEqFund (N := N) (G := G) Y f)
    (hf₀ : IsEqFund (N := N) (G := G₀) X f₀) : ∃ u A H, u ≠ 0 ∧ IsFundamentalStaircase Y i σ f f₀ u A H :=
  F.exists_stair h (F.smith (i := i) (by rw [Subgroup.zpowers_inv]; exact h.fixed) ((orderOf_inv σ).trans h.order)) (have := X.totallyComplex; F.low p N K)
    (have := Y.totallyComplex; F.low p N L) hf hf₀

end ArtinAllFields.SphereSpectrum.BrauerQuotient
