import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalClassLeadingTerm
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.StrictOperator
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KernelLeadingTerm
noncomputable section
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K L R G G₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G]
  [MulSemiringAction G L] [Group G₀] {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G}

theorem IsLayer.reduces [Algebra ℤ_[p] R] [MulSemiringAction G₀ K] (h : IsLayer X T Y S i σ) (h₀ : IsGalLev G₀ X T) {E : Type} [Field E] [NumberField E]
    [Algebra E K] [Algebra E L] [SMulCommClass G E L] [SMulCommClass G₀ E K] (hi : ∀ x, i (algebraMap E K x) = algebraMap E L x)
    {P χ} {μ : Set (Af E) → R} (base : IsBase Y P χ μ) {f f₀ e e₀} (hf : IsEqFund (N := N) (G := G) Y f) (hf₀ : IsEqFund (N := N) (G := G₀) X f₀)
    (he : (eqSite N R G Y S).IsCocycle (dimX L N - 1) e) (he₀ : (eqSite N R G₀ X T).IsCocycle (dimX K N - 1) e₀)
    (k : IsKerOf P χ μ e) (k₀ : IsKerOf P (χ ^ p) (μ ^ p) e₀) : ∃ (n : ℤ) (a : Eˣ), IsUnit (n : R) ∧ Reduces X T Y S i σ f e f₀ e₀ (n * χ a) := by
  obtain ⟨u, A, H, u0, sa⟩ := h.exists_fundamental_staircase hf hf₀
  obtain ⟨n, a, B, H', un, sb⟩ := h.exists_isKernelStaircase hi base k k₀
  obtain ⟨ε, r⟩ := h.reduces_of_stairs h₀ base.char hf hf₀ he he₀ sa sb
  have uu : IsUnit (u.val : R) := by
    have := (ZMod.val_coe_unit_coprime (Units.mk0 u u0)).cast (R := R)
    rwa [base.char, isCoprime_zero_right] at this
  refine ⟨ε * u.val * n, a, ?_⟩
  simp only [Int.cast_mul, Int.cast_natCast]
  exact ⟨((ε.isUnit.map (Int.castRingHom R)).mul uu).mul un, by rwa [mul_assoc]⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient
