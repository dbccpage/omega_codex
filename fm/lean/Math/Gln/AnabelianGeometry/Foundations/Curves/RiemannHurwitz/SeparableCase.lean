import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.Part01
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.DegreeMonotone
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.HalfCanonicalDivisor
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.EffectiveDegreeZero

namespace PadicSections.G.Mv.SeparableRiemannHurwitzBound

open PadicSections.B PadicSections.O PadicSections.V

theorem sep (k F E : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (hF : IsFunField k F) (hE : IsFunField k E) (g g' : ℕ)
    (hg : IsGenus k F g) (hg' : IsGenus k E g') :
    (Module.finrank F E : ℤ) * (2 * (g : ℤ) - 2) ≤ 2 * (g' : ℤ) - 2 := by
  obtain ⟨-, hRam⟩ := PadicSections.G.fundamentalIdentityRamification_holds k F E hF inferInstance inferInstance
  choose S e hS he hsum using hRam
  have hram : ∀ W : HPlace k E, LiesOverWithRamificationIndex W (PlaceBelow₂.bl (F := F) W) (e (PlaceBelow₂.bl W) W) :=
    fun W => (he _ W ((hS _ W).2 (PlaceBelow₂.place_over_bl W))).2
  obtain ⟨K, ω, hω0, hK, hdegK, -⟩ := riemannRoch_form_divisor k F hF g hg
  have hKf : FormIn (-K) ω := (hK (-K)).2 le_rfl
  have hloc := ValuationMapLocal.loc hF hE S e hS hram ω K hKf
  obtain ⟨K', ω', hω'0, hK', hdegK', -⟩ := riemannRoch_form_divisor k E hE g' hg'
  have hne := DivisorDegreeMonotone.map_ne_zero (E := E) ω hω0
  obtain ⟨-, -, hdivE, -, -, h1E, hΩE⟩ := CBaseT_base k E hE
  obtain ⟨-, -, -, -, -, h1F, -⟩ := CBaseT_base k F hF
  obtain ⟨f, hf⟩ := (finrank_eq_one_iff_of_nonzero' _ hω'0).1 hΩE (KaehlerDifferential.map k k F E ω)
  have hf0 : f ≠ 0 := by
    rintro rfl; rw [zero_smul] at hf; exact hne hf.symm
  obtain ⟨Df, hDf⟩ := hdivE f hf0
  have h2 : FormIn (-(DivisorPullbackDegree.pb S e K) + Df) ω' :=
    (PadicSections.G.formIn_smul_iff hf0 hDf ω').1 (by rw [hf]; exact hloc)
  have hle : -K' ≤ -(DivisorPullbackDegree.pb S e K) + Df := (hK' _).1 h2
  have hle2 : DivisorPullbackDegree.pb S e K ≤ K' + Df := by
    intro W
    have := hle W
    simp only [Finsupp.neg_apply, Finsupp.add_apply] at this ⊢
    omega
  have hd := DivisorDegreeMonotone.deg_mono h1E hle2
  rw [DivisorDegreeMonotone.deg_add, PadicSections.G.ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ k E hE Df ⟨f, hf0, hDf⟩, hdegK',
    DivisorPullbackDegree.deg_pb_eq_mul_deg S e h1E h1F (Module.finrank F E) hsum K, hdegK] at hd
  linarith

end PadicSections.G.Mv.SeparableRiemannHurwitzBound
