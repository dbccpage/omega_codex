import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.AlmostAllPlaces

open NumberField Filter RamanujanSelberg
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (polynomial)

theorem s_adic (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : St_adic K ℓ := by
  rintro d a α ⟨E, hE, h⟩ H
  have h1 : ∀ᶠ v in cofinite, ∃ P : Polynomial E, P.map E.subtype = polynomial α a v := h.mono fun v hv => by
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, hv.1 i⟩, rfl⟩
  obtain ⟨P, hP⟩ := h1.choice
  refine ⟨E, P, hE, hP, fun μ => ?_⟩
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  obtain ⟨τ, hτ⟩ := GaussianFoundations.SlidingFunctions.Relations.exists_automorphism ((j : PadicAlgCl ℓ →+* ℂ).comp μ)
  obtain ⟨r, hr⟩ := H (j.trans τ.symm)
  refine ⟨r, (hP.and hr).mono fun v hv => ?_⟩
  have e : ((j.trans τ.symm).symm : ℂ →+* PadicAlgCl ℓ).comp E.subtype = μ := by
    ext x
    simp [hτ]
  have := hv.2
  rwa [← polynomial_eq, ← hv.1, Polynomial.map_map, e] at this

end GeneralLinearForms.Reciprocity
