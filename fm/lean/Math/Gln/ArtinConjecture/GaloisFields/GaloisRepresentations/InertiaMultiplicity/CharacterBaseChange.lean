import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.DualCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.MackeyDecomposition
set_option autoImplicit false
open scoped Classical Pointwise
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {r : LocalCorrespondence.Rec}

theorem resIso {φ c : Fam F} {θ : Fam K} (h : IsLocallyIsomorphicFamily φ c) (hr : Res φ θ) : Res c θ := by
  obtain ⟨n, fi, re, co, a, b, d⟩ := φ
  obtain ⟨m, fi', re', co', a', b', d'⟩ := c
  obtain ⟨n', fi'', re'', co'', a'', b'', d''⟩ := θ
  obtain ⟨⟨hre, hco⟩, h1, h2⟩ := h
  obtain ⟨h3, h4, h5, h6, h7⟩ := hr
  dsimp only at h1 h2 h3 h4 h5 h6 h7 hre hco
  subst h1 h3 hre hco
  refine ⟨rfl, fun w e ho => ?_, h5, h6, h7⟩
  obtain ⟨X, hN, hX⟩ := h4 w e ho
  obtain ⟨Y, hYN, hY⟩ := h2 (w.under (𝓞 F))
  refine ⟨X * Y⁻¹, ?_, fun w' w₀ hi => ?_⟩
  · have : Y⁻¹.val * (fi' (w.under (𝓞 F))).N = (fi (w.under (𝓞 F))).N * Y⁻¹.val := by
      have h := congrArg (fun A => Y⁻¹.val * A * Y⁻¹.val) hYN
      simpa [mul_assoc] using h
    rw [Units.val_mul, ← mul_assoc, hN, mul_assoc, ← this, ← mul_assoc]
  · have : Y⁻¹.val * (fi' (w.under (𝓞 F))).ρ w₀ = (fi (w.under (𝓞 F))).ρ w₀ * Y⁻¹.val := by
      have h := congrArg (fun A => Y⁻¹.val * A * Y⁻¹.val) (hY w₀)
      simpa [mul_assoc] using h
    rw [Units.val_mul, ← mul_assoc, hX w' w₀ hi, mul_assoc, ← this, ← mul_assoc]

variable (hm : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (ho : Ops) (hL : ∃ a ε, LocalCorrespondence.IsLocalLanglandsData a ε r)
include hm hB ho hL

theorem exists_baseChange_character {χ : RamanujanSelberg.Form F} (hχ : Sph χ.φ) (hn : χ.n = 1) {c : Fam F} {cE : Fam K} (hc : OfForm r χ c) (hr : Res c cE) :
    ∃ g : RamanujanSelberg.Form K, Sph g.φ ∧ g.n = 1 ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (res K (cuspFormDatum χ)) ∧ OfForm r g cE := by
  obtain ⟨g, hwb, hex⟩ := hm.norm F K χ hn hχ
  obtain ⟨a, ε, hl⟩ := hL
  obtain ⟨φ, θ, hφ, hθ, hθ'⟩ := hex a ε r hl
  obtain ⟨-, h2, -, h4⟩ := hB.dict F K
  have hS := h4 χ _ hwb
  have hg : Sph g.φ := hS.2 (0 : Fin 1)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ho.1 a ε r hl F K
  have hiso : IsLocallyIsomorphicFamily φ c := by
    obtain ⟨h1, h2, h3⟩ := (((hm.comp a ε r hl F) (ArtinGalois.Par.single χ) fun _ => hχ).2 φ ((e6 χ φ).2 hφ)).2.2.2 c ((e6 χ c).2 hc)
    exact ⟨h1, h2, h3⟩
  have hθc : IsLocallyIsomorphicFamily θ cE := (e5 c θ cE (resIso hiso hθ)).1 hr
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ho.1 a ε r hl K K
  have hoE : OfForm r g cE := (f6 g cE).1 (((f3 θ cE θ θ).2.2 hθc).2.2.2 _ hθ')
  have hEn := (formDat hm ho ⟨a, ε, hl⟩ hg hoE).1
  refine ⟨g, hg, ?_, ?_, hoE⟩
  · rw [hEn, ← (famRes hr).1, ← (formDat hm ho ⟨a, ε, hl⟩ hχ hc).1, hn]
  · have e : isobaricSumDatum (ArtinGalois.Par.single g) = cuspFormDatum g := by
      funext v m
      show ∑ i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum g v m = _
      simp
    exact e ▸ (h2 χ _ hχ hS).1 hwb

end ArtinGaloisProofs.e_e53
