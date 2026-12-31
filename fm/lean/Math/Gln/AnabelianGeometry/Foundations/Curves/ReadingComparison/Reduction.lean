import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.UniqueReading
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.DiscPairSums
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem tracesToReadingsSummed_of_comparisonLevel (hCH : ChartEnlargementStatement) (hV : TraceReadingsEqualAtComparison) (hW : ComparisonLevelExists) (hG3 : G3) (hY0 : Y0) (hU0 : U0) : TracesToReadingsSummed := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M k₁ r E _ _ p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 h12 h13
  obtain ⟨T, hTf, hT⟩ := hW l Ω κ F b k τ a ε M k₁ r E p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  refine ⟨T, hTf, fun t h g1 g2 => ?_⟩
  obtain ⟨k₀, hk0, hk⟩ := hT t h g1 g2
  refine ⟨k₀, hk0, fun k' ρ f R _ P E' hk' hla rr S X J hJ => ?_⟩
  obtain ⟨N, k'', ρ'', f'', R'', iR, P'', E'', rr', S'', X', e, i', v', u', pc, Dsc, hCHh, hemb, hH, hLu, hLv⟩ :=
    hk k' ρ f R P E' hk' hla rr S X
  choose Js hJs using fun ι i₀ => (existsUnique_reading_uc E' X hG3 hY0 hU0 i₀ (u ι i₀)).exists
  refine ⟨Js, hJs, fun y₁ z z' hz hz' => ?_⟩
  choose Js' hJs' using fun ι i₀ => (existsUnique_reading_uc E'' X' hG3 hY0 hU0 (e i₀) (u' ι i₀)).exists
  obtain ⟨J', hJ'⟩ := (existsUnique_reading_uc E'' X' hG3 hY0 hU0 i' v').exists
  obtain ⟨_, hG⟩ := hG3 l Ω κ b a ε E'.ok.1 E'.ok.2.1
  obtain ⟨B, iB, aB, -⟩ := (hG k' ρ f R P).2 E'
  obtain ⟨hPf, η, -, hη⟩ := hCH l f rr k' ρ R Ω κ F B P b a ε E' f'' rr' k'' ρ'' R'' P'' E'' {M with t := t, ff := h} N τ
    S S'' X X' hCHh
  obtain ⟨z₂, hz₂⟩ := exists_in_larger_chart X X' hPf hz
  obtain ⟨z₃, hz₃⟩ := exists_in_larger_chart X X' hPf hz'
  have hemb' : ∀ j, ∃ j' ∈ Dsc, ∀ w, ‖b.j w‖ < 1 → ∃ w', ‖b.j w'‖ < 1 ∧ X.Q j w = X'.Q j' w' := fun j => by
    obtain ⟨j', hj', -, hw⟩ := hemb j
    exact ⟨j', hj', hw⟩
  have hrep : ∀ n, ∃ s : Fin (rr' + 1) × Ω →₀ ℤ, (∀ qq ∈ s.support, ‖b.j qq.2‖ < 1 ∧ qq.1 ∈ Dsc) ∧ y₁ n = discClassSum X' s :=
    fun n => comparison_g_rep X X' Dsc hemb' (hz n).fst
  have hEq := hV l Ω κ F b τ a ε M r E p q cc a' i c₀ c pc x y xc yc x' y' m p₀ δ T₀ N k'' ρ'' f'' R'' P'' E'' rr' S'' X' e i'
    v' u' Dsc Js' J' h2 h6 h7 h8 h13 hLu hLv hH hJs' hJ' y₁ z₂ z₃ hz₂ hz₃ hrep
  obtain ⟨-, -, hVe, hVi, -⟩ := hH
  have hL : ∀ ι i₀, η (Js ι i₀ z) = Js' ι i₀ z₂ := fun ι i₀ =>
    hη i₀ (e i₀) (u ι i₀) (u' ι i₀) (x' ι i₀) (y' ι i₀) (Js ι i₀) (Js' ι i₀) (hVe i₀).symm (h12 ι i₀) (hLu ι i₀)
      (hJs ι i₀) (hJs' ι i₀) y₁ z z₂ hz hz₂
  have hR : η (J z') = J' z₃ :=
    hη i i' (v + ct a c) (v' + ct a c) x y J J' hVi.symm h10 hLv ((Uc_add_ct_iff X E' i v c J).mpr hJ)
      ((Uc_add_ct_iff X' E'' i' v' c J').mpr hJ') (a' ∘ y₁) z' z₃ hz' hz₃
  apply η.injective
  calc η ((∑ ι, ∑ i₀, cc ι • Js ι i₀) z) = ∑ ι, ∑ i₀, cc ι • η (Js ι i₀ z) := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    _ = (∑ ι, ∑ i₀, cc ι • Js' ι i₀) z₂ := by
        simp only [hL, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ((l : ℤ) ^ m) • J' z₃ := hEq
    _ = η (((l : ℤ) ^ m) • J z') := by rw [map_zsmul, hR]
end PadicSections.G.LocalCurveModels
