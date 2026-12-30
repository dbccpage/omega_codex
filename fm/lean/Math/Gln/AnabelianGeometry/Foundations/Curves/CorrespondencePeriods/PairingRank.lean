import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PairingRankStatement
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PeriodRankBound
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.ResidueFormula
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def ThetaLogFunctional {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) (S : Sv P r) (j : CoverHom E S) : S.Z →ₗ[ℚ_[l]] ℂ_[l] where
  toFun z := P.θ (E.V.lg (0, 0) (j z))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [((E.V.pe (0, 0)).1 (j x)).2.1 c, map_mul, (P.cs _).1, Algebra.smul_def]
    rfl

theorem pairing_rank_of_hypotheses (hC3 : C3) (hG3 : G3) (hG4 : G4) (hBd : Bd) (hO1 : O1) (hO4 : O4) (hD2 : D2) : PeriodPairingRankBound := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X F' _ _ M' τ' X' s s' V g n gV j J J' h1 h2 h3 h4 hs' hV hfd hfr hgV hj hli
    hJ hJs ζ s'' hZt hex hs'' hζ ω hω hωl
  have := hfd
  obtain ⟨w, hPe, hLi, hwj, hrk⟩ := exists_lg_family_le_finrank_span_theta hC3 hG3 hG4 hBd E S V g gV j hfr hgV (fun i σ hσ => (hj i).2 σ hσ) hli
  choose x' hx' using fun i => exists_residue_formula hO1 hO4 hD2 E S X s s' s'' ζ (j i) hs' hs'' (hj i).1 hζ ω hω
    (fun z hz x => (hωl z z hz hz).2.2 x)
  refine ⟨4 * g, x', fun i => ThetaLogFunctional E S (j i), w, hPe, hLi, fun i u hu => ?_, ?_⟩
  · rw [hx' i u hu, map_sub]; rfl
  · have hfin := FiniteDimensional.span_of_finite ℂ_[l] (Set.finite_range (fun i (v : V) => ThetaLogFunctional E S (j i) v.1))
    refine hrk.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    obtain ⟨i', hi'⟩ := hwj i
    exact ⟨i', funext fun v => by show ThetaLogFunctional E S (j i') v.1 = P.θ (w i v); rw [hi' v]; rfl⟩

end PadicSections.G.LocalCurveModels
