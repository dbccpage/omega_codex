import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.ValueStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ReductionOnIntegers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem valueAtCentre_lt {F L : Type} [Field F] [Field L] (φ : F →+* L) {V : ValuationSubring F} {V' : ValuationSubring L}
    (h : V'.comap φ = V) {g : F} (hg : V.valuation g < 1) : V'.valuation (φ g) < 1 := by
  by_cases hg0 : g = 0
  · simp [hg0]
  have hgV : g ∈ V := (V.valuation_le_one_iff g).1 hg.le
  have hgV' : φ g ∈ V' := by rw [← h] at hgV; exact hgV
  have h1 : V'.valuation (φ g) ≤ 1 := (V'.valuation_le_one_iff _).2 hgV'
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hinv : (φ g)⁻¹ ∈ V' := (V'.valuation_le_one_iff _).1 (by rw [map_inv₀, heq, inv_one])
  have hinv' : g⁻¹ ∈ V := by rw [← h]; show φ g⁻¹ ∈ V'; rw [map_inv₀]; exact hinv
  have h2 : V.valuation g⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 hinv'
  rw [map_inv₀] at h2
  have hpos : 0 < V.valuation g := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hg0
  exact absurd hg (not_lt.2 ((inv_le_one₀ hpos).1 h2))

theorem value_at_centre_holds : ValueAtCentre := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd h1 j Wp hW x hx
  have hVb : ∀ n, ‖S.C.co (X.ex x) j n‖ ≤ 1 := fun n => ((X.xp.2.2 x).2.2.2 j).1.1 hx.1 n
  obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
  obtain ⟨c, hc⟩ := residueSeriesEmbedding_int b k' (hk' j 0) (hVb 0)
  have hv : Val (X.w j).2 (M.red (X.w j).1 x) (b.r c) :=
    (((X.xp.2.2 x).2.2.2 j).2.2 hx.1 c).2 ⟨by rw [hc, sub_self, norm_zero]; exact zero_lt_one, hx.2⟩
  rw [← hc, h1]
  show Wp.1.valuation _ < 1
  have e : algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 x) - algebraMap B (L (X.w j).1) (algebraMap κ B (b.r c)) =
      algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 x - algebraMap κ (M.Fb (X.w j).1) (b.r c)) := by
    rw [map_sub, (hX (X.w j).1).2.2.2.2.2.2.2.2]
  rw [e]
  exact valueAtCentre_lt (algebraMap (M.Fb (X.w j).1) (L (X.w j).1)) hW hv
end PadicSections.G.LocalCurveModels
