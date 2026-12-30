import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.RootBound
set_option autoImplicit false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.brN
open ArtinGalois.Pair ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem tw_clause (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (f : RamanujanSelberg.Form k)
    (hT : ∃ (g : RamanujanSelberg.Form k) (t : ℝ), ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm g ∧ ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum f)
      (fun v m => ArtinGalois.Pair.cuspFormDatum g v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * I) * m))) :
    ∃ (π : (base T).Form) (t : ℝ), ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum f)
      (fun w m => rootD π.out.1 w m * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(t * I) * m)) := by
  obtain ⟨g, t, hg, hA⟩ := hT
  let π : ArtinGalois.PW.Form k := ⟦(⟨g, hg⟩ : NormalizedSphericalForm k)⟧
  have hN : ArtinGalois.Pair.Near π.out.1 g := Quotient.mk_out (s := near (k := k)) (⟨g, hg⟩ : NormalizedSphericalForm k)
  have hR := ae_rootD π.out.1 π.out.2.1
  refine ⟨π, t, ?_⟩
  filter_upwards [hA, hN, hR] with w h1 h2 h3 m hm
  rw [h1 m hm, ← h2 m hm, h3 m hm]
end ArtinGaloisProofs.brN
