import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.NormCharacters
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open scoped NumberField
open Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ IdeleGroup₃ ev abI adelicDet)
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas.ProductFormulaDeterminant
variable {K : Type} [Field K] [NumberField K]
theorem ideleNorm_congr (x y : IdeleGroup₃ K) (h1 : ∀ w, |(x.1.1 w : ℝ)| = |(y.1.1 w : ℝ)|) (h2 : ∀ w, ‖(x.1.2 w : ℂ)‖ = ‖(y.1.2 w : ℂ)‖)
    (h3 : ∀ v, ‖ev v x.2.val‖ = ‖ev v y.2.val‖) : abI x = abI y := by
  unfold abI; simp only [h1, h2, h3]
theorem ev_det {n : ℕ} (v : Pl K) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :
    ev v (GeneralLinearGroup.det g).val = (cp v g).val.det :=
  (ev v).map_det g.val
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas.ProductFormulaDeterminant
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open ProductFormulaDeterminant
theorem pfg : ProductFormulaGL := by
  intro K _ _ n S e he γ hγ
  rw [← AutomorphicRepresentationsGL.ideleNorm_principal_eq_one (GeneralLinearGroup.det γ), ← AutomorphicRepresentationsGL.adelicDet_rational]
  set g := rationalToAdelicGL₄ K (Fin n) γ
  obtain ⟨h1, h2, h3⟩ := he g
  apply ideleNorm_congr
  · intro w; simp [adelicDet, h1]
  · intro w; simp [adelicDet, h1]
  · intro v
    simp only [adelicDet]
    rw [ev_det, ev_det]
    by_cases hv : v ∈ S
    · rw [Glob.component_awayFrom_eq_one _ hv]
      have := hγ ⟨v, hv⟩
      rw [h3 ⟨v, hv⟩] at this
      simp [this]
    · rw [h2 v hv]
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
