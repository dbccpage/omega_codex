import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist
open Filter
open scoped Classical
noncomputable section
namespace SimpleTraceFormula.Glob
open AutomorphicComparison (Rp GLv)
theorem unr_nu (x : WeilDeligneTheory.Pt) (χ : BaseChangeAndInduction.Chr x) (h : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → χ u = 1) : ∃ z, χ = BaseChangeAndInduction.nu x z := by
  obtain ⟨p, hp⟩ := WeilDeligneTheory.E.F.ex_pi x.v
  have q1 : 1 < x.q := (WeilDeligneTheory.weil.phi x).2.2.1
  have q0 : (x.q : ℂ) ≠ 0 := by exact_mod_cast (by omega : x.q ≠ 0)
  have lq : Complex.log (x.q : ℂ) ≠ 0 := by
    rw [← Complex.natCast_log]
    exact Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast q1)).ne'
  let s : ℂ := -(Complex.log (χ p : ℂ)) / Complex.log (x.q : ℂ)
  have e : (x.q : ℂ) ^ (-s) = χ p := by
    have : Complex.log (x.q : ℂ) * -s = Complex.log (χ p : ℂ) := by
      simp only [s]; field_simp
    rw [Complex.cpow_def_of_ne_zero q0, this, Complex.exp_log (Units.ne_zero _)]
  refine ⟨s, MonoidHom.ext fun a => Units.ext ?_⟩
  have u : χ ((p ^ WeilDeligneTheory.E.F.od a)⁻¹ * a) = 1 := h _ (WeilDeligneTheory.E.F.mem_localUnits_iff_valued.1 (WeilDeligneTheory.E.F.mem_localUnits_iff_ord.2 (by
    rw [WeilDeligneTheory.E.F.ord_units_mul₂, ← zpow_neg, WeilDeligneTheory.E.F.ord_units_zpow, hp]; simp)))
  have ca : χ a = χ p ^ WeilDeligneTheory.E.F.od a := by
    have := map_mul χ (p ^ WeilDeligneTheory.E.F.od a) ((p ^ WeilDeligneTheory.E.F.od a)⁻¹ * a)
    rw [mul_inv_cancel_left, u, mul_one, map_zpow] at this
    exact this
  rw [ca, show (BaseChangeAndInduction.nu x s a : ℂ) = _ from WeilDeligneTheory.E.coe_normQuasicharacter s a, show -(WeilDeligneTheory.E.F.od a : ℂ) * s = (WeilDeligneTheory.E.F.od a : ℂ) * (-s) by ring,
    Complex.cpow_int_mul, e]
  simp
end SimpleTraceFormula.Glob
namespace SimpleTraceFormula
open AutomorphicComparison (Rp GLv)
theorem supercuspidalGlobalisation_of_globalises : SupercuspidalGlobalises → BaseChangeAndInduction.SupercuspidalGlobalisation := by
  intro g k _ _ v a ha
  obtain ⟨m, σ, sc, rfl⟩ := ha
  let ρ : ∀ w : AutomorphicTensorProduct.Pl k, Rp (GLv (Fin m) w) := Function.update (fun w => Classical.arbitrary _) v σ
  have ρv : ρ v = σ := Function.update_self ..
  have hm : 0 < m := sc.1
  obtain ⟨π, tr, un, ut, -⟩ := g k m 1 {v} ρ hm one_pos ⟨v, by simp⟩ (fun w hw => by
    rw [Finset.mem_singleton] at hw; subst hw; rw [ρv]; exact sc)
  obtain ⟨χ, hχ, iso⟩ := ut v (by simp)
  rw [ρv] at iso
  obtain ⟨z, rfl⟩ := Glob.unr_nu (WeilDeligneTheory.ptV k v) χ hχ
  refine ⟨⟨⟨m, π⟩, hm⟩, z, un, ?_⟩
  show LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k v) (π.loc v) = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z) (LocalHarmonicAnalysis.LinkedSegments.cl σ)
  rw [BaseChangeAndInduction.tw_cl]
  exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso iso
end SimpleTraceFormula
