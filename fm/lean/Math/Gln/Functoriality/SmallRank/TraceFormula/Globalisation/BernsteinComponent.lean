import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.LatticeTestFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.ClassForm
open NumberField Filter MeasureTheory
open scoped Classical
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SimpleTraceFormula
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
theorem globalisation_bernstein_component : AdelicGroupProperties → SmoothedCuspFormsBounded₂ → CuspidalModelComparison → SupercuspidalCoefficients → SupercuspidalGlobalisation₂ := by
  intro soft smt brg sco k _ N u w b a uw cb db ca da
  obtain ⟨m, σ, sc, rfl⟩ := cb
  obtain rfl : m = N := by rw [← db, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card sc.2.1, Fintype.card_fin]
  have hn := sc.1
  have sf := soft k m
  have lv := sf.hasCompactOpenSubgroupBasis_local
  have l1 : LG (GLv (Fin m) (ptV k w).v) := lv w
  have uV : IsTwoSidedHaarMeasure (SymplecticTransfer.localHaarGL m (ptV k w).v) := sf.localHaarTwoSided w (SymplecticTransfer.localHaarGL m w) inferInstance
  obtain ⟨μ, uμ⟩ : ∃ μ : Measure (GLv (Fin m) u), IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.localHaarTwoSided u _ inferInstance⟩
  obtain ⟨h, lh, h1, hs⟩ : ∃ h : GLv (Fin m) w → ℂ, IsLocallyConstantCompactSupport₂ h ∧ h 1 = 1 ∧ ∀ ρ : Rp (GLv (Fin m) w), ρ.Good →
      opR (SymplecticTransfer.localHaarGL m w) ρ h ≠ 0 → ∃ z R, supp (cl (x := ptV k w) ρ) = tw (nu _ z) a ::ₘ R ∧ PS R :=
    Gb.loc_h (x := ptV k w) (N := m) a ca da
  have S := (sco k u m μ hn).2 σ sc
  obtain ⟨l, y, sm, ly⟩ := S.2.1
  obtain ⟨e, -, H⟩ := S.2.2.2.2
  obtain ⟨L1, C1, -, -, -, H1⟩ := H l y sm
  let f : ∀ v : Pl k, GLv (Fin m) v → ℂ := Function.update (Function.update (fun _ _ => 0) w h) u (fW σ l y)
  have fu : f u = fW σ l y := Function.update_self ..
  have fw : f w = h := by
    simp only [f]
    rw [Function.update_of_ne uw.symm, Function.update_self]
  have one : fW σ l y 1 = 1 := by
    have : (1 : GLv (Fin m) u) ∈ GLUniformizerDomain u m := (SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff hn).2 (by
      rw [show SupercuspidalOrbitalVanishing.vd (1 : GLv (Fin m) u) = 0 from SupercuspidalOrbitalVanishing.detValuation_eq_iff.2 (by simp)]
      exact ⟨le_rfl, by exact_mod_cast hn⟩)
    simp only [fW, inv_one, map_one]
    exact (if_pos this).trans ly
  have mS : ∀ v ∈ ({u, w} : Finset (Pl k)), v = u ∨ v = w := fun v hv => by simpa using hv
  obtain ⟨π, un, sp, lo⟩ := Gb.globalisation_with_test_functions soft smt brg k m {u, w} f hn
    (fun v hv => by rcases mS v hv with rfl | rfl <;> simp only [fu, fw] <;> assumption)
    (fun v hv => by rcases mS v hv with rfl | rfl <;> simp only [fu, fw] <;> assumption)
    (v₀ := u) (by simp) (by rw [fu]; exact C1)
  obtain ⟨gu, ou⟩ := lo u (by simp)
  obtain ⟨gw, ow⟩ := lo w (by simp)
  refine ⟨π, un, ?_, fun v a b => sp v (by simp [a, b]), ?_⟩
  · have := ou μ inferInstance
    rw [fu] at this
    obtain ⟨χ, hχ, iso⟩ := (H1 _ gu this).1
    obtain ⟨z, rfl⟩ := Glob.unr_nu (ptV k u) χ hχ
    refine ⟨z, ?_⟩
    show cl (x := ptV k u) (π.loc u) = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z) (cl σ)
    rw [BaseChangeAndInduction.tw_cl]
    exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso iso
  · have := ow (SymplecticTransfer.localHaarGL m w) inferInstance
    rw [fw] at this
    exact hs _ gw this
end AutomorphicTensorProduct
