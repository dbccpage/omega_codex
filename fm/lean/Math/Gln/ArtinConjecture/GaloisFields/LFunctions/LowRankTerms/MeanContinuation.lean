import Gln.ArtinConjecture.GaloisFields.LFunctions.LowRankTerms.MeanBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowRankBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

theorem J_ofFn {B : Base} (W : TowerWithFamilies B) {m : ℕ} (π : Fin m → B.Form) (s : Fin m → ℂ) :
    W.J (List.ofFn fun a => (π a, s a)) =
      ∑ a, sh (W.dat (B.star (π a))) (-s a) - ∑ a, sh (W.dat (π a)) (s a) := by
  simp only [TowerWithFamilies.J, List.map_ofFn, List.sum_ofFn, Function.comp_def, TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp,
    Finset.sum_sub_distrib]

theorem mean_eq_continuedMean {B : Base} (W : TowerWithFamilies B) (ϑ : ℝ) (i : W.Fam) (f : W.K → ℂ) {m : ℕ}
    (π : Fin m → B.Form) (s : Fin m → ℂ) (h : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G)
    (hs : ∀ a, |(s a).re| < ϑ / 8) :
    W.placewiseMean i f (W.J (List.ofFn fun a => (π a, s a))) = ContinuedMean W ϑ i f π s := by
  have hreg : Reg ϑ 0 (s, -s) := by
    refine ⟨fun a => by simpa using hs a, fun a => ?_⟩
    have := (abs_lt.1 (hs a)).2
    simp only [Pi.neg_apply, neg_re, neg_zero, zero_sub]
    linarith
  rw [ContinuedMean, dif_pos h, (h.choose_spec.2 (s, -s) hreg), J_ofFn]
  simp only [Pi.neg_apply]

end ArtinGaloisProofs.LowRankBound
