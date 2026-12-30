import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.IteratedIntegralRegularity
import Gln.ArtinConjecture.GaloisFields.LFunctions.Continuation.Symmetries
import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.SourceBound
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def HighRankIntegrand (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (u : ℂ) (gs : List (Grp B)) : ℂ :=
  if c.R < rkG gs then integrand W i (sh a₀ u) (la.map (sh · u)) (lo.map (sh · u)) gs else 0

variable {W c i}

lemma prF {a : B.P → ℂ} {F : Finset B.P} (hF : ∀ p ∉ F, a p = 0) (b : B.P → ℂ) :
    pr a b = ∑ p ∈ F, a p * b (bar p) := by
  unfold pr
  exact tsum_eq_sum fun p hp => by simp [hF p hp]

lemma pairing_add_right_of_finite_support {a : B.P → ℂ} {F : Finset B.P} (hF : ∀ p ∉ F, a p = 0) (b b' : B.P → ℂ) :
    pr a (b + b') = pr a b + pr a b' := by
  rw [prF hF, prF hF, prF hF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [mul_add]

lemma pairing_zero_right_eq_zero (a : B.P → ℂ) : pr a 0 = 0 := by simp [pr]

lemma dataPairing_list_sum {a : B.P → ℂ} {F : Finset B.P} (hF : ∀ p ∉ F, a p = 0) (l : List (B.P → ℂ)) :
    pr a l.sum = (l.map (pr a)).sum := by
  induction l with
  | nil => simp [pairing_zero_right_eq_zero]
  | cons b l ih => simp [List.sum_cons, pairing_add_right_of_finite_support hF, ih]

lemma sh_add (b b' : B.P → ℂ) (α : ℂ) : sh (b + b') α = sh b α + sh b' α := by
  funext p; simp [sh, add_mul]

lemma sh_list_sum (l : List (B.P → ℂ)) (α : ℂ) : sh l.sum α = (l.map (sh · α)).sum := by
  induction l with
  | nil => funext p; simp [sh]
  | cons b l ih => simp [List.sum_cons, sh_add, ih]

lemma pairing_shift_left_eq_shift_right (a b : B.P → ℂ) (u : ℂ) : pr (sh a u) b = pr a (sh b u) := by
  unfold pr sh
  refine tsum_congr fun p => ?_
  rw [ArtinGaloisProofs.A6Symm.norm_conjPlace]; ring

lemma chG_inl_eq_chg (ξ : Ptc B) : chG W (Sum.inl ξ.1, ξ.2) = W.chg ξ := by
  simp [chG, kindPointMembers, TowerWithFamilies.J]

lemma pr_total_eq_sum_groups {a : B.P → ℂ} {F : Finset B.P} (hF : ∀ p ∉ F, a p = 0) (hB : B.toPlaces.HasBoundedNormMultiplicity)
    (gs : List (Grp B)) (u : ℂ) :
    pr a (sh (TotalGroupData W gs) u) = (gs.map fun g => (g.2.map fun ξ => pr a (sh (W.chg ξ) (g.1 + u))).sum).sum := by
  unfold TotalGroupData
  rw [sh_list_sum, dataPairing_list_sum hF, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply]
  rw [ArtinGaloisProofs.IdlePieceBound.sh_sh hB, TowerWithFamilies.J, sh_list_sum, dataPairing_list_sum hF, List.map_map, List.map_map]
  rfl

lemma dataPairing_shift_configurationSum {a : B.P → ℂ} {F : Finset B.P} (hF : ∀ p ∉ F, a p = 0) (cf : List (Ptc B)) (u : ℂ) :
    pr a (sh (W.J cf) u) = (cf.map fun ξ => pr a (sh (W.chg ξ) u)).sum := by
  rw [TowerWithFamilies.J, sh_list_sum, dataPairing_list_sum hF, List.map_map, List.map_map]; rfl

lemma D_TotalGroupData {a : B.P → ℂ} {F : Finset B.P} (hF : ∀ p ∉ F, a p = 0) (hB : B.toPlaces.HasBoundedNormMultiplicity)
    (gs : List (Grp B)) (u : ℂ) :
    D (sh a u) (TotalGroupData W gs) =
      (gs.map fun g => (g.2.map fun ξ => src W a (g.1 + u) (Sum.inl ξ.1, ξ.2)).prod).prod := by
  unfold D
  rw [pairing_shift_left_eq_shift_right, pr_total_eq_sum_groups hF hB, exp_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply]
  rw [exp_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun ξ _ => ?_
  simp only [Function.comp_apply, src, D, chG_inl_eq_chg, pairing_shift_left_eq_shift_right]

end ArtinGaloisProofs.A6High
