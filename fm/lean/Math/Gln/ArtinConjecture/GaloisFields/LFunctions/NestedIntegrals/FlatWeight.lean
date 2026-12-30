import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.Flattening
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

def eθ {r : ℕ} (s : Finset (Fin r)) : Fin s.card ≃ s := (s.orderIsoOfFin rfl).toEquiv
def θf {r : ℕ} (s : Finset (Fin r)) (θ' : Fin s.card → ℝ) : s → ℝ :=
  MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) (eθ s) θ'

theorem θf_apply {r : ℕ} (s : Finset (Fin r)) (θ' : Fin s.card → ℝ) (j : Fin s.card) :
    θf s θ' (eθ s j) = θ' j := by
  simp [θf, MeasurableEquiv.coe_piCongrLeft]

theorem groupShift_apply_zero {r : ℕ} (s : Finset (Fin r)) (θ : s → ℝ) : gv W i s θ 0 = 0 := by
  simp [gv, blk]

theorem blk_succ {r : ℕ} (s : Finset (Fin r)) (j : Fin s.card) : blk s j.succ = some (eθ s j : Fin r) := by
  unfold blk
  rw [dif_neg (by simp)]
  congr 1

theorem gv_succ_eq_vv {r : ℕ} (s : Finset (Fin r)) (θ' : Fin s.card → ℝ) (j : Fin s.card) :
    gv W i s (θf s θ') j.succ = vv W i (θ' j) := by
  unfold gv
  rw [blk_succ]
  dsimp only
  rw [dif_pos (eθ s j).2]
  rw [show (⟨(eθ s j : Fin r), (eθ s j).2⟩ : s) = eθ s j from rfl, θf_apply]
  rfl

theorem flattened_groups_eq_cons {r : ℕ} (s : Finset (Fin r)) (θ' : Fin s.card → ℝ) (d : Fin (s.card + 1) → KindTuple B)
    (t : (j : Fin (s.card + 1)) → Fin (d j).1 → ℝ) :
    groupsOfFlatConfig (blockSizes d) (gv W i s (θf s θ')) (fun a => pt W i M (κf d a) (tf d t a)) =
      (0, l1 W i M (d 0).2 (t 0)) :: gsD W i M θ' (Fin.tail d) (Fin.tail t) := by
  simp only [groupsOfFlatConfig, List.ofFn_succ, groupShift_apply_zero, gv_succ_eq_vv, κf_apply, flatten_apply_finSigmaFinEquiv, l1, gsD, Fin.tail]

theorem innerPairFactors_eq {n : ℕ} (d : Fin n → KindTuple B) (t : (j : Fin n) → Fin (d j).1 → ℝ) :
    innerPairFactors W (blockSizes d) (fun a => pt W i M (κf d a) (tf d t a)) * ∏ a, wt W c i (pt W i M (κf d a) (tf d t a)) =
      wD W c i M d t := by
  unfold innerPairFactors wD w1
  rw [Finset.prod_mul_distrib]
  congr 1
  · exact prod_diag (m := blockSizes d) (fun p q => pfG W 0 (pt W i M ((d p.1).2 p.2) (t p.1 p.2))
      (pt W i M ((d q.1).2 q.2) (t q.1 q.2)))
  · rw [← (finSigmaFinEquiv (n := blockSizes d)).prod_comp, Fintype.prod_sigma]
    simp only [κf_apply, flatten_apply_finSigmaFinEquiv]

end ArtinGaloisProofs.A6Nest
