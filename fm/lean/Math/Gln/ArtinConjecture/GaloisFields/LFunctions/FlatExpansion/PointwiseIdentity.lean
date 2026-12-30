import Gln.ArtinConjecture.GaloisFields.LFunctions.FlatExpansion.BlockSums
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FlatConfigurationPoint
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly

theorem alv_canon_eq_gv {B : Base} (W : TowerWithFamilies B) (i : W.Fam) {r : ℕ} (s : Finset (Fin r)) (ms : Fin (s.card + 1) → ℕ)
    (θ : s → ℝ) (a : Fin (∑ j, ms j)) :
    alv W i s (canon s ms) θ a = gv W i s θ (finSigmaFinEquiv.symm a).1 := rfl

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam) {k : ℕ} (ms : Fin k → ℕ) (β : Fin k → ℂ)
  (ξ : Fin (∑ j, ms j) → KindPoint B)

theorem totalGroupData_groupsOfFlatConfig : TotalGroupData W (groupsOfFlatConfig ms β ξ) = ∑ a, sh (chG W (ξ a)) (β (finSigmaFinEquiv.symm a).1) := by
  rw [TotalGroupData, groupsOfFlatConfig, List.map_ofFn, List.sum_ofFn, sum_blocks ms]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, J_flat, sh_sum, Equiv.symm_apply_apply]

theorem prod_gammaS_groupsOfFlatConfig (o : W.Ω i) :
    ((groupsOfFlatConfig ms β ξ).map fun g => W.Γs i g.1 g.2 o).prod =
      ∏ a, W.Γs i (β (finSigmaFinEquiv.symm a).1) (kindPointMembers (ξ a)) o := by
  rw [groupsOfFlatConfig, List.map_ofFn, List.prod_ofFn, prod_blocks ms]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, gammaS_flatMap_mems, Equiv.symm_apply_apply]

theorem cross_groupsOfFlatConfig : cross W (groupsOfFlatConfig ms β ξ) = ∏ a, ∏ b,
    if a < b ∧ (finSigmaFinEquiv.symm a).1 ≠ (finSigmaFinEquiv.symm b).1 then
      pfG W (β (finSigmaFinEquiv.symm a).1 + β (finSigmaFinEquiv.symm b).1) (ξ a) (ξ b) else 1 := by
  rw [groupsOfFlatConfig, cross_ofFn, prod_blocks ms]
  simp only [prod_blocks ms, Equiv.symm_apply_apply, lt_and_ne_iff ms, grp_pair]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j' _ => ?_
  split_ifs
  · rfl
  · simp

end ArtinGaloisProofs.FlatConfigurationPoint

namespace ArtinGalois.NestingAssembly
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGaloisProofs.FlatConfigurationPoint

theorem pointR_holds : ArtinGalois.NestingAssembly.PointR := by
  unfold ArtinGalois.NestingAssembly.PointR
  intro B c W _ i n r a₀ med lg hnm hfin s ms θ ξ
  obtain ⟨F, hF⟩ := hfin
  dsimp only
  simp only [alv_canon_eq_gv]
  have hJ := totalGroupData_groupsOfFlatConfig W ms (gv W i s θ) ξ
  have hc : cross W (groupsOfFlatConfig ms (gv W i s θ) ξ) = ∏ a, ∏ b,
      if a < b ∧ canon s ms a ≠ canon s ms b then
        pfG W (gv W i s θ (finSigmaFinEquiv.symm a).1 + gv W i s θ (finSigmaFinEquiv.symm b).1) (ξ a) (ξ b)
      else 1 := by
    rw [cross_groupsOfFlatConfig]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    exact not_congr ⟨fun h => by unfold canon; rw [h], fun h => blk_inj s h⟩
  have hD : D a₀ (TotalGroupData W (groupsOfFlatConfig ms (gv W i s θ) ξ)) =
      ∏ a, src W a₀ (gv W i s θ (finSigmaFinEquiv.symm a).1) (ξ a) := by
    rw [hJ, D, pr_sum_right₂ a₀ F (fun p hp => (hF p hp).1), Complex.exp_sum]
    simp only [src, D, pr_sh_comm hnm]
  have hlo : ((List.ofFn med ++ ((sᶜ).sort).map lg).map fun a => pr a (TotalGroupData W (groupsOfFlatConfig ms (gv W i s θ) ξ))).prod =
      (∏ k, ∑ a, pr (med k) (sh (chG W (ξ a)) (gv W i s θ (finSigmaFinEquiv.symm a).1))) *
      ∏ l ∈ sᶜ, ∑ a, pr (lg l) (sh (chG W (ξ a)) (gv W i s θ (finSigmaFinEquiv.symm a).1)) := by
    rw [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn, List.map_map, hJ,
      ((sᶜ.sort_perm_toList (· ≤ ·)).map _).prod_eq, Finset.prod_map_toList]
    simp only [Function.comp_apply]
    congr 1
    · exact Finset.prod_congr rfl fun k _ => pr_sum_right₂ _ F (fun p hp => (hF p hp).2.1 k) _
    · exact Finset.prod_congr rfl fun l _ => pr_sum_right₂ _ F (fun p hp => (hF p hp).2.2 l) _
  have hla : ((((s.sort).map lg).zip (groupsOfFlatConfig ms (gv W i s θ) ξ).tail).map fun x => pr x.1 (W.J x.2.2)).prod =
      ∏ l ∈ s, ∑ a, if canon s ms a = some l then pr (lg l) (chG W (ξ a)) else 0 := by
    rw [← Finset.prod_map_toList s, ← ((s.sort_perm_toList (· ≤ ·)).map _).prod_eq]
    congr 1
    refine List.ext_getElem (by simp [groupsOfFlatConfig, Finset.length_sort]) fun t h₁ h₂ => ?_
    have ht : t < s.card := by simpa [Finset.length_sort] using h₂
    simp only [List.getElem_map, List.getElem_zip, List.getElem_tail, groupsOfFlatConfig, List.getElem_ofFn]
    have hb : blk s ⟨t + 1, by omega⟩ = some ((s.sort)[t]'(by simpa using ht)) := by
      simp [blk]
    rw [J_flat, pr_sum_right₂ _ F (fun p hp => (hF p hp).2.2 _), sum_blocks ms]
    simp only [canon, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single (⟨t + 1, by omega⟩ : Fin (s.card + 1))
      (fun j _ hj => Finset.sum_eq_zero fun b _ => if_neg fun h => hj (blk_inj s (h.trans hb.symm)))
      (by simp)]
    exact Finset.sum_congr rfl fun b _ => (if_pos hb).symm
  have hl : (∏ l, ∑ a, if l ∈ s then (if canon s ms a = some l then pr (lg l) (chG W (ξ a)) else 0)
        else pr (lg l) (sh (chG W (ξ a)) (gv W i s θ (finSigmaFinEquiv.symm a).1))) =
      (∏ l ∈ s, ∑ a, if canon s ms a = some l then pr (lg l) (chG W (ξ a)) else 0) *
      ∏ l ∈ sᶜ, ∑ a, pr (lg l) (sh (chG W (ξ a)) (gv W i s θ (finSigmaFinEquiv.symm a).1)) := by
    rw [← Finset.prod_mul_prod_compl s]
    congr 1
    · exact Finset.prod_congr rfl fun l hl => by simp only [if_pos hl]
    · refine Finset.prod_congr rfl fun l hl => ?_
      simp only [if_neg (Finset.mem_compl.1 hl)]
  rw [integrand, hc, hD, hla, hlo, hJ, hl]
  simp only [prod_gammaS_groupsOfFlatConfig]
  ring

end ArtinGalois.NestingAssembly
