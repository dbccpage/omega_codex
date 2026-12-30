import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.FlatWeight
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

theorem R2 {n : ℕ} (P : Finset (Kind B)) (Y : (ms : Fin n → ℕ) → (Fin (∑ j, ms j) → Kind B) → ℂ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin n => LL c P), Y (blockSizes d) (κf d) =
      ∑ ms ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (c.R + 1)),
        ∑ κ ∈ Fintype.piFinset (fun _ : Fin (∑ j, ms j) => P), Y ms κ := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun d => ⟨blockSizes d, κf d⟩)
    (fun x j => ⟨x.1 j, fun b => x.2 (finSigmaFinEquiv (⟨j, b⟩ : (j : Fin n) × Fin (x.1 j)))⟩) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Fintype.mem_piFinset.1 hd
    simp only [Finset.mem_sigma, Fintype.mem_piFinset]
    refine ⟨fun j => ?_, fun a => ?_⟩
    · have := hd' j
      simp only [LL, Finset.mem_sigma] at this
      exact this.1
    · exact kind_mem_of_mem_levels c (hd' _) _
  · intro x hx
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hx
    simp only [Fintype.mem_piFinset, LL, Finset.mem_sigma]
    exact fun j => ⟨hx.1 j, fun b => hx.2 _⟩
  · intro d _
    funext j
    refine Sigma.ext rfl (heq_of_eq (funext fun b => ?_))
    exact κf_apply d j b
  · intro x _
    refine Sigma.ext rfl (heq_of_eq (funext fun a => ?_))
    simp only [κf, Sigma.eta, Equiv.apply_symm_apply]
  · intro d _; rfl

theorem rkG_groupsOfFlatConfig {k : ℕ} (ms : Fin k → ℕ) (α : Fin k → ℂ) (κ : Fin (∑ j, ms j) → Kind B) (u : Fin (∑ j, ms j) → ℝ) :
    rkG (groupsOfFlatConfig ms α fun a => pt W i M (κ a) (u a)) = ∑ a, kindRank (κ a) := by
  rw [groupsOfFlatConfig, rkG, List.map_ofFn, List.sum_ofFn, ← (finSigmaFinEquiv (n := ms)).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp, listRank_flatMap_members₂, List.map_ofFn, List.sum_ofFn]
  rfl

end ArtinGaloisProofs.A6Nest
