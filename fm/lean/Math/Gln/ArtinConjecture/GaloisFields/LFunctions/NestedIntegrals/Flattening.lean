import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.RecursionClosedForm
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

abbrev blockSizes {n : ℕ} (d : Fin n → KindTuple B) : Fin n → ℕ := fun j => (d j).1
def κf {n : ℕ} (d : Fin n → KindTuple B) : Fin (∑ j, blockSizes d j) → Kind B :=
  fun a => (d (finSigmaFinEquiv.symm a).1).2 (finSigmaFinEquiv.symm a).2
def tf {n : ℕ} (d : Fin n → KindTuple B) (t : (j : Fin n) → Fin (d j).1 → ℝ) : Fin (∑ j, blockSizes d j) → ℝ :=
  fun a => t (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm a).2

theorem κf_apply {n : ℕ} (d : Fin n → KindTuple B) (j : Fin n) (b : Fin (d j).1) :
    κf d (finSigmaFinEquiv (⟨j, b⟩ : (j : Fin n) × Fin (blockSizes d j))) = (d j).2 b := by
  unfold κf; rw [Equiv.symm_apply_apply]

theorem flatten_apply_finSigmaFinEquiv {n : ℕ} (d : Fin n → KindTuple B) (t : (j : Fin n) → Fin (d j).1 → ℝ) (j : Fin n) (b : Fin (d j).1) :
    tf d t (finSigmaFinEquiv (⟨j, b⟩ : (j : Fin n) × Fin (blockSizes d j))) = t j b := by
  unfold tf; rw [Equiv.symm_apply_apply]

def eqv {n : ℕ} (d : Fin n → KindTuple B) : ((j : Fin n) → Fin (d j).1 → ℝ) ≃ᵐ (Fin (∑ j, blockSizes d j) → ℝ) where
  toFun := tf d
  invFun := fun u j b => u (finSigmaFinEquiv (⟨j, b⟩ : (j : Fin n) × Fin (blockSizes d j)))
  left_inv := fun t => by funext j b; exact flatten_apply_finSigmaFinEquiv d t j b
  right_inv := fun u => by funext a; simp only [tf, Sigma.eta, Equiv.apply_symm_apply]
  measurable_toFun := by
    show Measurable (tf d)
    exact CompatibilityTheory.measurable_pi_lambda _ fun a => (measurable_pi_apply _).comp (measurable_pi_apply _)
  measurable_invFun := by
    show Measurable fun (u : Fin (∑ j, blockSizes d j) → ℝ) (j : Fin n) (b : Fin (d j).1) =>
      u (finSigmaFinEquiv (⟨j, b⟩ : (j : Fin n) × Fin (blockSizes d j)))
    exact CompatibilityTheory.measurable_pi_lambda _ fun j => CompatibilityTheory.measurable_pi_lambda _ fun b => measurable_pi_apply _

theorem eqv_apply {n : ℕ} (d : Fin n → KindTuple B) (t : (j : Fin n) → Fin (d j).1 → ℝ) : eqv d t = tf d t := rfl

theorem map_eqv {n : ℕ} (d : Fin n → KindTuple B) :
    Measure.map (eqv d) (productBoxMeasure W c i d) = Measure.pi fun a => volume.restrict (rng W c i (κf d a)) := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hpre : (eqv d) ⁻¹' Set.univ.pi S =
      Set.univ.pi fun j => Set.univ.pi fun b => S (finSigmaFinEquiv (⟨j, b⟩ : (j : Fin n) × Fin (blockSizes d j))) := by
    ext t
    rw [Set.mem_preimage, Set.mem_univ_pi, Set.mem_univ_pi, eqv_apply]
    constructor
    · intro h j
      rw [Set.mem_univ_pi]
      intro b
      have := h (finSigmaFinEquiv (⟨j, b⟩ : (j : Fin n) × Fin (blockSizes d j)))
      rwa [flatten_apply_finSigmaFinEquiv] at this
    · intro h a
      have h' := Set.mem_univ_pi.1 (h (finSigmaFinEquiv.symm a).1) (finSigmaFinEquiv.symm a).2
      have e : finSigmaFinEquiv (⟨(finSigmaFinEquiv.symm a).1, (finSigmaFinEquiv.symm a).2⟩ :
          (j : Fin n) × Fin (blockSizes d j)) = a := by simp only [Sigma.eta, Equiv.apply_symm_apply]
      rw [e] at h'
      exact h'
  rw [hpre, productBoxMeasure, Measure.pi_pi]
  simp_rw [bm, Measure.pi_pi]
  rw [← (finSigmaFinEquiv (n := blockSizes d)).prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun b _ => ?_
  rw [κf_apply]

theorem flat_int {n : ℕ} (d : Fin n → KindTuple B) (G : (Fin (∑ j, blockSizes d j) → ℝ) → ℂ) :
    ∫ t, G (tf d t) ∂productBoxMeasure W c i d = ∫ u in Set.univ.pi fun a => rng W c i (κf d a), G u := by
  rw [box_int, ← map_eqv, integral_map_equiv]
  simp only [eqv_apply]

theorem prod_diag {n : ℕ} {m : Fin n → ℕ} (g : ((j : Fin n) × Fin (m j)) → ((j : Fin n) × Fin (m j)) → ℂ) :
    (∏ a : Fin (∑ j, m j), ∏ b : Fin (∑ j, m j),
      if a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 then
        g (finSigmaFinEquiv.symm a) (finSigmaFinEquiv.symm b) else 1) =
      ∏ j, ∏ a : Fin (m j), ∏ b : Fin (m j), if a < b then g ⟨j, a⟩ ⟨j, b⟩ else 1 := by
  rw [← (finSigmaFinEquiv (n := m)).prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun a _ => ?_
  rw [← (finSigmaFinEquiv (n := m)).prod_comp, Fintype.prod_sigma]
  rw [Fintype.prod_eq_single j (fun j' hj' => Finset.prod_eq_one fun b _ => by
    rw [if_neg]; simp only [Equiv.symm_apply_apply]; exact fun h => hj' h.2.symm)]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Equiv.symm_apply_apply, and_true]
  refine if_congr ?_ rfl rfl
  rw [Fin.lt_def, Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  exact add_lt_add_iff_left _

end ArtinGaloisProofs.A6Nest
