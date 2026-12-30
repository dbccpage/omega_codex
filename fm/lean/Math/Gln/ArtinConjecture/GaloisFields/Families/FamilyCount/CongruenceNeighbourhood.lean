import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Reduction
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CentralSatakeParameters
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem mem_space_of_sum_right_translates (sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) {φ φ' : RamanujanSelberg.G F n → ℂ} (hs : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm φ)
    (s : Finset (RamanujanSelberg.G F n)) (c : RamanujanSelberg.G F n → ℂ) (h : φ' = fun g => ∑ x ∈ s, c x * φ (g * x)) :
    φ' ∈ ArtinGalois.Aut.SatakeSpan φ := by
  have : φ' = ∑ x ∈ s, c x • (fun g => φ (g * x)) := by
    rw [h]; funext g; simp [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (sphericalCuspFormTranslate_holds F n φ x hs hc)

theorem ball_nhds {v : RamanujanSelberg.Pl F} (π : (v.adicCompletion F)ˣ) (c : v.adicCompletion F) :
    {y : v.adicCompletion F | Valued.v (y - c) ≤ Valued.v (π : v.adicCompletion F)} ∈ nhds c := by
  have ho : IsOpen {y : v.adicCompletion F | Valued.v y ≤ 1} :=
    Valued.isOpen_valuationSubring (v.adicCompletion F)
  have hf : Continuous fun y : v.adicCompletion F => ((π : v.adicCompletion F))⁻¹ * (y - c) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hpre : {y : v.adicCompletion F | Valued.v (y - c) ≤ Valued.v (π : v.adicCompletion F)} =
      (fun y => ((π : v.adicCompletion F))⁻¹ * (y - c)) ⁻¹' {y | Valued.v y ≤ 1} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq, map_mul, map_inv₀]
    have hp : Valued.v (π : v.adicCompletion F) ≠ 0 := by simp
    rw [inv_mul_le_iff₀ (zero_lt_iff.2 hp), mul_one]
  rw [hpre]
  exact (ho.preimage hf).mem_nhds (by simp)

theorem cong_nhds {v : RamanujanSelberg.Pl F} (π : (v.adicCompletion F)ˣ) :
    {g : GL (Fin n) (v.adicCompletion F) | ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin n) (Fin n) _) i j) ≤
      Valued.v (π : v.adicCompletion F)} ∈ nhds (1 : GL (Fin n) (v.adicCompletion F)) := by
  have : {g : GL (Fin n) (v.adicCompletion F) | ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin n) (Fin n) _) i j) ≤
      Valued.v (π : v.adicCompletion F)} = ⋂ i, ⋂ j, (fun g : GL (Fin n) (v.adicCompletion F) => g.val i j) ⁻¹'
        {y | Valued.v (y - (1 : Matrix (Fin n) (Fin n) _) i j) ≤ Valued.v (π : v.adicCompletion F)} := by
    ext g; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  refine Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 fun j => ?_
  have hc : Continuous fun g : GL (Fin n) (v.adicCompletion F) => g.val i j :=
    (continuous_apply_apply i j).comp (Units.continuous_val (M := Matrix (Fin n) (Fin n) (v.adicCompletion F)))
  have hb := ball_nhds π ((1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j)
  exact hc.continuousAt.preimage_mem_nhds hb

end ArtinGaloisProofs.FamilyCount
