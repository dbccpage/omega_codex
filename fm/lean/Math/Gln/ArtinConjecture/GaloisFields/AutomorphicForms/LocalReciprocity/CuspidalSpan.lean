import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical
open NumberField MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SatakeLocalReciprocity

theorem uni_cont {F : Type} [Field F] [NumberField F] {n i : ℕ} :
    Continuous (fun x : RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F => (RamanujanSelberg.uni x : GL (Fin n) (RamanujanSelberg.Ad F))) := by
  have hb : Continuous (fun x : RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F => (RamanujanSelberg.blk x : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F))) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    by_cases h : a.val < i ∧ i ≤ b.val
    · simp only [RamanujanSelberg.blk, Matrix.of_apply, h]
      exact continuous_apply _
    · simp only [RamanujanSelberg.blk, Matrix.of_apply, h]
      exact continuous_const
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_const.add hb
  · exact continuous_const.sub hb

theorem cusp_span {F : DworkFamily.St.Fld} [NumberField F] {n : ℕ} {φ φ' : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ)
    (hs : ArtinGalois.FieldTowers.InSpan φ φ') (h0 : φ' ≠ 0) : RamanujanSelberg.IsCuspForm φ' := by
  obtain ⟨s, c, rfl⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_, h0⟩
  · exact continuous_finsetSum _ fun h _ => continuous_const.mul (hφ.cont.comp (continuous_mul_const h))
  · intro γ g
    simp only [mul_assoc, hφ.inv]
  · intro z
    obtain ⟨c0, hc0⟩ := hφ.cen z
    refine ⟨c0, fun g => ?_⟩
    simp only [mul_assoc, hc0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  · obtain ⟨C, hC⟩ := hφ.bdd
    refine ⟨∑ h ∈ s, ‖c h‖ * C, fun g => ?_⟩
    calc ‖∑ h ∈ s, c h * φ (g * h)‖ ≤ ∑ h ∈ s, ‖c h * φ (g * h)‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ s, ‖c h‖ * C := Finset.sum_le_sum fun h _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · intro i hi hin μ _ D hD g
    have hfin : μ D < ⊤ := ((RamanujanSelberg.sanDom F n i).2 μ μ D D hD hD).2.1
    have : BorelSpace (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) := ⟨rfl⟩
    obtain ⟨C, hC⟩ := hφ.bdd
    have hint : ∀ h ∈ s, Integrable (fun x => c h * φ (RamanujanSelberg.uni x * g * h)) (μ.restrict D) := by
      intro h _
      refine Integrable.const_mul ?_ _
      refine IntegrableOn.of_bound hfin ?_ C (Filter.Eventually.of_forall fun x => hC _)
      exact (hφ.cont.comp ((uni_cont.mul continuous_const).mul continuous_const)).aestronglyMeasurable
    rw [integral_finsetSum s hint]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [integral_const_mul]
    simp only [mul_assoc]
    rw [hφ.cusp i hi hin μ D hD (g * h), mul_zero]

end ArtinGaloisProofs.SatakeLocalReciprocity
