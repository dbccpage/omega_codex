import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.LubinTateCharacter
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.PadicLogarithm
set_option autoImplicit false
open PadicHodge ArtinSoluble.P Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.CharacterWeightGaloisCosets
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dec {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {μ : Γ p → (Qp p)ˣ} (ch : IsChar H μ)
    (fx : ∀ g ∈ H, ∀ t ∈ H, t (μ g : Qp p) = μ g) :
    ∃ (d : ℕ) (l : Fin d → Γ p → ℚ_[p]) (a : Fin d → Qp p), (∀ i, IsHom H (l i)) ∧
      ∀ g ∈ H, logOf μ g = ∑ i, a i * algebraMap ℚ_[p] (Qp p) (l i g) := by
  obtain ⟨K, fd, hK⟩ := (PadicHodge.trans p).fixed H ho
  have mem : ∀ g ∈ H, logOf μ g ∈ K := fun g hg =>
    (InfiniteGalois.fixedField_fixingSubgroup K).le fun t => by
      have ht : (t : Γ p) ∈ H := hK ▸ t.2
      show (t : Γ p) (padicLogarithm (μ g : Qp p)) = padicLogarithm (μ g : Qp p)
      rw [← padicLogarithm_galois (PadicPeriodWeights.norm_eq ch ho hg), fx g hg _ ht]
  let L : Γ p → K := fun g => if hg : g ∈ H then ⟨logOf μ g, mem g hg⟩ else 0
  have Lv : ∀ g ∈ H, ((L g : K) : Qp p) = logOf μ g := fun g hg => by simp [L, hg]
  have hom := PadicPeriodWeights.isHom_log ch ho
  let b := Module.finBasis ℚ_[p] K
  refine ⟨Module.finrank ℚ_[p] K, fun i g => b.repr (L g) i, fun i => (b i : Qp p), fun i => ⟨fun x hx y hy => ?_, ?_⟩,
    fun g hg => ?_⟩
  · have : L (x * y) = L x + L y := Subtype.ext (by
      rw [IntermediateField.coe_add, Lv _ (mul_mem hx hy), Lv _ hx, Lv _ hy, hom.1 x hx y hy])
    simp only [this, map_add, Finsupp.add_apply]
  · have cL : ContinuousOn L H := by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hom.2.congr fun g hg => ?_)
      exact Lv g hg
    have cc : Continuous (b.coord i) := LinearMap.continuous_of_finiteDimensional _
    exact cc.comp_continuousOn cL
  · rw [← Lv g hg]
    conv_lhs => rw [← b.sum_repr (L g)]
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.coe_smul, Algebra.smul_def, mul_comm]

end
end ArtinGaloisProofs.CharacterWeightGaloisCosets
