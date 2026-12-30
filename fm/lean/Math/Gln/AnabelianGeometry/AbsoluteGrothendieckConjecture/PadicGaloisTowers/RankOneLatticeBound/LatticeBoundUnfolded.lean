import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.AlgebraMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.TateBound.NormalizedTraces

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.LeafBundles.LeafBundleExample

variable {p : ℕ} [hp : Fact p.Prime]

theorem latticeTateCondition_rankOneBase_of_openSubgroups (T2 : unramifiedDiscreteProps p)
    (h : ∀ U : Subgroup (padicInertiaSubgroup p), IsOpen (U : Set (padicInertiaSubgroup p)) → ∃ cT : ℝ,
      ∀ (ν : ℕ) (o : ℂ_[p]) (ε : ℝ),
        (∀ σ ∈ U, ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
          ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) * σ • o - o‖ ≤ ε) →
        ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε) :
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) := by
  intro U hU
  obtain ⟨cT, hcT⟩ := h U hU
  refine ⟨cT, fun ν o _ ε hε => hcT ν o ε fun σ hσ h1 => ?_⟩
  refine hε ⟨σ, hσ⟩ (fun v i => ?_) h1
  show ‖(AbsoluteGrothendieck.PadicPeriodAnalysis.R.latticeRepresentation (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) σ v - v) i‖ ≤ _
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.rankOneBase_representation_sub_apply]
  calc ‖AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate.characterValueInt (galoisDataOfUnramifiedDiscrete T2) σ * v i - v i‖
        = ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ * ‖v i‖ := by
          rw [← norm_mul, sub_mul, one_mul]; rfl
    _ ≤ ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h1

theorem norm_inertiaCyclotomicChar_mul_sub_one_le (σ τ : padicInertiaSubgroup p) :
    ‖(inertiaCyclotomicChar p (σ * τ) : ℤ_[p]) - 1‖ ≤
      max ‖(inertiaCyclotomicChar p σ : ℤ_[p]) - 1‖ ‖(inertiaCyclotomicChar p τ : ℤ_[p]) - 1‖ := by
  have e : (inertiaCyclotomicChar p (σ * τ) : ℤ_[p]) - 1 =
      (inertiaCyclotomicChar p σ : ℤ_[p]) * ((inertiaCyclotomicChar p τ : ℤ_[p]) - 1) + ((inertiaCyclotomicChar p σ : ℤ_[p]) - 1) := by
    rw [map_mul, Units.val_mul]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (le_of_eq ?_)
  rw [norm_mul, PadicInt.norm_units, one_mul, max_comm]

theorem inertiaCyclotomicChar_conj₂ (γ τ : padicInertiaSubgroup p) : inertiaCyclotomicChar p (γ * τ * γ⁻¹) = inertiaCyclotomicChar p τ := by
  rw [map_mul, map_mul, map_inv, mul_comm (inertiaCyclotomicChar p γ), mul_assoc, mul_inv_cancel, mul_one]

theorem smul_algebraMap_inertiaCyclotomicChar (σ τ : padicInertiaSubgroup p) :
    τ • algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) =
      algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p]) :=
  padicAbsGalois_subgroup_smul_algebraMap _ τ _

theorem norm_algebraMap_inertiaCyclotomicChar (σ : padicInertiaSubgroup p) :
    ‖algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicChar p σ : ℤ_[p]) : ℚ_[p])‖ = 1 := by
  rw [padicComplex_norm_algebraMap, ← PadicInt.norm_def, PadicInt.norm_units]

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
