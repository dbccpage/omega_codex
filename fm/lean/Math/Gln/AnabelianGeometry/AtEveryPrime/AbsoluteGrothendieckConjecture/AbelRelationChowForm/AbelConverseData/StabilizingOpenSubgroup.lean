import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.StabilizingOpenSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem exists_open_subgroup_fixing_forms_multiplicities_atEveryPrime (hC : InCAtEveryPrime p) (z : PtAtEveryPrime M) {N : ℕ} (μ : Fin N → M.B) (U0 : Subgroup (padicInertiaSubgroup p))
    (hU0 : IsOpen (U0 : Set (padicInertiaSubgroup p))) (hμ : ∀ u ∈ U0, ∀ j c, u • form (z.c j) (μ c) = form (z.c j) (μ c)) :
    ∃ U : Subgroup (padicInertiaSubgroup p), IsOpen (U : Set (padicInertiaSubgroup p)) ∧ z.Grp U ∧
      (∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x) ∧
      ∀ u ∈ U, ∀ j c, u • form (z.c j) (μ c) = form (z.c j) (μ c) := by
  obtain ⟨U1, ⟨h1, h2, h3, h4⟩, hm⟩ := (hC.cl1 X M z).2.2.2.2.2.2.2.1
  have ho : IsOpen ((U1 ⊓ U0 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact h1.inter hU0
  refine ⟨U1 ⊓ U0, ho, ⟨ho, inf_le_left.trans h2, fun σ hσ u => h3 σ (Subgroup.mem_inf.1 hσ).1 u,
    fun u hu v hv j => h4 u (Subgroup.mem_inf.1 hu).1 v hv j⟩,
    fun σ u hu hσ x => hm σ u (Subgroup.mem_inf.1 hu).1 hσ x,
    fun u hu j c => hμ u (Subgroup.mem_inf.1 hu).2 j c⟩

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
