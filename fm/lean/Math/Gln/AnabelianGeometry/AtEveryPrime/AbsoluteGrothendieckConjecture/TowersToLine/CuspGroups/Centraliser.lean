import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Centraliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sg_F_holds_atEveryPrime (X : CtxAtEveryPrime p) : DeterminantFactorization.IsProPSurfaceGroup₂ p X.F :=
  ⟨X.hyp.1.2.2.1, Or.inr ⟨X.g, X.n, X.α, X.β, X.x, X.hyp.2.1⟩⟩

theorem centralizer_eq_cyc_of_maxCyc_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) {y0 d : X.F} (hm : MaxCyc y0) (hd : d ∈ Cyc y0) (hd1 : d ≠ 1) :
    Subgroup.centralizer {d} = Cyc y0 ∧ ∀ y : X.F, d ∈ Cyc y → Cyc y ≤ Cyc y0 := by
  obtain ⟨-, c, hc, -, hle⟩ := h.gi X.F (sg_F_holds_atEveryPrime X) d hd1
  have h1 : Cyc y0 ≤ Cyc c := hle y0 hd
  have h2 : Cyc c ≤ Cyc y0 := hm.2 c h1
  exact ⟨hc.trans (le_antisymm h2 h1), fun y hy => (hle y hy).trans h2⟩

theorem genusZeroGroupCentreless_of_in_atEveryPrime (p : ℕ) [Fact p.Prime] (h : InAtEveryPrime p) : CentraliserPropertiesAtEveryPrime p := by
  intro X c t d hd hd1
  set y0 := t * X.x c * t⁻¹ with hy0
  have hm : MaxCyc y0 :=
    maxCyc_conj₃ t (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max_atEveryPrime p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c)
  have hA := centralizer_eq_cyc_of_maxCyc_atEveryPrime h X hm hd hd1
  refine ⟨(h.gi X.F (sg_F_holds_atEveryPrime X) d hd1).1, hA.2, fun f hf => ?_⟩
  have hf1 : f * d * f⁻¹ ≠ 1 := by
    intro he; apply hd1
    have : d = f⁻¹ * (f * d * f⁻¹) * f := by group
    rw [this, he]; group
  have hB := centralizer_eq_cyc_of_maxCyc_atEveryPrime h X hm hf hf1
  have hfw : ∀ g ∈ Cyc y0, f * g * f⁻¹ ∈ Cyc y0 := by
    intro g hg
    rw [← hA.1] at hg
    rw [← hB.1, Subgroup.mem_centralizer_iff]
    rw [Subgroup.mem_centralizer_iff] at hg
    intro k hk
    rw [Set.mem_singleton_iff] at hk
    subst hk
    have := hg d rfl
    calc f * d * f⁻¹ * (f * g * f⁻¹) = f * (d * g) * f⁻¹ := by group
      _ = f * (g * d) * f⁻¹ := by rw [this]
      _ = f * g * f⁻¹ * (f * d * f⁻¹) := by group
  have hfy : Cyc (f * y0 * f⁻¹) ≤ Cyc y0 :=
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_le_of_mem (hfw y0 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self y0))
  have hfy' : Cyc y0 ≤ Cyc (f * y0 * f⁻¹) := (maxCyc_conj₃ f hm).2 y0 hfy
  have hy01 : y0 ≠ 1 := hm.1
  obtain ⟨-, c0, hc0, hn0, hle0⟩ := h.gi X.F (sg_F_holds_atEveryPrime X) y0 hy01
  have hc0le : Cyc c0 ≤ Cyc y0 := hm.2 c0 (hle0 y0 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self y0))
  apply hc0le
  rw [← hn0, Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · intro hg; exact hfw g hg
  · intro hg
    exact mem_cyc_of_conj_mem_cyc_conj f (hfy' hg)

end

end AbsoluteGrothendieck.TowerFormsPoints.CU
