import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.FieldOfDefinition

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω]

theorem pointField_le_of_fixed (hC0 : C0) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (A : T.M) (hA : T.IsFixedOverSubfield (k0 K k Ω) A) : T.fl A ≤ k0 K k Ω := by
  have hC := hC0 p K k Ω hp hU
  intro b hb
  refine (hC.2.1 (k0 K k Ω) hC.1).2 b fun σ hσ => ?_
  exact hT.o5f A σ (by rw [hA σ hσ, sub_self]; exact T.Λ.zero_mem) b hb

theorem isAlgebraic_of_intermediateField_le₄ (L L' : IntermediateField K Ω) (hle : L ≤ L') (a : Ω) (ha : IsAlgebraic L a) :
    IsAlgebraic L' a := by
  letI : Algebra L L' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower L L' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ha.tower_top L'

theorem exists_galoisFixed_eq_nsmul_add_period (hC0 : C0) (hDv : Dv) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (A : T.M) (hA : T.IsFixedOverSubfield (k0 K k Ω) A) (m : ℕ) (hm : ¬ p ∣ m) :
    ∃ B l, T.IsFixedOverSubfield (k0 K k Ω) B ∧ l ∈ T.Λ ∧ T.IsFixedOverSubfield (k0 K k Ω) l ∧ A = m • B + l := by
  have hC := hC0 p K k Ω hp hU
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hC.1
  obtain ⟨Y, hY⟩ := (hDv p K k Ω hp hU h T hT m hm).1 A
  have hflA := pointField_le_of_fixed hC0 hp hU T hT A hA
  have hflm : T.fl (m • Y) ≤ k0 K k Ω := by
    have e1 : m • Y = A - -(m • Y - A) := by abel
    have h1 := hT.o5d A (-(m • Y - A))
    rw [← e1, hT.o5c _ (T.Λ.neg_mem hY), sup_bot_eq] at h1
    exact h1.trans hflA
  have hflY : T.fl Y ≤ k0 K k Ω := by
    intro a ha
    have hs := hT.o12 m hm Y a ha
    have h1 : IsAlgebraic (k0 K k Ω) a :=
      isAlgebraic_of_intermediateField_le₄ _ _ hflm a (hs.isIntegral.isAlgebraic)
    haveI : IsAlgClosed (k0 K k Ω) := hCl.1
    obtain ⟨c, hc⟩ := mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₃ (k := k0 K k Ω) (Ω := Ω) a h1
    rw [← hc]; exact c.2
  obtain ⟨l0, hl0, hFx⟩ := hT.o6b (k0 K k Ω) hCl Y hflY
  refine ⟨Y + l0, A - m • (Y + l0), hFx, ?_, ?_, by abel⟩
  · have e1 : A - m • (Y + l0) = -(m • Y - A) - m • l0 := by rw [smul_add]; abel
    rw [e1]
    exact T.Λ.sub_mem (T.Λ.neg_mem hY) (T.Λ.nsmul_mem hl0 m)
  · intro σ hσ
    rw [smul_sub, hA σ hσ]
    have := map_nsmul (DistribMulAction.toAddMonoidHom T.M σ) m (Y + l0)
    simp only [DistribMulAction.toAddMonoidHom_apply] at this
    rw [this, hFx σ hσ]

end PadicSections.G.ZarhinThetaJacobians
