import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SmoothVectors

open scoped Classical ContDiff Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.VanishingOrderLemmas
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.RankinSelbergDefinitions

theorem main : SmoothVectorsFormSubspace := by
  intro k _ _ n 𝒰
  have hadd : ∀ v w : AdelicBoundedContinuous k n, orb (v + w) = orb v + orb w := by
    intro v w; funext y; by_cases h : IsUnit y <;> simp [orb, h]
  have hsm : ∀ (c : ℂ) (v : AdelicBoundedContinuous k n), orb (c • v) = c • orb v := by
    intro c v; funext y; by_cases h : IsUnit y <;> simp [orb, h]
  have hz : orb (0 : AdelicBoundedContinuous k n) = 0 := by
    funext y; by_cases h : IsUnit y <;> simp [orb, h]
  refine ⟨{ carrier := {v | v ∈ 𝒰 ∧ IsSmoothVector₃ v}
            add_mem' := fun {a b} ha hb => ⟨𝒰.add_mem ha.1 hb.1, ?_⟩
            zero_mem' := ⟨𝒰.zero_mem, ?_⟩
            smul_mem' := fun c v hv => ⟨𝒰.smul_mem c hv.1, ?_⟩ }, fun v => Iff.rfl⟩
  · unfold IsSmoothVector₃; rw [hadd]; exact ContDiffOn.add ha.2 hb.2
  · unfold IsSmoothVector₃; rw [hz]; exact contDiffOn_const
  · unfold IsSmoothVector₃; rw [hsm]; exact ContDiffOn.const_smul c hv.2

end GeneralLinearForms.Proofs₂.VanishingOrderLemmas
