import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Modulus.UnipotentHaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Modulus.TorusShift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicUnipotentModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis

theorem unipotent_of_columnUnipotent_zero {k : Type} [Field k] [NumberField k] {n : ℕ} (hmA : MatApi (Ad k) n) (z : G k n) (h : IsUnipotentTrivialColumns₂ 0 z) : Uni z :=
  (hmA.z0 z).2.1.2 h

theorem adelic_unipotent_mul {k : Type} [Field k] [NumberField k] {n : ℕ} (hmA : MatApi (Ad k) n) {a b : G k n} (ha : Uni a)
    (hb : Uni b) : Uni (a * b) :=
  (hmA.z0 _).2.1.2 ((hmA.zs 0).2.1 _ _ ((hmA.z0 a).2.1.1 ha) ((hmA.z0 b).2.1.1 hb))

theorem adelic_unipotent_inv {k : Type} [Field k] [NumberField k] {n : ℕ} (hmA : MatApi (Ad k) n) {a : G k n} (ha : Uni a) :
    Uni a⁻¹ :=
  (hmA.z0 _).2.1.2 ((hmA.zs 0).2.2 _ ((hmA.z0 a).2.1.1 ha))

theorem main : AdelicAnalysis.St_sa → St_mat → ReductionTheoryDef4 → ReductionTheoryDef3 → St_uni → St_mod := by
  intro _ hm hq ho hu k _ _ _ n
  obtain ⟨ν, B, hσ, hae, hinvar, hinv, -, hdg, hBm, hB1, ⟨C', hBC⟩, hBu, -⟩ := hu k n 0
  obtain ⟨hc, -, -, D, hDm, hqD, hDu⟩ := hq k n 0
  have hmA := hm (Ad k) n
  have hon := ho k n
  have w1 := wD hm ν B D hae hinvar hBm hB1 hBu hc hDm hDu
  refine ⟨fun f t hf hi => ?_, fun C => ?_⟩
  · rw [hqD, ← lintegral_indicator hDm, ← lintegral_indicator hDm]
    exact shift_gen Measure.haar ν hinv (IsUnipotentTrivialColumns₂ 0) hae f hf (fun z g hz => hi z g hz) D hDm w1 (dg t) _ (hdg rfl t)
  · have hU : ∀ a b : G k n, a ∈ {y : G k n | Uni y} → b ∈ {y : G k n | Uni y} → a * b ∈ {y : G k n | Uni y} :=
      fun a b ha hb => adelic_unipotent_mul hmA ha hb
    have hUi : ∀ a : G k n, a ∈ {y : G k n | Uni y} → a⁻¹ ∈ {y : G k n | Uni y} := fun a ha => adelic_unipotent_inv hmA ha
    have hMc : IsClosed {g : G k n | ∃ y, Uni y ∧ y * g ∈ BoundedEntriesSet₂ C} := by
      have e := M_eq {y : G k n | Uni y} (BoundedEntriesSet₂ C : Set (G k n))
      have e2 : {g : G k n | ∃ y, Uni y ∧ y * g ∈ BoundedEntriesSet₂ C} =
          {g : G k n | ∃ y, y ∈ {y : G k n | Uni y} ∧ y * g ∈ BoundedEntriesSet₂ C} := rfl
      rw [e2, e]
      exact uni_closed.inv.mul_right_of_isCompact (hon.cpt C)
    refine ⟨hMc.measurableSet, ?_⟩
    have hK := hon.cpt ((n : ℝ) * C' * C)
    refine lt_of_le_of_lt ?_ (hK.measure_lt_top (μ := (Measure.haar : Measure (G k n))))
    rw [hqD]
    refine fin_gen Measure.haar ν hinv (IsUnipotentTrivialColumns₂ 0) hae _ hMc.measurableSet ?_ D hDm w1 _ hK.isClosed.measurableSet ?_
    · intro z g hz
      exact mul_mem_saturation_iff {y : G k n | Uni y} (BoundedEntriesSet₂ C : Set (G k n)) hU hUi z g (unipotent_of_columnUnipotent_zero hmA z hz)
    · rintro g ⟨y, hy, hyo⟩
      have hzy : IsUnipotentTrivialColumns₂ 0 y⁻¹ := (hmA.z0 _).2.1.1 (adelic_unipotent_inv hmA hy)
      have e1 : ν {z | z * y⁻¹ ∈ B} = 1 := by
        have : {z : G k n | z * y⁻¹ ∈ B} = (· * y⁻¹) ⁻¹' B := rfl
        rw [this, ← Measure.map_apply (measurable_mul_const _) hBm, (hinvar _ hzy).2, hB1]
      rw [← e1]
      apply measure_mono
      intro z hz
      show z * g ∈ BoundedEntriesSet₂ ((n : ℝ) * C' * C)
      rw [mul_split y g z]
      exact (hon.mul C' C _ (hBC hz)).2 _ hyo

end GeneralLinearForms.Proofs₂.AdelicUnipotentModulus
