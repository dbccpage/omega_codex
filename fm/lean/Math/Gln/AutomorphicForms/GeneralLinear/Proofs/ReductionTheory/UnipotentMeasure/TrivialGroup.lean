import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.HaarMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

namespace GeneralLinearForms.Proofs₂.UnipotentMeasureTrivialGroup
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem zs1 {R : Type} [CommRing R] {n l : ℕ} (M : MatApi R n) (hl : n ≤ l) (g : GL (Fin n) R) (h : IsUnipotentTrivialColumns₂ l g) : g = 1 :=
  (M.z0 g).2.2.2.1.1 ⟨h.1, fun a b hb hab => h.2 a b (hb.trans_le hl) hab⟩

variable {k : Type} [Field k] [NumberField k]
theorem box0 : (0 : Ad k) ∈ box ‖(1 : EE k)‖ := ⟨by rw [map_zero, norm_zero]; exact norm_nonneg _, fun v => by
  rw [map_zero, norm_zero]; exact zero_le_one⟩
theorem one_mem_box : (1 : Ad k) ∈ box ‖(1 : EE k)‖ := ⟨by rw [map_one], fun v => by rw [map_one, norm_one]⟩

theorem main : St_mat → DiracMeasureTrivialSubgroup := by
  intro hM k _ _ _ n l hl
  have MA := hM (Ad k) n
  have Mk := hM k n
  have e1 : ∀ f : G k n → G k n, Measurable f → f 1 = 1 → (Measure.dirac (1 : G k n)).map f = Measure.dirac 1 := by
    intro f mf h1
    rw [Measure.map_dirac' mf, h1]
  refine ⟨inferInstance, ?_, fun z hz => ?_, fun z hz => ?_, ?_, fun h a => ?_, fun t => ?_, measurableSet_singleton _, ?_,
    ⟨‖(1 : EE k)‖, ?_⟩, ?_, fun y hy => ?_⟩
  · rw [ae_dirac_eq]
    exact (MA.zs l).1
  · exact e1 _ (measurable_const_mul z) (by rw [zs1 MA hl z hz, one_mul])
  · exact e1 _ (measurable_mul_const z) (by rw [zs1 MA hl z hz, one_mul])
  · exact e1 _ measurable_inv inv_one
  · have : l = n := le_antisymm h hl
    subst this
    rw [e1 _ (by fun_prop) (by simp)]
    simp
  · rw [e1 _ (by fun_prop) (by simp)]
    have : (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ l ≤ b.val then ln (t a) - ln (t b) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun h => by have := b.2; omega
    rw [this]
    simp
  · simp
  · rintro y rfl a b
    constructor
    · show (1 : Matrix (Fin n) (Fin n) (Ad k)) a b ∈ _
      rw [one_apply]; split_ifs
      exacts [one_mem_box, box0]
    · show (1 : Matrix (Fin n) (Fin n) (Ad k)) a b ∈ _
      rw [one_apply]; split_ifs
      exacts [one_mem_box, box0]
  · rintro y rfl
    exact (MA.zs l).1
  · refine ⟨⟨1, (Mk.zs l).1⟩, by simp [zs1 MA hl y hy], fun γ _ => Subtype.ext (zs1 Mk hl γ.1 γ.2)⟩

end GeneralLinearForms.Proofs₂.UnipotentMeasureTrivialGroup
