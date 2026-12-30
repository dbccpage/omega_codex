import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MultiplicityOne.RankOneCapelli

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k]

theorem dia_one_det_eq_self₂ {A : Type} [CommRing A] (x : GL (Fin 1) A) : blockScalarDiagonal 1 (GeneralLinearGroup.det x) = x := by
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [blockScalarDiagonal]

def quo (η η' : (Ad k)ˣ →* ℂ) : (Ad k)ˣ →* ℂ := η * η'.comp invMonoidHom

theorem quo_apply (η η' : (Ad k)ˣ →* ℂ) (z : (Ad k)ˣ) : quo η η' z = η z * η' z⁻¹ := rfl

theorem quo_char {η η' : (Ad k)ˣ →* ℂ} (h : IsChar η) (h' : IsChar η') : IsChar (quo η η') := by
  refine ⟨?_, fun z => ?_, fun x => ?_⟩
  · exact h.cont.mul (h'.cont.comp continuous_inv)
  · rw [quo_apply, norm_mul, h.abs, h'.abs, one_mul]
  · rw [quo_apply, h.triv, ← map_inv, h'.triv, one_mul]

theorem eq_char (hwa : AdelicAnalysis.CharacterWeakApproximation) {η η' : (Ad k)ˣ →* ℂ} (h : IsChar η) (h' : IsChar η')
    (hs : ∀ᶠ v in cofinite, ∃ c : ℂ, ‖c‖ = 1 ∧ IsUnramifiedWithValueAt η v c ∧ IsUnramifiedWithValueAt η' v c) : η = η' := by
  have hfin : {v : Pl k | ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ IsUnramifiedWithValueAt η v c ∧ IsUnramifiedWithValueAt η' v c}.Finite := hs
  have h1 : quo η η' = 1 := by
    refine hwa k _ hfin.toFinset (quo_char h h') fun v hv t j ht => ?_
    have hv' : ∃ c : ℂ, ‖c‖ = 1 ∧ IsUnramifiedWithValueAt η v c ∧ IsUnramifiedWithValueAt η' v c := by
      by_contra hc
      exact hv (hfin.mem_toFinset.2 hc)
    obtain ⟨c, hc, a1, a2⟩ := hv'
    have hc0 : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc; exact zero_ne_one hc
    have e : η' (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1))⁻¹ * c ^ j = 1 := by
      rw [← a2 t j ht, ← map_mul, inv_mul_cancel, map_one]
    rw [quo_apply, a1 t j ht, _root_.one_zpow, mul_comm]
    exact e
  ext z
  have e : η z * η' z⁻¹ = 1 := by rw [← quo_apply, h1]; rfl
  have e2 : η' z⁻¹ * η' z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  calc η z = η z * (η' z⁻¹ * η' z) := by rw [e2, mul_one]
    _ = η' z := by rw [← mul_assoc, e, one_mul]

theorem core (hwa : AdelicAnalysis.CharacterWeakApproximation) (φ ψ : G k 1 → ℂ) {η η' : (Ad k)ˣ →* ℂ} (hη : IsChar η) (hη' : IsChar η')
    (h1 : ∀ z g, φ (blockScalarDiagonal 1 z * g) = η z * φ g) (h2 : ∀ z g, ψ (blockScalarDiagonal 1 z * g) = η' z * ψ g)
    (h3 : ∀ v a, Sat v φ a → IsUnramifiedWithValueAt η v a.prod ∧ ‖a.prod‖ = 1) (h4 : ∀ v a, Sat v ψ a → IsUnramifiedWithValueAt η' v a.prod ∧ ‖a.prod‖ = 1)
    (hs : ∀ᶠ v in cofinite, ∃ a, Sat v φ a ∧ Sat v ψ a) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ φ 1 ≠ 0 ∧ ψ = fun x => c * φ x := by
  have he : η = η' := eq_char hwa hη hη' (by
    filter_upwards [hs] with v hv
    obtain ⟨a, s1, s2⟩ := hv
    exact ⟨a.prod, (h3 v a s1).2, (h3 v a s1).1, (h4 v a s2).1⟩)
  subst he
  have f1 : ∀ x, φ x = η (GeneralLinearGroup.det x) * φ 1 := fun x => by
    rw [← h1, mul_one, dia_one_det_eq_self₂]
  have f2 : ∀ x, ψ x = η (GeneralLinearGroup.det x) * ψ 1 := fun x => by
    rw [← h2, mul_one, dia_one_det_eq_self₂]
  have n1 : φ 1 ≠ 0 := fun h0 => hφ (funext fun x => by rw [f1, h0, mul_zero]; rfl)
  have n2 : ψ 1 ≠ 0 := fun h0 => hψ (funext fun x => by rw [f2, h0, mul_zero]; rfl)
  refine ⟨ψ 1 / φ 1, div_ne_zero n2 n1, n1, funext fun x => ?_⟩
  rw [f2 x, f1 x]
  field_simp

end GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne
