import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.Steps

open NumberField Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.QuarticTwistFamilies.FactorsAtInfinity
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

variable {C : Type} [CommRing C] [TopologicalSpace C] [Fn C] {Ψ : C ≃+* ℂ}

theorem real (D : Dic Ψ) (x : C) : Fn.im x = 0 ↔ ∃ r : ℝ, Ψ x = r := by
  rw [← Ψ.map_eq_zero_iff, D.im, Complex.ofReal_eq_zero]
  exact ⟨fun h => ⟨(Ψ x).re, Complex.ext rfl h⟩, fun ⟨r, h⟩ => h ▸ rfl⟩
theorem exists_real (D : Dic Ψ) {p : C → Prop} {p' : ℝ → Prop} (h : ∀ x (r : ℝ), Ψ x = r → (p x ↔ p' r)) : (∃ x, Fn.im x = 0 ∧ p x) ↔ ∃ r, p' r :=
  ⟨fun ⟨x, a, b⟩ => let ⟨r, e⟩ := (real D x).1 a; ⟨r, (h x r e).1 b⟩,
    fun ⟨r, b⟩ => ⟨Ψ.symm r, (real D _).2 ⟨r, Ψ.apply_symm_apply _⟩, (h _ r (Ψ.apply_symm_apply _)).2 b⟩⟩
theorem forall_real (D : Dic Ψ) {p : C → Prop} {p' : ℝ → Prop} (h : ∀ x (r : ℝ), Ψ x = r → (p x ↔ p' r)) : (∀ x, Fn.im x = 0 → p x) ↔ ∀ r, p' r :=
  ⟨fun H r => (h _ r (Ψ.apply_symm_apply _)).1 (H _ ((real D _).2 ⟨r, Ψ.apply_symm_apply _⟩)),
    fun H x a => let ⟨r, e⟩ := (real D x).1 a; (h x r e).2 (H r)⟩
theorem abs_im (D : Dic Ψ) (s : C) : Ψ (Fn.nrm (Fn.im s)) = (|(Ψ s).im| : ℝ) := by rw [D.nrm, D.im, Complex.norm_real, Real.norm_eq_abs]
theorem abs_re (D : Dic Ψ) (s : C) : Ψ (Fn.nrm (Fn.re s)) = (|(Ψ s).re| : ℝ) := by rw [D.nrm, D.re, Complex.norm_real, Real.norm_eq_abs]

end FactorsAtInfinity
open FactorsAtInfinity in
theorem s_fac : St_fac := fun _ _ _ _ Ψ a a' D h =>
  and_congr (D.ent a a' h) (exists_real D fun _ _ e => (forall_congr' fun s =>
    imp_congr (D.lt _ _ _ _ e (abs_im D s)) (Ψ.map_ne_zero_iff.symm.trans (by rw [h]))).trans (Ψ.surjective.forall (p := fun s => _ < |s.im| → a' s ≠ 0)).symm)

end GeneralLinearForms.QuarticTwistFamilies
