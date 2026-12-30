import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField RamanujanSelberg
open GeneralLinearForms.RankinSelbergDefinitions (IsDif pv ev)
open GeneralLinearForms.Local (lr)

namespace GeneralLinearForms.MainStatements₂
namespace Factor
variable {K : Type} [Field K] [NumberField K]

theorem radius_eq {D : (Ad K)ˣ} (h : IsDif D) (v : Pl K) : radius v = ‖pv v D.val‖ := by
  have B := Main.Top.adelic_analysis_basis_statement K
  have d : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
  have e (z) : D.val * ev v z = ev v (pv v D.val * z) := B.ext _ _ (by simp [(B.ev v _).1]) fun w => by
    by_cases k : w = v
    · subst k; simp [(B.ev w _).2.1]
    · simp [(B.ev v _).2.2 w k]
  have s (y) : (∀ x, ‖x‖ ≤ 1 → psiAt v (y * x) = 1) ↔ ‖y‖ ≤ ‖pv v D.val‖ := by
    rw [← div_le_one (norm_pos_iff.2 d), ← norm_div, ← h.2.2 v]
    refine forall₂_congr fun x _ => ?_
    rw [e, ← mul_assoc, mul_div_cancel₀ _ d]; rfl
  exact IsGreatest.csSup_eq ⟨⟨_, (s _).2 le_rfl, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact (s y).1 hy⟩

theorem epsilon {v : Pl K} {n : ℕ} (C : Set (GeneralLinearAtPlace v n → ℂ)) (β a w) : IsEpsilon β a w C ↔ GodementJacquetLocalFactors.IsEpsilon C β a w := by
  obtain ⟨D, hD⟩ := Main.Top.adelic_analysis_aux_one K
  refine ⟨fun h μ _ D hD => ?_, fun h μ _ => ?_⟩
  · have := h μ
    rw [radius_eq hD] at this
    exact this
  · rw [radius_eq hD]
    exact h μ D hD

theorem core (f : FormProperties K) : FactorProperties K := by
  have comp (π : CuspidalRep K) (v) (c : π.Component v) : GodementJacquetLocalFactors.IsComponent π.form c.σ c.i := ⟨c.irreducible, c.comm, fun x h => (f.cl π _).1 (c.mem x h)⟩
  have ne (π : CuspidalRep K) (v) : Nonempty (π.Component v) := by
    obtain ⟨V, -, σ, h⟩ := (GodementJacquetLocalFactors.free K).1.ex π.form v _ (f.max π).1
    exact ⟨{ V := V, σ := σ, irreducible := h.irr, i := V.subtype, comm := h.comm, mem := fun x k => (f.cl π _).2 (h.cl x k) }⟩
  refine ⟨fun π => funext fun v => ?_, ne, fun π v c => ⟨comp π v c, rfl⟩, fun v n C β => ⟨Iff.rfl, epsilon C β⟩⟩
  have l (c : π.Component v) (β) : IsLFactor β c.coefficients ↔ β = lr (LanglandsGroupStatements.FunctorialLifts₂.sat π.form) v := ((GodementJacquetLocalFactors.free K).2.cusp _ v _ _ _ (comp π v c) β).1
  exact (l (ne π v).some _).1 (Classical.epsilon_spec (p := fun β => ∀ c : π.Component v, IsLFactor β c.coefficients) ⟨_, fun c => (l c _).2 rfl⟩ _)
end Factor

theorem s_factor : St_factor := fun f F _ _ => Factor.core (f F)

end GeneralLinearForms.MainStatements₂
