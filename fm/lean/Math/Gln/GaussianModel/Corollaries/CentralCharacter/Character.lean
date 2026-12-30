import Gln.GaussianModel.Corollaries.Statement
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.LeadingForms

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ModelCorollaries.Central

open Statement NumberField GaussianFoundations.Ideles Module
open RamanujanBound.Cusp (dilate)
open RamanujanBound.Cusp.Spectrum (centre centre_diag apply_uniformiser)
open Grand.Cusp (IsForm scale)

variable {E : Type} [Field E] [NumberField E] (π : CuspFormAnyRank E)

theorem isForm : IsForm π.form.S π.form.α π.form.φ := ⟨(Grand.Cusp.isCuspForm_iff.1 π.form.cusp).2, π.form.satake⟩

theorem isNormalised_iff : π.IsNormalised ↔ ∀ t g, π.form.φ (scale t * g) = π.form.φ g := by
  refine ⟨fun h t => h (dilate E t) _ t.exp_pos (RamanujanBound.Cusp.arch_dilate t) rfl, fun h z t pos top rest => ?_⟩
  obtain rfl : z = dilate E t.log := Units.ext <| Adele.ext (top.trans (by rw [RamanujanBound.Cusp.arch_dilate, Real.exp_log pos])) fun v =>
    (congrArg (· v) rest).trans (RamanujanBound.Cusp.ev_dilate v t.log).symm
  exact h _

theorem exists_character : ∃ ω : Class E →ₜ* Circle, (∀ v ∉ π.form.S, ω (primeClass v) = ∏ i, π.form.α v i) ∧
    (π.IsNormalised ↔ ∀ t, ω (real E t) = 1) := by
  obtain ⟨ω, e⟩ := Grand.Cusp.exists_character π.form.S π.form.α
  replace e := e _ (isForm π)
  obtain ⟨g, ne⟩ := Function.ne_iff.1 π.form.cusp.ne_zero
  have value {z x} (h : π.form.φ (centre z * g) = x * π.form.φ g) : (ω z : ℂ) = x := mul_right_cancel₀ ne ((e z g).symm.trans h)
  refine ⟨⟨QuotientGroup.lift _ ω.toMonoidHom (by rintro _ ⟨a, rfl⟩; exact Circle.ext (value (by rw [centre_diag, (isForm π).left]; simp))),
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ω.continuous⟩, fun v o => value (apply_uniformiser (π.form.satake v o) ?_ g),
    fun h t => Circle.ext (value ((h (realIdele E t) _ (Real.exp_pos _) (arch_realIdele t) rfl g).trans (one_mul _).symm)),
    fun h => (isNormalised_iff π).2 fun t g => ?_⟩
  · exact (valued_algebraMap v _).trans ((v.valuation_of_algebraMap _).trans (intValuation_uniformiser v))
  · rw [scale, e, show ω (dilate E t) = 1 from h _, Circle.coe_one, one_mul]

end ModelCorollaries.Central

open ModelCorollaries.Central in
theorem ModelCorollaries.Statement.notEmpty (E : Type) [Field E] [NumberField E] : NotEmpty E where
  satake π v o := by
    obtain ⟨ω, e, -⟩ := exists_character π
    exact ⟨.mkOfDetNeZero (.diagonal (π.form.α v)) (by rw [Matrix.det_diagonal, ← e v o]; exact Circle.coe_ne_zero _), IsConj.refl _⟩
  twist π := by
    obtain ⟨τ, central⟩ := Grand.Jacquet.exists_twist (isForm π) π.form.cusp.ne_zero
    obtain ⟨g, ne⟩ := Function.ne_iff.1 π.form.cusp.ne_zero
    have c := Grand.Jacquet.isForm_twisted (isForm π) τ
    refine ⟨⟨π.n, π.pos, _, _, _, Grand.Cusp.isCuspForm_iff.2 ⟨Function.ne_iff.2 ⟨g, mul_ne_zero (Complex.exp_ne_zero _) ne⟩, c.1⟩, c.2⟩, -τ,
      (isNormalised_iff _).2 (central _ c), fun v => ?_⟩
    rw [CuspFormAnyRank.params, CuspFormAnyRank.params, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by simp [Grand.Jacquet.twisted, mul_comm]
