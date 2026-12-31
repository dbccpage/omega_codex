import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.GammaFactorComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.StandardJacquetStep
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.PairsJacquetStep
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)

namespace GammaFactorStability₂
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K}
theorem exists_support {R : Family} (I : Inputs K R) (m : ℕ) : ∀ τ : Irr v m, ∃ S, HasSupport τ S := by
  refine m.strong_induction_on fun m ih τ => ?_
  obtain c | ⟨m₁, m₂, rfl, τ₁, τ₂, J⟩ := I.jacquet v m τ
  · obtain ⟨φ, hφ, x, h⟩ := I.globalise v m τ c
    exact ⟨_, .cusp ⟨m, τ.pos, φ, hφ⟩ x τ c h⟩
  · obtain ⟨S₁, h₁⟩ := ih m₁ (by have := τ₂.pos; omega) τ₁
    obtain ⟨S₂, h₂⟩ := ih m₂ (by have := τ₁.pos; omega) τ₂
    exact ⟨_, .step τ τ₁ τ₂ S₁ S₂ J h₁ h₂⟩
theorem eigen {g : Form K} {x} {τ : Irr v g.n} (h : IsShift g x τ) : Eigen g := let ⟨_, _, c, _⟩ := h; (s_model K _ _ _ _ _ c).1
theorem stable {L : Place v} (s : IsStandard L.μ L.ψ) {h : Form K} (e : Eigen h) : ∀ W ∈ model h L.ψ, IsWhittaker L.ψ W ∧ translates W ⊆ model h L.ψ := fun W hW => by
  have := (Pairs.models K v L s h e 1).2.2
  simp only [Pairs.mulShift_one'] at this
  refine ⟨(this W hW).1, ?_⟩
  by_cases z : W = 0
  · rintro _ ⟨ν, rfl⟩
    convert hW using 1
    ext g; simp [z, WhittakerRays.act]
  · exact ((this W hW).2.1 z).le
end GammaFactorStability₂
open GammaFactorStability₂

theorem s_gamma [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_gamma K := fun k R I v => by
  obtain ⟨L, s⟩ := Pairs.exists_standard' K
  have E := s_ends K k I.pairs.1 v (L v)
  refine ⟨exists_support I, fun f τ S hf hS => ⟨?_, fun D hD => (E D f 0 τ (s v) hD hf).2.1 _ _ rfl ?_, fun h Y e lt hY D hD =>
    ((E D f 0 τ (s v) hD hf).2.2 h _ e lt (hY f (eigen hf))).2 _ _ rfl ?_⟩⟩ <;> clear hf <;> generalize f.n = m at *
  · induction hS <;> simp [*]
  · induction hS with
    | cusp g x τ _ c => simpa using (E D g x τ (s v) hD c).1
    | step τ τ₁ τ₂ S₁ S₂ J _ _ a b => simpa using s_standardStep (L v) _ _ τ τ₁ τ₂ _ _ _ _ J a b
  · induction hS with
    | cusp g x τ _ c => simpa using ((E D g x τ (s v) hD c).2.2 h _ e lt (hY g (eigen c))).1
    | step τ τ₁ τ₂ S₁ S₂ J _ _ a b => simpa using s_pairsStep (L v) _ _ _ τ τ₁ τ₂ _ _ _ _ _ lt J (stable (s v) e) (a (by omega)) (b (by omega))

end GeneralLinearForms.Deligne
