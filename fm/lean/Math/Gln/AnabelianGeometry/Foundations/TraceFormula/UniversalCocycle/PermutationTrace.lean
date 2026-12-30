import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.FixedPointTrace
import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.CentralizerCount

noncomputable section
namespace PadicSections
namespace G

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.ConjugationTraceFormula PadicSections.G.FunLeftTrace PadicSections.G.SemidirectCentralizerCount

theorem permRep_inv_eq_funLeft {l : ℕ} [Fact l.Prime] {Q : Type} [Group Q] (a : Q ≃* Q) (q : Q) :
    permRep ℤ_[l] a (sSig Q a * SemidirectProduct.inl q)⁻¹ =
      LinearMap.funLeft ℤ_[l] ℤ_[l] (fun c => a (q * c)) := by
  have hg : ∀ f : Q → ℤ_[l], permRep ℤ_[l] a (sSig Q a * SemidirectProduct.inl q)
      (LinearMap.funLeft ℤ_[l] ℤ_[l] (fun c => a (q * c)) f) = f := by
    intro f
    rw [map_mul, Module.End.mul_apply]
    have h1 : permRep ℤ_[l] a (sSig Q a) = ((trA a : (Q → ℤ_[l]) ≃ₗ[ℤ_[l]] (Q → ℤ_[l])) : (Q → ℤ_[l]) →ₗ[ℤ_[l]] (Q → ℤ_[l])) :=
      mkRep_one _ _ _
    have h2 : permRep ℤ_[l] a (SemidirectProduct.inl q) = lt1 ℤ_[l] Q q := mkRep_inl _ _ _ q
    rw [h1, h2]
    ext c
    simp
  ext f : 1
  conv_lhs => rw [← hg f]
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem StDp_holds : PadicSections.G.SemidirectIntRepresentation.StDp := by
  classical
  intro l _ Q _ _ a γ
  obtain ⟨_, q, rfl⟩ := γ
  show LinearMap.trace ℤ_[l] (Q → ℤ_[l]) (permRep ℤ_[l] a (sSig Q a * SemidirectProduct.inl q)⁻¹) = _
  rw [permRep_inv_eq_funLeft, trace_funLeft, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    card_fix]
  by_cases h : ∃ t : Q, t * a q = a t
  · rw [if_pos h, if_pos ((exists_iff a q).mpr h)]
    have := card_cent_semidirectProduct_eq a q
    rw [← this]
  · rw [if_neg h, if_neg (fun h' => h ((exists_iff a q).mp h'))]
    simp

end G
end PadicSections
