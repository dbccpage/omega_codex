import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace SplitLc
open BoundedParameterInverseRoots
theorem pure_sum (B : IsBijection par) {n m m'} (h : m + m' = n) (π : Irr v n) {τ : Irr v m} {τ' : Irr v m'} {x : ℝ} (c : Slopes (par τ) {x}) (c' : Slopes (par τ') {x})
    (e : par π = par τ + par τ') : π.Embeds h τ τ' := by
  obtain ⟨π₀, i⟩ := π.exists_twist (-x)
  obtain ⟨σ, j⟩ := τ.exists_twist (-x)
  obtain ⟨σ', k⟩ := τ'.exists_twist (-x)
  rw [ParameterBijection.slopes_single, ← B.twist _ _ _ j, ← B.tempered] at c
  rw [ParameterBijection.slopes_single, ← B.twist _ _ _ k, ← B.tempered] at c'
  exact ParameterBijection.embeds_twist ((B.sum h π₀ σ σ' c c').2 (by rw [B.twist _ _ _ i, B.twist _ _ _ j, B.twist _ _ _ k, e, mul_add])) i.absPow_neg j.absPow_neg k.absPow_neg
end SplitLc

theorem c_split [Footing] (H : Ctx L R a ε par) : St_split par := fun n π => by
  have B := H.built.bijection
  obtain ⟨x, c | ⟨m, m', h, τ, τ', c⟩⟩ := (s_langlands L).datum n π
  swap
  · obtain ⟨d, d', e⟩ := BijectionDeterminantsTwists.datum H.built c
    exact .inr ⟨m, m', h, τ, τ', x, c.2.2, e, d, .inr d', fun _ _ _ => (s_pairing L).2 n m m' h π _ x τ τ' _ _ c⟩
  rw [(H.built.slopes n π x).1, ParameterBijection.slopes_single] at c
  by_cases i : Irred (nu (-x) * par π)
  · obtain ⟨σ, j⟩ := π.exists_twist (-x)
    exact .inl ⟨σ, x, (B.discrete σ).2 (B.twist _ _ _ j ▸ i), by simpa using j.absPow_neg⟩
  have one {k} (σ : Irr v k) := ParameterSlopeDecomposition.param_one (B.parameter σ)
  have z : nu (-x) * par π ≠ 0 := fun e => by simpa [BoundedParameterInverseRoots.nu_one, one, π.pos.ne'] using congrFun e 1
  simp only [Cuspidal.UnitaryCharacterTheory.atom c, not_and, not_forall, not_or] at i
  obtain ⟨ψ, b, b', j, j'⟩ := i z
  have ex {φ : CompletionLanglandsSubgroup t → ℂ} (b : Eff φ) (j : φ ≠ 0) : ∃ (m : ℕ) (τ : Irr v m), par τ = nu x * φ := by
    obtain ⟨m, b⟩ := b
    exact ⟨m, B.surjective _ (Nat.pos_of_ne_zero fun e => j (Cuspidal.eq_zero_of_isChar (e ▸ b))) (ParameterSlopeDecomposition.param_twist _ (ParameterSlopeDecomposition.param_of_isChar b))⟩
  obtain ⟨m, τ, k⟩ := ex b j
  obtain ⟨m', τ', k'⟩ := ex b' (sub_ne_zero.2 (Ne.symm j'))
  have e : par π = par τ + par τ' := by rw [k, k', ← mul_add, add_sub_cancel, BoundedParameterInverseRoots.nu_mul_neg]
  have h : m + m' = n := by
    have := congrFun e 1
    rw [Pi.add_apply, one, one, one] at this
    exact_mod_cast this.symm
  have s : Slopes (par τ) {x} := k ▸ ParameterSlopeDecomposition.slopes_single rfl b
  have s' : Slopes (par τ') {x} := k' ▸ ParameterSlopeDecomposition.slopes_single rfl b'
  refine .inr ⟨m, m', h, τ, τ', x, SplitLc.pure_sum B h π s s' e, e, s, .inl s', fun π₁ σ σ' d₀ d d' => ?_⟩
  have D {k} {π π' : Irr v k} := ContragredientDual.par_dual H.set H.built π π'
  refine SplitLc.pure_sum B _ π₁ (x := -x) (D d' ▸ ContragredientDual.slopes_inv s' (by simp)) (D d ▸ ContragredientDual.slopes_inv s (by simp)) ?_
  rw [D d₀, D d, D d', e, add_comm]; rfl

end GeneralLinearForms.LocalBijection
