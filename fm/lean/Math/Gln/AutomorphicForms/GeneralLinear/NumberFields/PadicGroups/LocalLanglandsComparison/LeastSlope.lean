import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopesAndTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopeDecomposition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CharacterLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.LocallyCompact

open NumberField RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open GeneralLinearForms.Local GeneralLinearForms.LocalBijection GeneralLinearForms.Cuspidal ParameterBijection BoundedParameterInverseRoots

namespace Split
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n : ℕ} {φ ψ ψ' : CompletionLanglandsSubgroup t → ℂ} {S T : Set ℝ} {par : Map v t}

theorem least (h : Slopes φ S) (z : φ ≠ 0) : ∃ x ∈ S, ∃ ψ ψ', ψ ≠ 0 ∧ Slopes ψ {x} ∧ Slopes ψ' (S ∩ Set.Ioi x) ∧ φ = ψ + ψ' := by
  obtain ⟨a, s, e, rfl⟩ := h
  obtain ⟨x, m, le⟩ := a.support.exists_min_image id (Finsupp.support_nonempty_iff.2 fun k => z (by simp [k]))
  refine ⟨x, s m, nu x * a x, total (a.erase x), fun k => Finsupp.mem_support_iff.1 m (by rw [← nu_neg_mul x (a x), k, mul_zero]), slopes_single.2 (by rw [nu_neg_mul]; exact e x),
    ⟨_, fun y k => ?_, fun y => ?_, rfl⟩, (Finsupp.add_sum_erase a x _ m).symm⟩
  · rw [Finsupp.support_erase, Finset.mem_coe, Finset.mem_erase] at k
    exact ⟨s k.2, (le y k.2).lt_of_ne k.1.symm⟩
  · rw [Finsupp.erase_apply]
    split_ifs
    exacts [eff_zero, e y]

theorem parts (H : St_slopes t) (b : IsBijection par) (π : Irr v n) (h : Slopes ψ S) (h' : Slopes ψ' T) (z : ψ ≠ 0) (z' : ψ' ≠ 0) (e : par π = ψ + ψ') :
    ∃ (m m' : ℕ) (_ : m + m' = n) (τ : Irr v m) (τ' : Irr v m'), par τ = ψ ∧ par τ' = ψ' := by
  obtain ⟨m, k, u⟩ := slopes_rank H h z
  obtain ⟨m', k', u'⟩ := slopes_rank H h' z'
  obtain ⟨τ, f⟩ := b.surjective ψ k u
  obtain ⟨τ', f'⟩ := b.surjective ψ' k' u'
  exact ⟨m, m', Nat.cast_injective (R := ℂ) ((ParameterSlopeDecomposition.param_one (ParameterSlopeDecomposition.param_add u u')).symm.trans (ParameterSlopeDecomposition.param_one (e ▸ b.parameter π))), τ, τ', f, f'⟩
end Split
open Split

theorem s_split : St_split := by
  intro K _ _ p t v par hp b n π
  have adl : RankinSelbergDefinitions.AdeleTopologyProperties K := Proofs₂.AdeleRingTopology.main K
  have H := s_slopes hp
  refine ⟨((H.1 n _).1 (b.parameter π)).2, fun S hS => ?_⟩
  have ne (π : Irr v n) : par π ≠ 0 := fun k => π.pos.ne' (Nat.cast_eq_zero (R := ℂ).1 ((ParameterSlopeDecomposition.param_one (b.parameter π)).symm.trans (congrFun k 1)))
  obtain ⟨x, m, ψ, ψ', z, h, h', e⟩ := least hS (ne π)
  refine ⟨x, m, ?_⟩
  by_cases z' : ψ' = 0
  ·
    rw [z', add_zero] at e
    have tw {n} (σ : Irr v n) (k : Slopes (par σ) {x}) : ∃ σ₀ : Irr v n, σ₀.Twist σ (absPow x) ∧ σ₀.Tempered ∧ par σ₀ = nu (-x) * par σ :=
      have ⟨σ₀, u⟩ := σ.exists_twist (-x)
      ⟨σ₀, by simpa using twist_symm u, (b.tempered _).2 (b.twist _ _ _ u ▸ slopes_single.1 k), b.twist _ _ _ u⟩
    obtain ⟨π₀, u, c, f⟩ := tw π (e ▸ h)
    obtain ⟨δ, i, d⟩ := ((b.tempered _).1 c).exists_le (ne π₀)
    by_cases w : par π₀ - δ = 0
    · exact .inl ⟨π₀, (b.discrete _).2 (sub_eq_zero.1 w ▸ i), u⟩
    have nz {φ : CompletionLanglandsSubgroup t → ℂ} (k : φ ≠ 0) : nu x * φ ≠ 0 := fun j => k (by rw [← nu_neg_mul x φ, j, mul_zero])
    have s : par π = nu x * δ + nu x * (par π₀ - δ) := by rw [← mul_add, add_sub_cancel, f, nu_mul_neg]
    have k := ParameterSlopeDecomposition.slopes_single (Set.mem_singleton x) i.1
    have k' := ParameterSlopeDecomposition.slopes_single (Set.mem_singleton x) d
    obtain ⟨l, l', r, τ, τ', g, g'⟩ := parts H b π k k' (nz (UnitaryCharacterTheory.ne_zero i)) (nz w) s
    rw [← g] at k s; rw [← g'] at k' s
    obtain ⟨σ, a, a₁, a₂⟩ := tw τ k
    obtain ⟨σ', a', a₁', a₂'⟩ := tw τ' k'
    exact .inr ⟨l, l', r, τ, τ', embeds_twist ((b.sum r π₀ σ σ' a₁ a₁').2 (by rw [f, a₂, a₂', s, mul_add])) u a a', s, k, slopes_mono k' (by simpa)⟩
  · obtain ⟨l, l', r, τ, τ', rfl, rfl⟩ := parts H b π h h' z z' e
    exact .inr ⟨l, l', r, τ, τ', (b.langlands r π τ τ' x h (slopes_mono h' Set.inter_subset_right)).2 e, e, h,
      slopes_mono h' (Set.inter_subset_inter_right _ Set.Ioi_subset_Ici_self)⟩

end GeneralLinearForms.LocalLanglandsComparisonSteps
