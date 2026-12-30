import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps

open scoped Classical

namespace GeneralLinearForms.Least

theorem s_cyc : St_cyc := by
  intro n z U hz h1 hT
  by_contra hU
  let T : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ := LinearMap.pi fun a => z a • LinearMap.proj a - ∑ b < a, LinearMap.proj b
  have hTa : ∀ c a, T c a = z a * c a - ∑ b < a, c b := fun c a => by simp [T]
  have hW : ∀ φ ∈ U.dualAnnihilator, T.dualMap φ ∈ U.dualAnnihilator := fun φ hφ => by
    rw [Submodule.mem_dualAnnihilator] at hφ ⊢
    exact fun c hc => hφ _ (by rw [funext (hTa c)]; exact hT c hc)
  haveI : Nontrivial U.dualAnnihilator := Submodule.nontrivial_iff_ne_bot.2 fun h => hU (by simpa using h)
  obtain ⟨s, hs⟩ := Module.End.exists_eigenvalue (T.dualMap.restrict hW)
  obtain ⟨⟨φ, hφ⟩, hv⟩ := hs.exists_hasEigenvector
  have he : ∀ c, φ (T c) = s * φ c := fun c => congrArg (fun ψ : U.dualAnnihilator => ψ.1 c) hv.apply_eq_smul
  set y : Fin n → ℂ := fun b => φ (Pi.single b 1) with hy
  have hφy : ∀ c, φ c = ∑ a, c a * y a := fun c => by
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, hy]; congr 2; funext b; simp [Pi.single_apply, eq_comm]
  have h0 : ∑ a, y a = 0 := by simpa [hφy] using (Submodule.mem_dualAnnihilator _).1 hφ 1 h1
  have key : ∀ b, z b * y b - ∑ a, (if b < a then y a else 0) = s * y b := fun b => by
    rw [← show φ (T (Pi.single b 1)) = s * y b from he _, hφy]
    simp [hTa, sub_mul, Pi.single_apply]
  let S := Finset.univ.filter fun a => y a ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    refine hv.2 (Subtype.ext (LinearMap.ext fun c => ?_))
    have : ∀ a, y a = 0 := by simpa [S, Finset.filter_eq_empty_iff] using h
    simp [hφy, this]
  have hi : y (S.min' hS) ≠ 0 := by simpa [S] using S.min'_mem hS
  have hj : y (S.max' hS) ≠ 0 := by simpa [S] using S.max'_mem hS
  have hlo : ∀ a < S.min' hS, y a = 0 := fun a ha => by_contra fun h => (S.min'_le a (by simpa [S] using h)).not_gt ha
  have hhi : ∀ a > S.max' hS, y a = 0 := fun a ha => by_contra fun h => (S.le_max' a (by simpa [S] using h)).not_gt ha
  have hle := S.min'_le_max' hS
  generalize S.min' hS = i at *
  generalize S.max' hS = j at *
  have e1 : z j = s := mul_right_cancel₀ hj (by
    rw [← key j, Finset.sum_eq_zero fun a _ => by split_ifs with h; exacts [hhi a h, rfl], sub_zero])
  have e2 : z i + 1 = s := mul_right_cancel₀ hi (by
    have : ∑ a, y a = ∑ a, ((if i < a then y a else 0) + if a = i then y a else 0) := Finset.sum_congr rfl fun a _ => by
      rcases lt_trichotomy a i with h | rfl | h
      · simp [hlo a h]
      · simp
      · simp [h, h.ne']
    rw [h0, Finset.sum_add_distrib, Finset.sum_ite_eq'] at this
    simp only [Finset.mem_univ, if_true] at this
    linear_combination key i - this)
  rcases hle.lt_or_eq with h | rfl
  · exact hz i j h (e2.trans e1.symm)
  · simp [← e1] at e2

end GeneralLinearForms.Least
