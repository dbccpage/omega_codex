import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Proofs₂.TestFunctionExistence
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground

theorem main : DeepCharacterPlaceSetExists := by
  intro k _ _ S
  set M₀ : ℕ := 2 * ∏ v ∈ S, Ideal.absNorm v.asIdeal with hM
  have hpos : ∀ v : Pl k, 0 < Ideal.absNorm v.asIdeal := fun v => by
    refine Nat.pos_of_ne_zero fun h => ?_
    exact v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hP : 0 < ∏ v ∈ S, Ideal.absNorm v.asIdeal := Finset.prod_pos fun v _ => hpos v
  have hM0 : (M₀ : 𝓞 k) ≠ 0 := by
    have : M₀ ≠ 0 := by rw [hM]; omega
    exact_mod_cast this
  have hfin : {v : Pl k | (M₀ : 𝓞 k) ∈ v.asIdeal}.Finite := by
    have h1 := Ideal.finite_factors (R := 𝓞 k) (I := Ideal.span {(M₀ : 𝓞 k)}) (by simpa using hM0)
    refine h1.subset fun v hv => ?_
    show v.asIdeal ∣ Ideal.span {(M₀ : 𝓞 k)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hv
  refine ⟨M₀, hfin.toFinset, ⟨by rw [hM]; omega, fun v => by simp⟩, fun v hv => ?_⟩
  rw [Set.Finite.mem_toFinset]
  show (M₀ : 𝓞 k) ∈ v.asIdeal
  have h2 : Ideal.absNorm v.asIdeal ∣ M₀ := (Finset.dvd_prod_of_mem (fun v : Pl k => Ideal.absNorm v.asIdeal) hv).mul_left 2
  obtain ⟨c, hc⟩ := h2
  rw [hc]
  push_cast
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem v.asIdeal)

end GeneralLinearForms.Proofs₂.TestFunctionExistence
