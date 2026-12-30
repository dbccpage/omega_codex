import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WeakProductsAndTheta

open NumberField IsDedekindDomain RamanujanSelberg Filter Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseWeightsBasic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse

theorem main : CofinalWeakProductsExist := by
  intro h0 F _ _ _ S
  set N : ℕ := ∏ v ∈ S, Ideal.absNorm v.asIdeal with hN
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hNc : ((N : ℕ) : 𝓞 F) ≠ 0 := by exact_mod_cast hN0
  have hI : Ideal.span {((N : ℕ) : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hNc
  have hfin : {v : Pl F | ((N : ℕ) : 𝓞 F) ∈ v.asIdeal}.Finite := by
    refine (Ideal.finite_factors hI).subset fun v hv => ?_
    exact Ideal.dvd_span_singleton.2 hv
  refine ⟨hfin.toFinset, fun v hv => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    show ((N : ℕ) : 𝓞 F) ∈ v.asIdeal
    have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem _
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : Pl F => Ideal.absNorm v.asIdeal) hv
    rw [hN, hc]; push_cast
    exact Ideal.mul_mem_right _ _ h1
  · refine (h0 F).2 (fun _ h1 _ => h1 F (Or.inl inferInstance)) _ ⟨N, hN0, Or.inl inferInstance, fun v => ?_⟩
    rw [Set.Finite.mem_toFinset]; rfl

end GeneralLinearForms.Proofs₂.ConverseWeightsBasic
