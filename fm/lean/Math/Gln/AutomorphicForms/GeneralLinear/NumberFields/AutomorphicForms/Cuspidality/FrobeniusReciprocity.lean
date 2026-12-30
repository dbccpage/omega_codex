import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.BaseChangeInductionRules
open NumberField Filter
open RamanujanSelberg (Pl RealIsobaricSum Sat)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Mem

theorem s_recip : St_recip := fun ⟨_, _, _, _, _, P⟩ m => by
  refine ⟨fun K E _ _ _ _ _ => ?_, count⟩
  have wi : ∀ δ, IsWeaklyAutomorphic δ → IsWeaklyAutomorphic (automorphicInduction K E δ) := fun δ h => ((P.localTransfers K E).1 δ h).1
  have wr := fun γ h => ((P.localTransfers K E).2 γ h).1
  refine ⟨fun γ g => ?_, fun _ δ d => ⟨baseChange_automorphicInduction δ, ?_⟩, fun γ δ g d => ⟨wr γ g, wi δ d, pair_automorphicInduction_iff d (wr γ g), trace_automorphicInduction_baseChange γ⟩⟩
  · obtain ⟨ε, a, b, c⟩ := automorphicInduction_one_eq_one_add (K := K) (E := E) (wi _ (wa_of_cuspidal isCuspidalSystem_one))
    have n := pairing_res_res_eq_add (m K) a b g g (wr γ g) (wr γ g)
    have z : pr γ γ = 0 → pr (res E γ) (res E γ) = 0 := fun h => pairing_eq_zero_of_left_eventuallyEq_zero (wr γ g) (res_zero (K := K) (E := E) ▸ res_congr ((pairing_self_eq_zero_iff g).1 h))
    have p := pairing_pos_iff_exists_member a (cuspidalSum_hom (m K) g g)
    have s : ∀ α, Member α (automorphicInduction K E (ch 1)) ↔ α =ᶠ[cofinite] ch 1 ∨ Member α ε := fun α => by
      rw [← member_iff_of_isCuspidalSystem isCuspidalSystem_one, ← member_add (wa_of_cuspidal isCuspidalSystem_one) a]
      exact ⟨(member_congr · .rfl b), (member_congr · .rfl b.symm)⟩
    rw [isCuspidalSystem_iff_pairing_eq_one g, isCuspidalSystem_iff_pairing_eq_one (wr γ g)]
    refine ⟨fun h => ⟨by omega, fun α x y => ((s α).1 x).resolve_right fun x => ?_⟩, fun ⟨h, k⟩ => ?_⟩
    · have := p.2 ⟨α, x, y⟩
      omega
    · have := mt p.1 fun ⟨α, x, y⟩ => c (member_congr x (k α ((s α).2 (.inr x)) y) .rfl)
      omega
  · have w := wr _ (wi δ d)
    have n : pr (automorphicInduction K E δ) (automorphicInduction K E δ) = pr δ δ + ∑ σ ∈ Finset.univ.erase (1 : Gal(E/K)), pr δ (moved σ δ) := by
      rw [pairing_ai_eq_pairing_res d w, pairing_congr₂ d w .rfl (baseChange_automorphicInduction δ), pairing_sum_right _ _ d fun σ _ => cuspidalSum_moved σ d, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), moved_one]
    have z : pr δ δ = 0 → pr (automorphicInduction K E δ) (automorphicInduction K E δ) = 0 := fun h => by rw [pairing_ai_eq_pairing_res d w, pairing_eq_zero_of_left_eventuallyEq_zero w ((pairing_self_eq_zero_iff d).1 h)]
    rw [isCuspidalSystem_iff_pairing_eq_one (wi δ d)]
    refine ⟨fun h => ?_, fun ⟨h, k⟩ => ?_⟩
    · have c1 : pr δ δ = 1 := by omega
      have c := (isCuspidalSystem_iff_pairing_eq_one d).2 c1
      refine ⟨c, fun σ s => not_not.1 fun ne => ((pairing_pos_iff_of_cuspidal c (cuspidal_moved σ c)).2 s.symm).ne' ?_⟩
      exact Finset.sum_eq_zero_iff.1 (by omega : ∑ σ ∈ Finset.univ.erase (1 : Gal(E/K)), pr δ (moved σ δ) = 0) σ (by simpa using ne)
    · rw [n, pairing_self_of_cuspidal h, Nat.add_eq_left]
      refine Finset.sum_eq_zero fun σ s => ?_
      rw [pairing_of_cuspidal_eq_ite h (cuspidal_moved σ h), ite_eq_right fun e => (Finset.mem_erase.1 s).1 (k σ e.symm)]
end GeneralLinearForms.Cuspidal
