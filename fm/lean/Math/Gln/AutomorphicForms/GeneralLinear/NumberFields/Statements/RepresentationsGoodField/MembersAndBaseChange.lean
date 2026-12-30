import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Members
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.BaseChangeInductionRules
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.GoodField₂.MembersBaseChange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.Mem
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem memApi (mul : ∀ γ δ : Sys K, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → IsWeaklyAutomorphic fun v => ten (γ v) (δ v)) : CuspidalMembershipRules K := by
  refine ⟨isCuspidalSystem_one, fun γ => ⟨⟨fun h => ⟨wa_of_cuspidal h, pairing_self_of_cuspidal h ▸ pair_pairing (wa_of_cuspidal h) (wa_of_cuspidal h)⟩, fun h => (isCuspidalSystem_iff_pairing_eq_one h.1).2 (pairing_eq_of_pair h.2)⟩, fun Y h => ?_⟩,
    fun γ δ h h' => ⟨_, pair_pairing h h', pair_symm (pair_pairing h h'), pairing_pos_iff_exists_member h h', pairing_of_cuspidal_eq_ite⟩, fun γ h => ?_,
    fun γ δ h h' => ⟨NoTransfers.weaklyAutomorphic_conj h, mul γ δ h h', eq_of_tr h h'⟩⟩
  · obtain ⟨c, a, b⟩ := of_has h
    have := isCuspidalSystem_sum_iff_card_eq_one Finset.univ c fun i _ => ⟨_, a i⟩
    rw [Finset.card_fin] at this
    exact this.symm.trans ⟨(isCuspidalSystem_congr · b.symm), (isCuspidalSystem_congr · b)⟩
  · obtain ⟨r, c, a, b⟩ := fam h
    refine ⟨Finset.univ.val.map c, by simpa using a, b.symm, fun α => Iff.trans ⟨(member_congr · .rfl b), (member_congr · .rfl b.symm)⟩ ?_⟩
    simp [member_sum _ c fun i _ => wa_of_cuspidal (a i), member_iff_of_isCuspidalSystem (a _)]

theorem products (m : CuspidalMembershipRules K) (γ γ' : Sys K) (c : IsCuspidalSystem γ) (c' : IsCuspidalSystem γ') :
    (IsCuspidalSystem fun v => ten (γ v) (γ' v)) ↔ ∀ α, Member α (Cuspidal.tensorDualSystem γ) → Member α (Cuspidal.tensorDualSystem γ') → α =ᶠ[cofinite] ch 1 := by
  have o : IsWeaklyAutomorphic (ch 1 : Sys K) := wa_of_cuspidal isCuspidalSystem_one
  have sp (γ : Sys K) (c : IsCuspidalSystem γ) : ∃ ε, IsWeaklyAutomorphic ε ∧ Cuspidal.tensorDualSystem γ =ᶠ[cofinite] ch 1 + ε ∧ pr (ch 1) ε = 0 ∧ ∀ α, Member α ε ↔ Member α (Cuspidal.tensorDualSystem γ) ∧ ¬ α =ᶠ[cofinite] ch 1 := by
    have w := cuspidalSum_hom m (wa_of_cuspidal c) (wa_of_cuspidal c)
    have p := (pairing_one_hom (wa_of_cuspidal c) (wa_of_cuspidal c)).trans (pairing_self_of_cuspidal c)
    obtain ⟨-, ε, a, b⟩ := (member_iff isCuspidalSystem_one w).2 (by omega)
    rw [pairing_congr₂ o w .rfl b, pairing_add_right₅ o o a, pairing_self_of_cuspidal isCuspidalSystem_one] at p
    refine ⟨ε, a, b, by omega, fun α => ⟨fun h => ⟨member_congr ((member_add o a).2 (.inr h)) .rfl b.symm, fun k => ?_⟩,
      fun h => ((member_add o a).1 (member_congr h.1 .rfl b)).resolve_left fun k => h.2 ((member_iff_of_isCuspidalSystem isCuspidalSystem_one).1 k)⟩⟩
    have := (member_iff isCuspidalSystem_one a).1 (member_congr h k .rfl)
    omega
  obtain ⟨ε, a, b, p, h⟩ := sp γ c
  obtain ⟨ε', a', b', p', h'⟩ := sp γ' c'
  have w := (m.ring γ γ' (wa_of_cuspidal c) (wa_of_cuspidal c')).2.1
  have t (v) : LanglandsGroupStatements.tr (fun v => ten (γ v) (γ' v)) v = LanglandsGroupStatements.tr γ v * LanglandsGroupStatements.tr γ' v := by
    simpa [hom, cj, LanglandsGroupStatements.tr, map_multiset_sum] using tr_hom γ (cj γ') v
  rw [isCuspidalSystem_iff_pairing_eq_one w, pairing_eq_of_tr_mul_conj_eq (γ' := Cuspidal.tensorDualSystem γ) (δ' := Cuspidal.tensorDualSystem γ') w w (.of_forall fun v => by simp only [t, endo_eq, tr_hom, map_mul, Complex.conj_conj]; ring),
    ← pairing_congr₂ (o.add a) (o.add a') b.symm b'.symm, pairing_add_left₆ o a (o.add a'), pairing_add_right₅ o o a', pairing_add_right₅ a o a', pairing_self_of_cuspidal isCuspidalSystem_one, pairing_comm₄ ε, p, p',
    show 1 + 0 + (0 + pr ε ε') = 1 ↔ ¬ 0 < pr ε ε' by omega, pairing_pos_iff_exists_member a a']
  simp only [h, h']
  exact ⟨fun k α x y => by_contra fun n => k ⟨α, ⟨x, n⟩, y, n⟩, fun k ⟨α, x, y⟩ => x.2 (k α x.1 y.1)⟩

theorem anyBase (m : CuspidalMembershipRules K) (wi : IsWeaklyAutomorphic (automorphicInduction K E (ch 1))) (wr : ∀ γ : Sys K, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (res E γ)) : AnyBase K E := fun γ g => by
  obtain ⟨ε, a, b, c⟩ := automorphicInduction_one_eq_one_add wi
  have n := pairing_res_res_eq_add m a b g g (wr γ g) (wr γ g)
  have z : pr γ γ = 0 → pr (res E γ) (res E γ) = 0 := fun h => pairing_eq_zero_of_left_eventuallyEq_zero (wr γ g) (res_zero (K := K) (E := E) ▸ res_congr ((pairing_self_eq_zero_iff g).1 h))
  have p := pairing_pos_iff_exists_member a (cuspidalSum_hom m g g)
  have s : ∀ α, Member α (automorphicInduction K E (ch 1)) ↔ α =ᶠ[cofinite] ch 1 ∨ Member α ε := fun α => by
    rw [← member_iff_of_isCuspidalSystem isCuspidalSystem_one, ← member_add (wa_of_cuspidal isCuspidalSystem_one) a]
    exact ⟨(member_congr · .rfl b), (member_congr · .rfl b.symm)⟩
  rw [isCuspidalSystem_iff_pairing_eq_one g, isCuspidalSystem_iff_pairing_eq_one (wr γ g)]
  refine ⟨fun h => ⟨by omega, fun α x y => ((s α).1 x).resolve_right fun x => ?_⟩, fun ⟨h, k⟩ => ?_⟩
  · have := p.2 ⟨α, x, y⟩
    omega
  · have := mt p.1 fun ⟨α, x, y⟩ => c (member_congr x (k α ((s α).2 (.inr x)) y) .rfl)
    omega
end MembersBaseChange

theorem s_mem [Footing] : St_mem := fun F _ _ g => by
  obtain ⟨-, R, A, -, h⟩ := Footing.fields
  have L := (h F g).1
  have m := MembersBaseChange.memApi fun γ δ a b => (L.parameters.1.mul γ δ a b).1
  exact ⟨m, MembersBaseChange.products m, fun E _ _ _ e => MembersBaseChange.anyBase m (L.parameters.1.zeta E).1 fun γ a => (L.baseChange E e γ a).1⟩

end GeneralLinearForms.MainStatements₂.GoodField₂
