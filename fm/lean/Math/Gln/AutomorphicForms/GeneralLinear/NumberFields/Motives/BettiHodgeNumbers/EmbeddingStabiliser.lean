import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.PrimesBelow

open NumberField GaussianVarieties GaussianFoundations GaussianFoundations.Integers Filter Setting Ground

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers
open VarietiesAutomorphy Labels

theorem s_labels [Ground] (s : Scene) : s.St_labels := by
  intro K _ _ i
  refine ⟨?_, fun T T' m ρ a h c => ?_, fun k _ _ _ T m ρ a c => ⟨fun u h => c.1 u (congrArg (RingHom.comp · (algebraMap k K)) h), ?_⟩⟩
  · have h := s.fields K i
    obtain ⟨H, M, true, le⟩ := LanglandsGroupTheory.of_eventually_covers s.absolute h.eventually_codes
    obtain ⟨T, hT, ind⟩ := exists_stabiliser s i
    have sub : (H.artin h.factors h.fields).group ≤ T := by
      obtain ⟨Y, q, A, C, m, -⟩ := H.exists_lie one_ne_zero
      rw [H.group_eq h.factors h.fields C m]
      refine SteinbergRankThree.Weil.group_le C h.factors h.fields m (isOpen s i hT) <| ((likely_fixes s i).filter_mono most_le_likely).mono fun x val 𝔭 o u per pos => ?_
      have := val 𝔭 o.2 u per pos
      rw [LanglandsGroupTheory.primeDegree, o.1, ArithmeticFunction.cardFactors_apply_prime x.1.2, pow_one] at this
      exact (hT u).2 this
    have tr := LanglandsGroupTheory.Labels.isTrue_ofArtin (H.isTrue h.factors h.fields) true le
    revert sub tr
    change (LanglandsGroupTheory.Labels.ofArtin (H.isTrue h.factors h.fields) true le).group ≤ T → _
    generalize LanglandsGroupTheory.Labels.ofArtin (H.isTrue h.factors h.fields) true le = Λ
    intro sub tr
    have e : Λ.group = T := by
      have := Subgroup.relIndex_mul_index sub
      rw [ind, Λ.index, mul_eq_right₀ Module.finrank_pos.ne'] at this
      exact le_antisymm sub (Subgroup.relIndex_eq_one.1 this)
    refine ⟨Λ, e ▸ hT, fun m ρ a => ⟨fun c => ?_, fun c => ⟨fun u k => e ▸ (hT u).2 k, ?_⟩⟩⟩
    · filter_upwards [exists_over i ((c.2.and tr).and (LanglandsGroupTheory.likely_isFrobenius s.N)), Λ.eventually_conj ρ Motives.Local.noSmall_unitary] with w ⟨x, o, ⟨c, t⟩, ⟨θ, per, pos⟩, _⟩ conj u' f'
      obtain ⟨u, hu, e⟩ := c w o θ per pos
      obtain ⟨u₁, hu₁, f⟩ := t w o θ per pos
      obtain rfl : u = u₁ := Subtype.ext (hu.trans hu₁.symm)
      obtain ⟨g, c⟩ := conj u u' f f'
      rw [c, ← e, map_mul, Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_left]
    · filter_upwards [tr, tendsto_fst_likely.eventually (Maass.Legs.eventually_primesAbove.2 c)] with x t c w o θ per pos
      obtain ⟨u, hu, f⟩ := t w o θ per pos
      exact ⟨u, hu, c w o.mem u f⟩
  · have sub : T' ≤ T := fun u k => c.1 u ((h u).1 k)
    refine ⟨ρ.comp ⟨Subgroup.inclusion sub, continuous_inclusion sub⟩, ⟨fun u => (h u).2, ?_⟩, fun u => ⟨sub u.2, rfl⟩⟩
    filter_upwards [c.2, likely_fixes s i] with x c f w o θ per pos
    obtain ⟨⟨_, m⟩, rfl, e⟩ := c w o θ per pos
    exact ⟨⟨_, (h _).2 (f w o θ per pos)⟩, rfl, e⟩
  · filter_upwards [c.2, likely_under (k := k) i] with x c un w o θ per pos
    obtain ⟨u, hu, e⟩ := c _ (un w o) θ per pos
    refine ⟨u ^ w.asIdeal.inertiaDeg (𝓞 k), ?_, ?_⟩
    · rw [primeDegree_under (k := k), pow_mul, ← hu]; rfl
    · rw [map_pow, roots_pow, e]; rfl

end GeneralLinearForms.Link.BettiHodgeNumbers
