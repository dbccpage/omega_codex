import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.LargeTorelliMembersAtTwo
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.TorelliLifts
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.BlichfeldtMonomialArgument
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedSurfaceGroups

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Lines

theorem membersHaveNoLine [Forms.Rigidity.RiemannExistence] (tate : AnabelianReciprocityLaw.DeRham.AxSenTate 2)
    (fillings : LevelsHaveFillings 2) (vanish : SmallMagnusInvariantsVanishGenerically₂ 2) : MembersHaveNoLine 2 := by
  intro D J _ _ _ _ _ z C hD
  obtain ⟨k, x, -, free⟩ := hD.exists_isFreeBasis
  filter_upwards [fillings D J z C hD, eventually_forall_le_atBot.2 (hD.eventually_mul_card_cusps_le_index 2)] with U₀ ⟨A, g, hg, hQ⟩ few
  have : Nonempty (OpenNormalSubgroup A.Q) := ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨V₁, large⟩ := eventually_atBot.1 (eventually_isLargeAt tate A.Y hg hQ)
  obtain ⟨U₁, le₁, cusps, completes⟩ := Lines.exists_level A V₁
  refine ⟨U₁, cusps, fun U le cusps => ?_⟩
  obtain ⟨V, hV, q, h⟩ := completes U le cusps
  obtain ⟨θ, hθ, ne, large⟩ := large V hV
  obtain ⟨T, nonempty, card, mem, hT⟩ := few U (le.trans le₁)
  obtain ⟨n, hn, line⟩ := exists_exponent C hD U
  obtain ⟨M, hM, lifts⟩ := h.exists_hasNoInvariants hθ large hn
  have bound := hM.finrank_le h.isQuotientMap lifts (h.apply_eq_zero mem hT)
  have lt : T.card < U.toSubgroup.index := by have := nonempty.card_pos; omega
  exact (vanish D k x U (powerCommutators n (C.torelli U)) (θ.comp q) free
    (fun α hα => ⟨C.continuous_of_mem_monodromy (powerCommutators_le hα).1, (powerCommutators_le hα).2⟩)
    conj_mem_powerCommutators (hθ.preimage h.isQuotientMap.continuous)
    (mt (MonoidHom.cancel_right (g₂ := 1) h.isQuotientMap.surjective).1 ne) (bound.1.trans_lt lt) (bound.2.trans_lt lt)).mp line

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
