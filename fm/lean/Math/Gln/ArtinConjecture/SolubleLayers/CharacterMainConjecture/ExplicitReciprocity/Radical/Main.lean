import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Radical.MonomialTimesUnit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {U : Unif p K} {N j : ℕ}

theorem Mul.mem_radical {L : Cover p K (Fin 1)} {G : Cover p K (Fin (j + 1))} {G' : Cover p K (Fin (j + 2))}
    (m : Mul L G G') (hL : L.IsShift U) (hG : G.IsShift U) (i : Fin (j + 1)) :
    (L.D.prod G.D).var (CompletedUnramifiedIntegers p K) (.inl 0) 1 * (L.D.prod G.D).var (CompletedUnramifiedIntegers p K) (.inr i) 1 ∈
      ((G'.D.defIdeal (CompletedUnramifiedIntegers p K)).map m.mor.hom).radical := RadicalValuativeCriterion.mul_radical m hL hG 0 i

theorem Tower.isShift (T : Tower U N) (h : j < N) : (T.G j h.le).IsShift U := 
  RadicalValuativeCriterion.isShift (T.isStd j h) fun x hx => by
    obtain ⟨v, hv⟩ := T.exists_bases
    obtain ⟨I⟩ : Nonempty (Fin (j + 2) ↪ Emb p K) :=
      Function.Embedding.nonempty_of_card_le (by rw [card_emb, T.rank, Fintype.card_fin]; omega)
    have b := hv j h.le _ (I.injective.comp (Fin.succ_injective _))
    obtain ⟨a, rfl⟩ := b.zeros.exists_eq fun i => hx _
    have := hx (I 0)
    rw [Cover.q_smul, mul_eq_zero_iff_right (b.ne _ (by simp)), map_eq_zero] at this
    rw [this, zero_smul]

theorem Tower.rad_unit (T : Tower U N) {u : K} (hu : ‖u‖ = 1) (x) :
    (T.G 0 N.zero_le).D.rad (u • x) = (T.G 0 N.zero_le).D.rad x := RadicalValuativeCriterion.rad_unit (T.isShift T.pos) hu x

end ArtinSoluble.C.Rec
