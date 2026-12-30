import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.RankOneOverring

noncomputable section

namespace PadicSections
namespace G

open Cardinal

theorem existsRankOneCoarsening_holds : ExistsRankOneCoarsening := by
  intro p hp k₁ _ _ _ hs0 O hO
  obtain ⟨s, hs⟩ := hs0
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k₁ := ZMod.algebra k₁ p
  haveI hch : ∀ V : ValuationSubring k₁, CharP V p := fun V =>
    (CharP.charP_iff_prime_eq_zero hp).2 (Subtype.ext (by simp))
  letI inst : ∀ V : ValuationSubring k₁, Algebra (ZMod p) V := fun V => ZMod.algebra V p
  haveI hA : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (s : Set k₁)) k₁ :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1
      ((isAlgebraic_intermediateField_iff_subfield _ _ (mem_adjoin_zmod_iff_mem_subfield_closure p _)).2 hs)
  have hB := Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod p) (s : Set k₁)
  rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset] at hB
  have hstep : ∀ V : ValuationSubring k₁, V ≠ ⊤ →
      Algebra.trdeg (ZMod p) (IsLocalRing.ResidueField V) < ℵ₀ ∧
      Algebra.trdeg (ZMod p) (IsLocalRing.ResidueField V) ≤ s.card := by
    intro V hV
    have h1 := trdeg_residueField_add_one_le p V hV
    have h2 : Algebra.trdeg (ZMod p) (IsLocalRing.ResidueField V) ≤ s.card :=
      le_self_add.trans (h1.trans hB)
    exact ⟨h2.trans_lt Cardinal.natCast_lt_aleph0, h2⟩
  let f : ValuationSubring k₁ → ℕ := fun V => (Algebra.trdeg (ZMod p) (IsLocalRing.ResidueField V)).toNat
  let S : Set ℕ := f '' {V | O ≤ V ∧ V ≠ ⊤}
  have hSne : S.Nonempty := ⟨_, O, ⟨le_rfl, hO⟩, rfl⟩
  have hSbd : BddAbove S := ⟨s.card, by
    rintro _ ⟨V, ⟨-, hV⟩, rfl⟩
    exact cardinal_toNat_le_of_le_natCast (hstep V hV).2⟩
  obtain ⟨O₁, ⟨hOO₁, hO₁⟩, hf⟩ := Nat.sSup_mem hSne hSbd
  have hmax : ∀ V : ValuationSubring k₁, O₁ ≤ V → V ≠ ⊤ → V = O₁ := by
    intro V hle hV
    by_contra hne
    have hlt := trdeg_residueField_lt p O₁ V hle (Ne.symm hne) (hstep V hV).1
    have h1 := cardinal_toNat_lt_of_lt_aleph0 hlt (hstep V hV).1
    have h2 : f V ≤ sSup S := le_csSup hSbd ⟨V, ⟨hOO₁.trans hle, hV⟩, rfl⟩
    have h3 : f O₁ = sSup S := hf
    change f O₁ < f V at h1
    omega
  have hbelow : ∀ V : ValuationSubring k₁, O ≤ V → V ≠ ⊤ → V ≤ O₁ := by
    intro V hV hVt
    rcases valuationSubring_le_total_of_le O V O₁ hV hOO₁ with h | h
    · exact h
    · exact (hmax V h hVt).le
  refine ⟨O₁, hOO₁, grdRankOne_of_maximal O₁ hO₁ hmax, ?_⟩
  intro τ hτ
  have hV1 : O₁.comap τ.toRingHom ≤ O₁ := by
    refine hbelow _ (fun c hc => ?_) ?_
    · exact hOO₁ ((hτ c).1 hc)
    · intro htop
      apply hO₁
      rw [eq_top_iff]; intro d _
      have : τ.symm d ∈ O₁.comap τ.toRingHom := htop ▸ ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this
  have hV2 : O₁.comap τ.symm.toRingHom ≤ O₁ := by
    refine hbelow _ (fun c hc => ?_) ?_
    · rw [ValuationSubring.mem_comap]
      apply hOO₁
      have := hτ (τ.symm c)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.2 hc
    · intro htop
      apply hO₁
      rw [eq_top_iff]; intro d _
      have : τ d ∈ O₁.comap τ.symm.toRingHom := htop ▸ ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this
  intro c
  constructor
  · intro hc
    apply hV2
    rw [ValuationSubring.mem_comap]
    simpa using hc
  · intro hc
    exact hV1 hc

end G
end PadicSections
