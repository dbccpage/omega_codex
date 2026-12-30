import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField
theorem exists_transcendental_single_zero {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {u : F} {L : IntermediateField k F} (tr : Transcendental k u) (al : Algebra.IsAlgebraic k⟮u⟯ F) (uL : u ∈ L) (fg : L.FG) :
    ∃ y ∈ L, Transcendental k y ∧ (∀ V V', IsPlaceTrivialOnConstants k V → IsPlaceTrivialOnConstants k V' → V.valuation y < 1 → V'.valuation y < 1 → ∀ a ∈ L, a ∈ V ↔ a ∈ V') ∧ ∀ V, IsPlaceTrivialOnConstants k V → y ∈ V → u ∈ V := by
  have t1 : Algebra.trdeg k F = 1 := by
    have := ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => u)).2 tr).isTranscendenceBasis_iff_isAlgebraic.2 (by
      rw [Set.range_const]
      exact ⟨fun x => isAlgebraic_adjoin_iff.1 (al.1 x)⟩)
    rw [← this.cardinalMk_eq_trdeg, Cardinal.mk_unit]
  have td : Algebra.trdeg k L = 1 := le_antisymm (t1 ▸ trdeg_le_of_injective L.val L.val.injective)
    (Cardinal.one_le_iff_ne_zero.2 (trdeg_ne_zero_iff.2 ⟨⟨⟨u, uL⟩, fun h => tr (IntermediateField.isAlgebraic_iff.1 h)⟩⟩))
  obtain ⟨I, v, pd⟩ := MarkedExtensions₂.riemannInequality_of_subspaceExtensionStatement MarkedExtensions₂.subspaceExtensionStatement_holds k L (fg_top_iff.2 (essFiniteType_iff.2 fg)) td
  obtain ⟨inf, r, N, n⟩ := MarkedExtensions₂.r2_holds k L I v pd
  obtain ⟨-, vc, -, vO, vD, -⟩ := pd
  obtain ⟨E, hE, -⟩ := vD ⟨u, uL⟩ fun e => tr (by rw [show u = 0 from congrArg Subtype.val e]; exact isAlgebraic_zero)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset E.support
  rw [Finsupp.notMem_support_iff] at hx
  obtain ⟨a, ha, ea⟩ := n (.single x (max (N + (E ⊔ 0).degree) 1) - E ⊔ 0) (by
    rw [map_sub, Finsupp.degree_single]; omega) x
  rw [(r _).2.1] at ha
  have hb : ∀ z, x ≠ z → v z a ≤ WithZero.exp (-max (E z) 0) := fun z e => by simpa [Finsupp.single_apply, e] using ha z
  have a1 : 1 < v x a := by
    rw [ea, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp [hx]
  have a0 : (a : F) ≠ 0 := fun e => by
    rw [show a = 0 from Subtype.ext e] at a1; simp at a1
  have pl : ∀ V, IsPlaceTrivialOnConstants k V → ∀ b : L, b.1 ∉ V → ∃ z, V.comap (algebraMap L F) = (v z).valuationSubring ∧ 1 < v z b := fun V hV b nb => by
    replace nb : b ∉ V.comap (algebraMap L F) := nb
    obtain ⟨z, hz⟩ := vO (V.comap (algebraMap L F)) (fun e => nb (e ▸ ValuationSubring.mem_top _)) fun c => hV.2 _ (isAlgebraic_algebraMap c)
    exact ⟨z, hz, by rwa [hz, Valuation.mem_valuationSubring_iff, not_le] at nb⟩
  have key : ∀ V, IsPlaceTrivialOnConstants k V → V.valuation (a : F)⁻¹ < 1 → V.comap (algebraMap L F) = (v x).valuationSubring := fun V hV h => by
    obtain ⟨z, hz, l⟩ := pl V hV a (by simpa [a0] using V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 h))
    by_cases e : x = z
    · rw [hz, e]
    · have := l.trans_le (hb z e)
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at this
      omega
  refine ⟨(a : F)⁻¹, inv_mem a.2, fun h => ?_, fun V V' hV hV' h h' b hb => ?_, fun V hV h => by_contra fun nu => ?_⟩
  · have h2 : IsIntegral k a := (IntermediateField.isAlgebraic_iff.2 (IsAlgebraic.inv_iff.1 h)).isIntegral
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h2))
    exact (vc x c).not_gt (hc ▸ a1)
  · change (⟨b, hb⟩ : L) ∈ V.comap (algebraMap L F) ↔ (⟨b, hb⟩ : L) ∈ V'.comap (algebraMap L F)
    rw [key V hV h, key V' hV' h']
  · obtain ⟨z, hz, l⟩ := pl V hV ⟨u, uL⟩ nu
    rw [hE, ← WithZero.exp_zero, WithZero.exp_lt_exp] at l
    have m : a⁻¹ ∈ V.comap (algebraMap L F) := by rwa [ValuationSubring.mem_comap, map_inv₀]
    rw [hz, Valuation.mem_valuationSubring_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using a0))] at m
    have := m.trans (hb z (by rintro rfl; omega))
    rw [← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega
theorem g7_holds : G7 := fun _ _ _ _ _ _ _ tr al uL fg => exists_transcendental_single_zero tr al uL fg
theorem t1h_g7 : G7 := g7_holds
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
