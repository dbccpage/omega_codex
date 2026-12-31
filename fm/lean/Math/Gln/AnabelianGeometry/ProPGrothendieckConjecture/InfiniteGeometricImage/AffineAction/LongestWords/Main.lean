import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.LongestWords.LengthBound

noncomputable section
namespace ProPGrothendieck.SO.A
open Module Multiplicative ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (lm)
theorem logNilpotencyIndexExists_of_frame (lf : LF) (fr : AffineActionFrame) (jb : JordanBlockBottomWeights) : LogNilpotencyIndexExists := by
  intro p _ Y τ s q u tp ms mt hq
  obtain ⟨L0, ht, vu, F⟩ := fr p Y τ s q u tp ms mt hq
  have J := jb p Y τ s q u tp ms mt hq
  have ni := tp.2.2.2.2
  have hs := tp.2.1
  generalize lm p (zC p q) = L at L0 F J
  generalize τ (ofAdd 1) = t at mt ht vu F J ni ⊢
  classical
  let P : ℕ → Prop := fun n => ∃ U, IsOpenCharacteristicSubgroup U ∧ ∃ (w : List (Subgroup.zpowers t)) (l : Y.Q → ℂ_[p]), w.length = n ∧ IsZeroExtendedHom U l ∧ w.foldr (lg ·.1) l ≠ 0
  have dn : ∀ n, P (n + 1) → P n := by
    rintro n ⟨U, c, w, l, e, o, h⟩
    match w, e, h with
    | k :: w, e, h => exact ⟨U, c, w, l, by simpa using e, o, fun z => h (by rw [List.foldr_cons, z, log_apply_zero_function])⟩
  have dd : ∀ d n, P (n + d) → P n := fun d => d.rec (fun _ => id) fun d ih n h => ih n (dn _ h)
  have p1 : P 1 := by
    by_contra np
    have z : ∀ O, IsOpenCharacteristicSubgroup O → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg t l = 0 := fun O c l o => by_contra fun h => np ⟨O, c, [⟨t, Subgroup.mem_zpowers t⟩], l, rfl, o, h⟩
    obtain ⟨n, n0, h⟩ := lf p Y t ht.1 fun O c => by
      obtain ⟨n, n0, N', hL⟩ := vu t (Subgroup.mem_zpowers t) O c
      obtain ⟨V, ω, N, S, hV, -, -, eN, -⟩ := exists_layer_logarithms_and_form ht hs mt ms c
      refine ⟨n, n0, eqOnHomology_one_of_log_eq_zero hL fun l o => ?_⟩
      have a := log_pow_form_eq_smul hL 1 o
      have b := eN n ⟨l, (hV l).2 o⟩
      have d := eN 1 ⟨l, (hV l).2 o⟩
      simp only [zpow_one, zpow_natCast, Int.cast_one, one_smul, z O c l o] at b d
      rw [pow_one, one_smul, b, ← d, smul_zero] at a
      exact a.symm
    exact ni n n0 h
  have key : ∀ n, n ≠ 0 → P n → ∃ γ : ℚ, ChosenLogarithm (zC p u) = γ * L ∧ (n : ℚ) ≤ γ + 2 := by
    rintro n n0 ⟨O, c, w, l, rfl, o, h⟩
    obtain ⟨V, ω, N, S, hV, fd, nd, eN, eS, hN, hS⟩ := exists_layer_logarithms_and_form ht hs mt ms c
    obtain ⟨e, he⟩ := log_word_eq_smul_pow eN ⟨l, (hV l).2 o⟩ w
    exact length_le_weight_add_two_of_pow_ne_zero c hV nd eN eS hN hS vu (fun l o => (F O c.1 l o).1) (J O c) n0 fun z => h (he.trans (by rw [z]; simp))
  obtain ⟨γ, g1, -⟩ := key 1 one_ne_zero p1
  have bd : ∀ n, P n → n ≤ ⌊γ + 2⌋₊ := fun n h => by
    rcases eq_or_ne n 0 with rfl | n0
    · exact Nat.zero_le _
    obtain ⟨γ', g2, g3⟩ := key n n0 h
    have : γ' = γ := Rat.cast_injective (α := ℂ_[p]) (mul_right_cancel₀ L0 (g2.symm.trans g1))
    exact Nat.le_floor (this ▸ g3)
  refine ⟨Nat.findGreatest P ⌊γ + 2⌋₊, Nat.one_le_iff_ne_zero.1 (Nat.le_findGreatest (bd 1 p1) p1), fun n => ⟨fun h => ?_, fun h => Nat.le_findGreatest (bd n h) h⟩⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  exact dd d n (hd ▸ Nat.findGreatest_spec (bd 1 p1) p1)
end ProPGrothendieck.SO.A
