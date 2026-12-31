import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.Generator

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.SurfaceActionLimitTower IntermediateField
theorem val_toZModPow_eq_appr {p : ℕ} [Fact p.Prime] (t : ℤ_[p]) (m : ℕ) : (PadicInt.toZModPow m t).val = t.appr m := ZMod.val_cast_of_lt (t.appr_lt m)
theorem pow_appr_natCast {p : ℕ} [Fact p.Prime] {k : Type} [Monoid k] {x : k} {m : ℕ} (o : x ^ p ^ m = 1) (j : ℕ) : x ^ (j : ℤ_[p]).appr m = x ^ j := by
  rw [← val_toZModPow_eq_appr, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ o]
theorem cuspCoordinateValuation_of (ly : LayersGenusZero) (mb : RationalGeneratorsMoebiusRelated) (g0 : G0) (a1 : A1) (a2 : A2) : ATa := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc
  have cv := mc.1
  replace a1 := a1 p n P S F M C h p2 mc
  replace a2 := a2 p n P S F M C h p2 mc
  obtain ⟨⟨ξ, z₀⟩, ru⟩ := MarkedLine.rootsOfUnity_holds p (PadicAlgCl p)
  obtain ⟨t, e⟩ := g0 p n P S F M C h p2 mc
  obtain ⟨x₀, v₀, c₀, s₀⟩ := a1 ⊤ t .top e.le fun s => iff_of_true trivial (s.1.commutes ⟨t, e ▸ mem_adjoin_simple_self _ t⟩)
  obtain ⟨l₀, k₀⟩ := a2 ξ ⊤ x₀ v₀ z₀ .top c₀ fun a b => (s₀ a b).1
  have z := ((ru ξ z₀).2.2.2.1 l₀).2 l₀.isUnit
  simp only [val_toZModPow_eq_appr] at z
  generalize (fun n => ξ n ^ l₀.1.appr n) = ζ at z k₀
  refine ⟨ζ, fun m => (z m).1, fun O l => ?_⟩
  induction l with
  | top => exact ⟨x₀, v₀, c₀, s₀, k₀⟩
  | @step N a b i l t H =>
    obtain ⟨x, v, c, s, u⟩ := H
    obtain ⟨-, L, dv', -⟩ := ly p n P S N l
    obtain ⟨-, L', -⟩ := ly p n P S _ (l.step i t)
    have o := mt (s a b).1 t
    have t' := mt (SameCuspClass.mono (coveringSubgroup_le (a := a) (b := b) i)) t
    obtain ⟨y, ey⟩ := IsAlgClosed.exists_pow_nat_eq ((x - algebraMap _ F (v a)) / (x - algebraMap _ F (v b))) (NeZero.pos (p ^ i))
    have g := root_generates_next_layer cv L (z i).1 c.gn u t o one_ne_zero (by rwa [map_one, one_mul])
    obtain ⟨x', v', c', s'⟩ := a1 _ y (l.step i t) g.1 g.2
    obtain ⟨j, u'⟩ := a2 ζ _ x' v' z (l.step i t) c' fun a b => (s' a b).1
    refine ⟨x', v', c', s', ?_⟩
    convert u' using 1
    funext m
    obtain ⟨V, q, f⟩ := exists_place_inertiaImage_eq_range mc a
    obtain ⟨W, q', f'⟩ := exists_place_inertiaImage_eq_range mc b
    obtain ⟨d, -, ed⟩ := generator_eq_mul_div_of_zero_and_pole mb cv c' (mt (s' a b).1 t') g q q' f f' (lt_of_pow_lt_pow_left' (p ^ i) (by rw [← map_pow, ey, one_pow]; exact valuation_sub_div_sub_lt_one q o (c.2.2 V a q f)))
      (lt_of_pow_lt_pow_left' (p ^ i) (by rw [← map_pow, inv_pow, ey, one_pow, inv_div]; exact valuation_sub_div_sub_lt_one q' (Ne.symm o) (c.2.2 W b q' f')))
    obtain ⟨w, ew⟩ := IsAlgClosed.exists_pow_nat_eq y (NeZero.pos (p ^ m))
    obtain ⟨r, er⟩ := mc.2.2.1 (gn (sb N a b i) a)
    have m' : h r ∈ sb N a b i := er ▸ L'.gm a
    have e1 : ps (sb N a b i) a b (h r) = (1 : ℕ) := by simp [er, (L'.ps a b).2.2, dv, SameCuspClass.rfl, t']
    have A := u'.sc t' (ew.trans ed) r m'
    have B := u a b (m + i) w t (by rw [pow_add, pow_mul, ew, ey]) r (coveringSubgroup_le i m')
    have D : ∀ i, ζ (m + i) ^ p ^ i = ζ m := Nat.rec (by simp) fun i o => by rw [pow_succ', pow_mul, Nat.add_succ, (z _).2, o]
    rw [dv' a b i t _ m', e1, ← Nat.cast_pow, ← Nat.cast_mul, pow_appr_natCast (z _).1.1, mul_one, D] at B
    rw [e1, pow_appr_natCast (by rw [pow_right_comm, (z m).1.1, one_pow]), pow_one] at A
    have w0 : r.1 w ≠ 0 := by
      rw [map_ne_zero]; rintro rfl; exact transcendental_of_le_adjoin_simple cv g.1 (ew ▸ isAlgebraic_zero.pow _)
    exact smul_left_injective _ w0 (B.trans A.symm)
end ProPGrothendieck.AbsoluteGenusZero
