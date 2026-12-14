import Aleph.«1.2.0.0.55.CoherentPreparations»
import Aleph.«1.2.0.0.9.BinaryVariation»
import WeightedFlipChannel

/-! Diagonal preparations and the optimality of their computational-basis effect. -/
namespace OmegaCodex.Cosmos.DiagonalErasure

open RationalQubitCarrier CoherentPreparations WeightedFlipChannel

theorem effect_diagonal_bounds (e : Effect) :
    0 ≤ e.m.a ∧ e.m.a ≤ 1 ∧ 0 ≤ e.m.b ∧ e.m.b ≤ 1 := by
  have a := e.positive 1 0 0 0
  have b := e.positive 0 0 1 0
  have ca := e.complement_positive 1 0 0 0
  have cb := e.complement_positive 0 0 1 0
  dsimp [quadratic, complement] at a b ca cb
  grind

theorem read_diagonal (p : _root_.Rat) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : Effect) :
    read (diagDensity p hp0 hp1) e = BinaryChannel.output e.m.a e.m.b p := by
  rw [read_formula]
  dsimp [diagDensity, diag, BinaryChannel.output]
  grind

/-- The two diagonal entries of every admissible effect differ by at most one. -/
theorem effect_contrast_bound (e : Effect) : (e.m.b - e.m.a).abs ≤ 1 := by
  obtain ⟨ha, ha1, hb, hb1⟩ := effect_diagonal_bounds e
  by_cases h : 0 ≤ e.m.b - e.m.a
  · rw [Rat.abs_of_nonneg h]
    grind
  · rw [Rat.abs_of_nonpos (by grind : e.m.b - e.m.a ≤ 0)]
    grind

/-- Among all effects allowed by this carrier the Z measurement attains the
largest absolute difference on a pair of diagonal states. -/
theorem every_effect_bound (p q : _root_.Rat) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (e : Effect) :
    (read (diagDensity p hp0 hp1) e - read (diagDensity q hq0 hq1) e).abs ≤ (p-q).abs := by
  rw [read_diagonal, read_diagonal, ← BinaryVariation.binaryTV_eq, BinaryVariation.variation_factor]
  have h := Rat.mul_le_mul_of_nonneg_right (effect_contrast_bound e) (Rat.abs_nonneg (x := p-q))
  simpa only [Rat.one_mul] using h

theorem z_attains (p q : _root_.Rat) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (read (diagDensity p hp0 hp1) zEffect - read (diagDensity q hq0 hq1) zEffect).abs =
      (p-q).abs := by
  rw [read_diagonal, read_diagonal]
  change (BinaryChannel.output 0 1 p - BinaryChannel.output 0 1 q).abs = _
  rw [BinaryChannel.identity, BinaryChannel.identity]

private theorem eq_of_form (d e : Density) (h : d.m = e.m) : d = e := by
  cases d
  cases e
  cases h
  rfl

/-- Package the coordinate commuting calculation as equality of valid states. -/
theorem channel_as_diagonal (l p : _root_.Rat) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let h := channel_diagonal_bounds l p hl0 hl1 hp0 hp1
    channel l hl0 hl1 (diagDensity p hp0 hp1) =
      diagDensity (BinaryChannel.output l (1-l) p) h.1 h.2 :=
  eq_of_form _ _ (channel_diagonal l p)

theorem diagonal_output_factor (l p q : _root_.Rat) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (read (channel l hl0 hl1 (diagDensity p hp0 hp1)) zEffect -
      read (channel l hl0 hl1 (diagDensity q hq0 hq1)) zEffect).abs =
        (1-2*l).abs * (p-q).abs := by
  rw [channel_as_diagonal, channel_as_diagonal, z_attains, ← BinaryVariation.binaryTV_eq,
    BinaryVariation.variation_factor]
  rw [show 1-l-l = 1-2*l by grind]

/-- No other admissible single effect can exceed the value attained by Z. -/
theorem channel_every_effect_bound (l p q : _root_.Rat) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (e : Effect) :
    (read (channel l hl0 hl1 (diagDensity p hp0 hp1)) e -
     read (channel l hl0 hl1 (diagDensity q hq0 hq1)) e).abs ≤
       (1-2*l).abs * (p-q).abs := by
  rw [← diagonal_output_factor l p q hl0 hl1 hp0 hp1 hq0 hq1]
  rw [channel_as_diagonal, channel_as_diagonal, z_attains]
  exact every_effect_bound _ _ _ _ _ _ e

theorem half_erases_diagonal (p : _root_.Rat) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channel (1/2) (by decide +kernel) (by decide +kernel) (diagDensity p hp0 hp1) =
      diagDensity (1/2) (by decide +kernel) (by decide +kernel) := by
  apply eq_of_form
  change weighted _ (diag _ _) = diag _ _
  rw [channel_diagonal]
  have h : BinaryChannel.output (1/2) (1-1/2) p = 1/2 := by
    unfold BinaryChannel.output
    grind
  rw [h]

theorem fixed_coherent_pair (l : _root_.Rat) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    channel l hl0 hl1 plusState = plusState ∧ channel l hl0 hl1 minusState = minusState := by
  constructor <;> apply eq_of_form <;>
    dsimp [channel, weighted, plusState, minusState, plus, minus] <;> congr 1 <;> grind

/-- At half mixing all diagonal states agree, yet the coherent pair retains
a unit probability gap. This rules out the diagonal factor on all densities. -/
theorem half_preserves_perfect_separation :
    read (channel (1/2) (by decide +kernel) (by decide +kernel) plusState) plusEffect = 1 ∧
    read (channel (1/2) (by decide +kernel) (by decide +kernel) minusState) plusEffect = 0 := by
  obtain ⟨hp, hm⟩ := fixed_coherent_pair (1/2) (by decide +kernel) (by decide +kernel)
  rw [hp, hm]
  exact separated_by_plus

end OmegaCodex.Cosmos.DiagonalErasure
