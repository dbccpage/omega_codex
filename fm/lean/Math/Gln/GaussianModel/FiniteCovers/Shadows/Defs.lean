import Gln.GaussianModel.FiniteCovers.Averages.Defs

namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology
variable {L : Lin} [World L] {Z : Flow} {ι : Type}

structure Loads.Varies (W : Loads Z ι) (s : Finset ι) (C : ℝ) (V : Loads Z ι) : Prop where
  index : V.index = W.index
  price : V.price = W.price
  same {i} : i ∈ W.index → i ∉ s → V.κ i = W.κ i
  le {i} (ζ) : i ∈ s → V.κ i ζ ≤ C
  support {i ζ} : i ∈ s → V.κ i ζ ≠ 0 → |Z.pos ζ| ≤ C

structure Loads.IsBoundedGaloisMarkingPrice (W : Loads Z ι) (s : Finset ι) (C δ : ℝ) (m : ι → Z → L.SubspaceFlag) : Prop extends ConstantMarks C m where
  subset : s ⊆ W.index
  card : s.card ≤ C
  continuous : ∀ i ∈ W.index, ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m i ζ)) ζ
  continuous_κ : ∀ i ∈ W.index, i ∉ s → ∀ᵐ ζ, ContinuousAt (W.κ i) ζ
  support {i ζ} : i ∈ W.index → i ∉ s → W.κ i ζ ≠ 0 → |Z.pos ζ| ≤ C
  price (ζ) : (∑ i ∈ W.index, W.κ i ζ - ∑ i ∈ s, W.κ i ζ + 1) ^ 8 ≤ δ * W.price

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z)

class Principle : Prop where
  out (C : ℝ) {ε : ℝ} : 0 < ε → ∃ δ > 0, ∀ (ι : Type) (W : Loads Z ι) (s) (m : ι → Z → L.SubspaceFlag) (z : ℕ → Z) (V : ℕ → Loads Z ι), W.IsBoundedGaloisMarkingPrice s C δ m →
    Tendsto (fun j => Z.pos (z j)) atTop atTop → (∀ j, W.Varies s C (V j)) →
      ∃ (g₀ : ℝ) (g : ι → Z → ℝ), (∀ i, Continuous (g i) ∧ HasCompactSupport (g i)) ∧
        (∃ᶠ j in atTop, ‖T.mixed (V j) m (Z.pos (z j)) (z j)‖ ^ 2 ≤ g₀ + ∑ i ∈ s, T.total (fun ζ => (V j).κ i ζ * g i ζ) (z j) + ε) ∧
          ∀ V', W.Varies s C V' → g₀ + ∑ i ∈ s, ∫ ζ, V'.κ i ζ * g i ζ ≤ T.remoteBandCoherence V' m

theorem Principle.conditional [Principle T] (C : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0,
    ∀ (ι : Type) (W : Loads Z ι) (s) (m : ι → Z → L.SubspaceFlag) (z : ℕ → Z) (V : ℕ → Loads Z ι), W.IsBoundedGaloisMarkingPrice s C δ m → W.Varies s C W →
      Tendsto (fun j => Z.pos (z j)) atTop atTop → (∀ j, W.Varies s C (V j)) →
      (∀ i ∈ s, ∀ g : Z → ℝ, Continuous g → HasCompactSupport g →
        Tendsto (fun j => T.total (fun ζ => (V j).κ i ζ * g ζ) (z j)) atTop (𝓝 (∫ ζ, W.κ i ζ * g ζ))) →
          ∀ᶠ j in atTop, ‖T.mixed (V j) m (Z.pos (z j)) (z j)‖ ^ 2 ≤ T.remoteBandCoherence W m + ε := by
  obtain ⟨δ, d, h⟩ := Principle.out (T := T) C (half_pos pos)
  refine ⟨δ, d, fun ι W s m z V p w t v e => by_contra fun n => ?_⟩
  obtain ⟨φ, mono, n⟩ := extraction_of_frequently_atTop (not_eventually.1 n)
  obtain ⟨g₀, g, c, f, l⟩ := h ι W s m (z <| φ ·) (V <| φ ·) p (t.comp mono.tendsto_atTop) fun _ => v _
  obtain ⟨j, a, b⟩ := (f.and_eventually (mono.tendsto_atTop.eventually
    ((tendsto_finsetSum s fun i k => e i k _ (c i).1 (c i).2).eventually_lt_const (lt_add_of_pos_right _ (half_pos pos))))).exists
  exact n j (by linarith [l W w])

end FiniteCoverTheory
