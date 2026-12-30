import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.ConvexCell
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.Main

noncomputable section
namespace FormsAsCovers.Boundary.Tower
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Filter Topology
variable {n : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {τ a b v : P → ℝ} {ι : Type*} {F : Filter ι} {T : ι → Sheaves P} {w : ℝ}

variable (c F) in
def IsCell (X : ∀ i, Cones (T i) τ) (a : P → ℝ) : Prop :=
  ∃ (b Z : P → ℝ) (m : ℕ), IsDivisor b ∧ Small c Z ∧ b ≤ m • a⁺ + Z ∧ ∀ᶠ i in F, (X i).Dies b 0

variable (F) in
def Cancels (X : ∀ i, Cones (T i) τ) (K : P → ℝ) : Prop := IsDivisor K ∧ ∀ᶠ i in F, ∀ D l, (T i).Eff D → (X i).Dies (D + K) l → (X i).Dies D l

variable {X : ∀ i, Cones (T i) τ} (rich : Tendsto T F (allPlaces P).rich)

include rich in
theorem IsCell.inf : IsCell c F X a → IsCell c F X b → IsCell c F X (a ⊓ b) := by
  intro ⟨u, Z, m, d, s, le, k⟩ ⟨u', Z', m', d', s', le', k'⟩
  have e : IsDivisor (u ⊓ u') := d.min d'
  refine ⟨_, _, 2 * (m + m'), isDivisor_nsmul e 2, (s.abs.add s'.abs).smul 2, fun p => ?_, ?_⟩
  · have x : u p ≤ m • max (a p) 0 + Z p := le p
    have y : u' p ≤ m' • max (b p) 0 + Z' p := le' p
    change 2 • min (u p) (u' p) ≤ (2 * (m + m')) • max (min (a p) (b p)) 0 + 2 * (|Z p| + |Z' p|)
    have z (k : ℕ) := nsmul_nonneg (le_max_right (min (a p) (b p)) 0) k
    rw [mul_smul, two_smul, two_smul, add_smul]
    obtain e | e := min_choice (a p) (b p) <;> rw [e] at z ⊢ <;>
      linarith [z m, z m', min_le_left (u p) (u' p), min_le_right (u p) (u' p), le_abs_self (Z p), le_abs_self (Z' p), abs_nonneg (Z p), abs_nonneg (Z' p)]
  filter_upwards [k, k', rich.eventually (eventually_div e)] with i using (X i).inf

abbrev support (pos : 0 ≤ τ) (on : ∃ a, IsCell c F X a) : Support P n :=
  ⟨c, τ, pos, {a | IsCell c F X a}, on, fun _ h _ k => ⟨_, IsCell.inf rich h k, inf_le_left, inf_le_right⟩⟩

variable (pos : 0 ≤ τ) (on : ∃ a, IsCell c F X a) (generic : ∀ {N}, N ≠ 0 → Cancels F X fun p => legs (c p) N)

abbrev family (χ : ∀ i, (T i).Ob → ℝ) (const : ∃ C, ∀ᶠ i in F, (T i).C = C) (band : IsDivisor τ) (test : ∀ i, (T i).IsTest (fun _ => True) 1 (χ i))
    (mass : ∀ i, (T i).mass ((X i).obj {τ}) ≤ 1) : Family (support rich pos on) F := ⟨T, X, χ, rich, const, band, test, mass, generic, id⟩

include generic in
theorem IsCell.cancel {K Z} {B : ℕ} (h : IsCell c F X b) (d : (support rich pos on).IsDiv a) (k : Cancels F X K) (q : 0 ≤ K) (s : Small c Z)
    (le : b ≤ B • a⁺ + Z + K) : IsCell c F X a := by
  obtain ⟨u, W, m, -, t, lu, dies⟩ := h
  obtain ⟨e, ⟨de, pe⟩, near⟩ : ∃ e, (IsDivisor e ∧ 0 ≤ e) ∧ Small c (e - ((m * B : ℕ) : ℝ) • a⁺) :=
    ⟨_, Support.rep_spec .., ((d.sup .zero).smul _).rep (smul_nonneg (Nat.cast_nonneg _) le_sup_right)⟩
  obtain ⟨N, z, C, pC, small⟩ := ((s.abs.smul m).add t).sub near
  have dD := de.add ((generic z).1.const_mul C)
  have pD : 0 ≤ fun p => e p + C * legs (c p) N := fun p => add_nonneg (pe p) (mul_nonneg pC (legs_nonneg ..))
  refine ⟨_, _, m * B, dD, near.add ((Small.legs z).smul C), fun p => by simp [← add_assoc], ?_⟩
  filter_upwards [dies, k.2, rich.eventually (eventually_div dD), rich.eventually (eventually_div k.1)] with i dies k dD dK
  replace dies := (X i).mono dies (add_mem dD (nsmul_mem dK m)) fun p => by
    have x : u p ≤ m • max (b p) 0 + W p := lu p
    have y : b p ≤ B • a⁺ p + Z p + K p := le p
    have z : m * |Z p| + W p - (e p - (m * B : ℕ) * a⁺ p) ≤ _ := le_of_abs_le (small p)
    have := nsmul_le_nsmul_right (max_le (c := B • a⁺ p + |Z p| + K p) (a := b p) (by linarith [le_abs_self (Z p)])
      (add_nonneg (add_nonneg (nsmul_nonneg (posPart_nonneg a p) B) (abs_nonneg _)) (q p))) m
    change _ ≤ _ + m • K p
    simp only [nsmul_eq_mul, Nat.cast_mul] at x z this ⊢; linarith
  clear * - dies k dD dK pD q
  induction m with
  | zero => simpa using dies
  | succ m ih => exact ih (k _ _ ⟨add_mem dD (nsmul_mem dK m), add_nonneg pD (nsmul_nonneg q m)⟩ (by rwa [add_assoc, ← succ_nsmul]))

include generic in
theorem onHorocycle [HasField n] {t : AdelicVector n} (units : HasUnits c) (fixed : ∀ p, (c p).IsFixed) (hw : 0 < w) (dwell : Dwells c τ)
    (age : IsAge c w (adelicCoordinates n t) v) (cells : ∃ᶠ ψ in bumps (adelicCoordinates n t), IsCell c F X (halves c w ψ))
    (strict : ∀ C : ℕ, ∃ K, (C • τ + v)⁺ ≤ K ∧ Cancels F X K) : ∀ᶠ w' in 𝓝[>] 0, Bars.OnHorocycle (support rich pos on) w' t := by
  filter_upwards [age.eventually units hw dwell pos, self_mem_nhdsWithin] with w' h hw' φ bump
  obtain ⟨B, C, h⟩ := h φ bump.nonneg bump.zero bump.pos
  obtain ⟨ψ, cell, Z, s, le⟩ := (cells.and_eventually h).exists
  obtain ⟨K, big, k⟩ := strict C
  exact ⟨_, cell.cancel rich pos on generic (((Leg.first (S := support rich pos on) units fixed hw').isDiv φ).inf
    (isDiv_earlyHalf (S := support rich pos on) units fixed hw' φ)) k ((posPart_nonneg _).trans big) s (le.trans (add_le_add_right big _)), inf_le_left, inf_le_right⟩

end FormsAsCovers.Boundary.Tower
