import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.UpwardStep

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {N M R R' s μ : ℕ → ℕ} {e : BoxSides c.b c.V} {o : ℕ}
theorem LevelScaleCondition.big (I : c.WindowInRange v) (L : LevelScaleCondition v o e s M R R') (q : ∀ᶠ j in c.UU, N j ∣ NN c R' (2 * δ) j ∧ c.μ () j ≤ N j * c.τ j ^ 2) :
    IsPowerInCellRange (c := c) N ∧ ∀ᶠ j in c.UU, R' j ^ (8 * δ + 8) ∣ N j := by
  have d : IsPowerInCellRange (c := c) N := (q.and (L.nn I le_rfl).1).mono fun _ a => a.1.1.trans a.2
  refine ⟨d, ?_⟩
  filter_upwards [d, q, (L.num I).1, L.2.2.2.2.2.2.choose_spec, c.num, c.τ_Q 2 1, c.τ_pos] with j d q a b u t p
  refine dvd_of_le_of_dvd_prime_pow c.std.1 a.2.1 d (b.2.2.2.trans (Nat.le_of_mul_le_mul_right (c := c.τ j ^ 2) (le_trans ?_ ((u.2.2.2.2.2 ()).1.trans q.2)) (pow_pos p _)))
  rw [two_mul c.lam, pow_add]
  exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow (by have := c.lam_ge; omega) _))
variable (z : CarrierHypotheses v)
include z
theorem level_descent_step (L : LevelScaleCondition v (2 * δ) e s M R R') (q : ∀ᶠ j in c.UU, N j ∣ NN c R' (2 * δ) j) (t : Cell (c := c) R' N μ) (x B) : k1 v N μ (2 * δ) (2 * δ) x B ∈ CarrierDomain v e s M := by
  have m := dw z _ le_rfl e s M R L x μ B ((q.and t).mono fun _ a => ⟨a.2.1.trans a.1, a.2.2⟩)
  have d := (L.nn z.I le_rfl).1
  rcases c.b.U.em fun j => N j < l ^ c.ν j with h | h
  · exact ((rl0 z L.l0).ch z p1_inj m (upperBound_of_modulus_lt_pow h) (X := {x}) (fun _ a => a ▸ Nat.lt_succ_self x)
      (modn z.H z.I d ((q.and t).mono fun _ a => ⟨a.1, fun _ => a.2.1⟩) p1_inj fun _ => ⟨Nat.lt_succ_self x, rfl⟩)).1
  · have a : ∀ᶠ j in c.UU, tf N (ra c (p1 g δ (2 * δ) (2 * δ) x)) 1 j = tf (NN c R' (2 * δ)) (ra c (p1 g δ (2 * δ) (2 * δ) x)) 1 j := by
      filter_upwards [h, q, d, pos_N d] with j h q d p
      funext α ω
      rw [tf, tf, (Nat.le_of_dvd p q).antisymm ((Nat.le_of_dvd (NeZero.pos _) d).trans (not_lt.1 h))]
    have i := inj (c := c) (p1_inj (i := 2 * δ) (a := 2 * δ) (x := x))
    rw [k1, kw, km, xm, point_congr_of_eventually_eq (small_cell₂ (N := NN c R' (2 * δ)) (ν := fun _ => μ) (ρ := ra c (p1 g δ (2 * δ) (2 * δ) x)) (h := 1)) (a.mono fun j a => funext₂ fun ω α => by rw [ce, a]; rfl),
      xa_congr z.H z.I (small_rows_atomShift (N := NN c R' (2 * δ)) (h' := 1) sl_one i) (small_rows_atomShift sl_one i) (a.mono fun j a => ⟨rfl, funext₂ fun α ω => by rw [ng, a]⟩)]
    exact m
theorem level_ascent_mem_domain (q : ∀ᶠ j in c.UU, N j ∣ NN c R' (2 * δ) j ∧ c.μ () j ≤ N j * c.τ j ^ 2) (i : ℕ) (hi : i ≤ 2 * δ) : ∀ e s, LevelScaleCondition v (2 * δ + i) e s M R R' →
    ∀ x, k1 v N (fun j => N j / R j ^ (2 * δ - i)) (2 * δ + i % 2) (2 * δ - i / 2) x True ∈ CarrierDomain v e s M := by
  induction i with
  | zero =>
    refine fun e s L x => level_descent_step z L (q.mono fun _ a => a.1) (((L.num z.I).1.and ((L.big z.I q).2.and (pos_N (L.big z.I q).1))).mono fun j ⟨a, b, p⟩ => ?_) x _
    have := (mul_dvd_mul_right (pow_dvd_pow_of_dvd a.1 (2 * δ)) (R' j)).trans ((pow_dvd_pow _ (show 2 * δ + 1 ≤ _ by omega)).trans b)
    exact ⟨Nat.div_dvd_of_dvd ((dvd_mul_right _ _).trans this), (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).2 (Nat.le_of_dvd p (mul_comm (R' j) _ ▸ this))⟩
  | succ i ih =>
    refine fun e s L => up_step z ?_ L (ih (by omega)) (L.big z.I q).1 (((L.num z.I).1.and (L.big z.I q).2).mono fun j a => ?_)
    · rcases Nat.mod_two_eq_zero_or_one i with o | o
      · rw [show 2 * δ + (i + 1) % 2 = 2 * δ + i % 2 + 1 by omega, show (i + 1) / 2 = i / 2 by omega]; exact progression_rise (by omega) (by omega)
      · rw [show 2 * δ + i % 2 = 2 * δ + (i + 1) % 2 + 1 by omega, show 2 * δ - i / 2 = 2 * δ - (i + 1) / 2 + 1 by omega]
        exact progression_fall (by omega) (by omega) c.E_unit ⟨0, by have := c.std.2.2.2.2; omega⟩
    · obtain ⟨w, e⟩ := (pow_dvd_pow (R j) (show 2 * δ - (i + 1) + 2 ≤ 8 * δ + 8 by omega)).trans ((pow_dvd_pow_of_dvd a.1.1 _).trans a.2)
      have p : 0 < R j := by omega
      rw [show 2 * δ - i = 2 * δ - (i + 1) + 1 by omega, Nat.div_eq_of_eq_mul_right (k := R j * w) (pow_pos p (_ + 1)) (e.trans (by ring)),
        Nat.div_eq_of_eq_mul_right (k := R j * (R j * w)) (pow_pos p _) (e.trans (by ring))]
      exact ⟨rfl, ⟨R j ^ (2 * δ - (i + 1)), e.trans (by ring)⟩, dvd_mul_right _ _⟩

end TranscendenceDegreeOne.E.Ca
