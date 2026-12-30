import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.SemistableSums
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.RegularEndpoints
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.SemistablePieces

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag Filter Real Finset Topology
universe v
variable {ι : Type} [Fintype ι] {u u' d η σ τ ε w₁ : ℝ} {n : ℕ}

section
variable {E : Type*} [Lattice E] [BoundedOrder E] [RankLattice E]

theorem tangent_le {a b : ℝ} (p : 0 ≤ a) (l : a ≤ b) (r : ℝ) : 2 * r * a - r ^ 2 * b ≤ a ^ 2 / b := by
  rcases (p.trans l).eq_or_lt with rfl | b0
  · simp [le_antisymm l p]
  · rw [le_div_iff₀ b0]; linarith [sq_nonneg (a - r * b)]

namespace Piece
variable (P : Piece E ι)

def energy (u : ℝ) : ℝ := ∑ x, P.ν u x ⊤ ^ 2 / ∑ y, P.ν u y ⊤

theorem ν_le (x A) : P.ν u x A ≤ ∑ y, P.ν u y A := single_le_sum (f := (P.ν u · A)) (fun _ _ => val_nonneg ..) (mem_univ x)

theorem energy_mem : P.energy u ∈ Set.Icc 0 (∑ x, P.ν u x ⊤) :=
  have p : 0 ≤ ∑ y, P.ν u y ⊤ := sum_nonneg fun _ _ => val_nonneg ..
  ⟨sum_nonneg fun _ _ => by positivity, sum_le_sum fun x _ => div_le_of_le_mul₀ p (val_nonneg ..)
    ((sq _).trans_le (mul_le_mul_of_nonneg_left (P.ν_le ..) (val_nonneg ..)))⟩

variable {P} (A : P.Sub)

def through : ℕ → P.L | 0 => ⊤ | 1 => A | _ + 2 => ⊥

omit [Fintype ι] in
theorem ladder : P.T.Ladder (through A) 2 :=
  ⟨fun | 0 => P.T.isLat.top | 1 => A.2 | _ + 2 => P.T.isLat.bot, fun | 0 => le_top | _ + 1 => bot_le, rfl, rfl⟩

theorem Stable.split (h : P.Stable u σ) : ∀ i < 2, (P.part (ladder A) i 0).Stable u (3 * σ + (P.ν₀ u A - ∑ x, P.ν u x A)) := by
  have z : P.ν₀ u ⊥ = 0 ∧ ∀ x, P.ν u x ⊥ = 0 := ⟨val_bot, fun _ => val_bot⟩
  have p : 0 ≤ σ := by simpa [z] using h.le P.T.isLat.bot
  intro i l
  refine ⟨fun {B} b => ?_, ?_⟩ <;> simp only [ν₀_part, ν_part, neg_zero, zero_div, exp_zero, one_mul, sum_sub_distrib, Between.val_top]
  · have := h.le (Tower.predicate_fst_of_sub (a := (ladder A).old _) (b := (ladder A).old _) (l := (ladder A).le i) b)
    generalize B.1 = B at this
    interval_cases i <;> simp only [through, z, sum_const_zero] <;> linarith [h.le A.2]
  · interval_cases i <;> simp only [through, z, sum_const_zero] <;> linarith [h.full, h.le A.2]

theorem energy_split (x : ι) (ε : ℝ) :
    P.energy u + (2 * ε * skew (P.ν u) x A - ε ^ 2 * ∑ y, P.ν u y A) ≤ ∑ i : Fin 2, (P.part (ladder A) i 0).energy u := by
  classical
  obtain ⟨e, sq, abs⟩ : ∃ e, e ^ 2 = ε ^ 2 ∧ ε * skew (P.ν u) x A = e * (P.ν u x A - (P.ν u x ⊤ / ∑ y, P.ν u y ⊤) * ∑ y, P.ν u y A) := by
    rcases abs_choice (P.ν u x A - (P.ν u x ⊤ / ∑ y, P.ν u y ⊤) * ∑ y, P.ν u y A) with k | k
    exacts [⟨ε, rfl, by rw [skew, k]⟩, ⟨-ε, by ring, by rw [skew, k]; ring⟩]
  rw [← sum_range fun i => (P.part (ladder A) i 0).energy u, sum_range_succ, sum_range_one, ← Fintype.sum_ite_eq' x fun _ => 2 * ε * _ - _]
  simp only [energy, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have t (i) := tangent_le (a := (P.part (ladder A) i 0).ν u y ⊤) (val_nonneg ..) (ν_le ..)
  refine le_trans ?_ (add_le_add (t 0 (P.ν u y ⊤ / ∑ y, P.ν u y ⊤)) (t 1 (P.ν u y ⊤ / ∑ y, P.ν u y ⊤ + if y = x then e else 0)))
  have k (a b : ℝ) : a ^ 2 / b = 2 * (a / b) * a - (a / b) ^ 2 * b := by
    rcases eq_or_ne b 0 with rfl | _
    exacts [by simp, by field_simp; ring]
  simp only [ν_part, neg_zero, zero_div, exp_zero, one_mul, sum_sub_distrib, Between.val_top, k]
  simp only [through, show ∀ x, P.ν u x ⊥ = 0 from fun _ => val_bot, sum_const_zero]
  split_ifs with c
  · subst c; linear_combination 2 * abs + (∑ y, P.ν u y A) * sq
  · linarith

end Piece

namespace Family
variable (Q : Family E ι u) (A : Q.Sub)

abbrev split : Family E ι u where
  κ := Q.κ × Fin 2
  P p := (Q.P p.1).part (Piece.ladder (A p.1)) p.2 0
  σ p := 3 * Q.σ p.1 + ((Q.P p.1).ν₀ u (A p.1) - ∑ x, (Q.P p.1).ν u x (A p.1))
  stable p := (Q.stable p.1).split _ _ p.2.2

def energy : ℝ := ∑ p, (Q.P p).energy u

theorem mass_split : (Q.split A).mass = Q.mass := by
  simp only [mass, Fintype.sum_prod_type, Piece.ν₀_part, Between.val_top]
  simp [Piece.through, Piece.ν₀]

theorem marked_split : ∀ᶠ n in atTop, ∀ u ∈ Set.Ioo 0 1, ∀ R F, Bdd R → (∀ x, Bdd (F x)) →
    ∑ p, ((Q.split A).P p).marked u n R F ≤ ∑ p, (Q.P p).marked u n R F :=
  (eventually_all.2 fun p => (Q.P p).sum_marked (Piece.ladder (A p)) fun _ => 0).mono fun _ h u hu R F x f =>
    (Fintype.sum_prod_type _).trans_le (sum_le_sum fun p _ => h p u hu R F x f)

theorem sum_le : ∑ p, ∑ x, (Q.P p).ν u x (A p) ≤ Q.mass + ∑ p, Q.σ p := by
  rw [mass, ← sum_add_distrib]
  exact sum_le_sum fun p _ => ((Q.stable p).le (A p).2).trans (add_le_add_left ((Q.P p).x.bdd.val_mono _ le_top) _)

end Family

def Segments.Apart [CompleteSpace E] (D : Segments E ι η) (u d ℓ : ℝ) : Prop :=
  ∀ K : Finset ι, (∀ x ∈ K, ∀ y ∈ K, d2 (flagInterpolation u D.R (D.F x)) (flagInterpolation u D.R (D.F y)) ^ 2 ≤ 20 * d) → K.card ≤ exp ℓ

end

theorem eventually_small {f : ℝ → ℝ} {c : ℝ} (h : f 0 < c) (k : Continuous f := by fun_prop) : ∀ᶠ t in 𝓝[>] 0, f t ≤ c :=
  ((k.tendsto 0).eventually_le_const h).filter_mono nhdsWithin_le_nhds

variable (fine : Fine (Fintype.card ι) d η n) (hu : u ∈ Set.Ioo 0 1) (hu' : u' ∈ Set.Ioo u 1) (hw : 0 < w₁)
include fine hu hu' hw

theorem mass_le_sum_least_or_exists_split (ε0 : 0 < ε) (hε : Fintype.card ι * ε ≤ d / 128) (τ0 : 0 < τ) : ∀ᶠ σ in 𝓝[>] 0,
    ∀ (E : Type v) [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] (D : Segments E ι η) (ℓ) (Q : Family E ι u),
      D.Apart u d ℓ → Q.Good D w₁ σ → Q.mass / 2 ≤ exp ((u' - u) * ℓ) * ∑ p, (Q.P p).least u' ∨
        ∃ A, (Q.split A).Good D w₁ τ ∧ Q.energy + ε ^ 2 / 2 * Q.mass ≤ (Q.split A).energy := by
  obtain ⟨k, hk, I, m, m0, mn, deep, error⟩ := fine.steps
  have u0 := hu.1
  have θ0 := sub_pos.2 hu.2
  have η0 := fine.mesh.pos
  obtain ⟨w, (w0 : 0 < w), wη, ww, wτ⟩ := (eventually_mem_nhdsWithin.and <|
    (eventually_small (f := fun w => 10 ^ 4 * (n * (k ^ I * w))) (c := u * (1 - u) * η) (by simp; positivity)).and <|
    (eventually_small (f := fun w => u * (1 - u) * (k ^ I * w)) (c := w₁) (by simpa)).and <|
    eventually_small (f := fun w => 300 * w) (c := τ) (by simpa)).exists
  filter_upwards [eventually_small (f := (4 * ·)) (c := w ^ 3) (by simp; positivity),
    eventually_small (f := (·)) (c := u * (1 - u) * w) (by positivity), eventually_small (f := (·)) w0,
    eventually_small (f := (·)) (c := 1 / 8) (by simp)] with σ σ3 σu σw σ1 E _ _ _ _ D ℓ Q apart h
  obtain ⟨N, r, fits⟩ := ((eventually_all.2 fun p => (Q.P p).ready).and h.fits).exists
  have pos := h.pos
  have c0 := inv_pos.2 pos
  obtain ⟨A, tight, fit⟩ := (h.setup hu r fine.mesh).exists_stepDiscrepancy (w := w) hk m0 mn (fun i l =>
    have lo := le_mul_of_one_le_left w0.le (one_le_pow₀ hk.1.le (n := i))
    have hi := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk.1.le l) w0.le
    h.exists_fit_of_semistable_sum hu r fine.mesh (w0.trans_le lo) (by grw [hi, wη]) (σ3.trans (by gcongr)) ⟨σu.trans (by gcongr), by grw [hi, ww]⟩ fits) deep
  by_cases! regular : ∀ x B, (h.setup hu r fine.mesh).q B ≤ 138 * w + 2 * σ → ∑ p, skew ((Q.P p).ν u) x (B p) ≤ Q.mass * ε
  · obtain ⟨K, near, most⟩ := (h.setup hu r fine.mesh).exists_few_endpoints_on_regular_pieces fine.mem (μ := fun p x A => Q.mass⁻¹ * (Q.P p).ν u x (A p))
      (fun p x _ _ l => mul_le_mul_of_nonneg_left (((Q.P p).f x).bdd.val_mono _ (l p)) c0.le)
      (fun p x A B => by simp only [← mul_add]; exact mul_le_mul_of_nonneg_left (((Q.P p).f x).bdd.val_end θ0 ..) c0.le)
      (fun p x e => (congrArg _ (((r p).fresh.term_smul ((r p).f x) D.one ((Q.P p).f x).bdd θ0 (.inl rfl) (one_mul _)).fresh e)).trans
        (mul_assoc ..).symm) (fun _ _ => mul_sum ..) tight (fit.trans error) (fun x B l => by
        refine le_of_eq_of_le ?_ ((inv_mul_le_iff₀ pos).2 (regular x B l))
        simp only [skew, ← mul_sum, mul_div_mul_left _ _ c0.ne', mul_left_comm _ Q.mass⁻¹, ← mul_sub, abs_mul, abs_of_pos c0]
        rfl) hε
    have := sum_le_sum fun p (_ : p ∈ univ) => (Q.stable p).sum_sub_le_exp_mul_least_of_stable hu hu' (apart (K p) (by
      simpa only [Setup.G, Family.Good.setup, Flag.one_smul, flagInterpolation, add_comm] using near p))
    simp only [← mul_sum, sum_sub_distrib, le_inv_mul_iff₀ pos] at this most
    have most : Q.mass * (3 / 4 - σ) ≤ ∑ p, ∑ x ∈ K p, (Q.P p).ν u x ⊤ := most
    exact .inl (by linear_combination this + most + h.small + 2 * Q.mass * σ1)
  obtain ⟨x, B, q, big⟩ := regular
  refine .inr ⟨B, ⟨Q.mass_split B ▸ pos, ?_, ?_⟩, ?_⟩
  · simp only [Setup.q, Family.Good.setup, ← mul_sum, ← mul_sub, inv_mul_le_iff₀ pos] at q
    rw [sum_comm] at q
    simp only [Q.mass_split, Fintype.sum_prod_type, Fin.sum_univ_two, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    nlinarith only [q, h.small, mul_le_mul_of_nonneg_left σw pos.le, mul_le_mul_of_nonneg_left wτ pos.le, mul_pos pos w0]
  · filter_upwards [Q.marked_split B, h.fits] with N a b t m
    have στ : σ ≤ τ := by linarith only [σw, wτ, w0]
    grw [a u hu _ _ (D.withinOneSegments.bdd.smul t) fun x => (D.wF x).bdd.smul t, b t ⟨στ.trans m.1, m.2⟩, Q.mass_split, στ]
  · have := sum_le_sum fun p (_ : p ∈ univ) => Piece.energy_split (u := u) (B p) x ε
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at this
    rw [Family.energy, Family.energy, Fintype.sum_prod_type]
    refine le_trans ?_ this
    linear_combination 2 * ε * big.le + ε ^ 2 * (Q.sum_le B + h.small + Q.mass * σ1 + 3 / 8 * pos.le)

theorem family_mass_le_exp_mul_sum_least : ∃ σ > 0, ∀ (E : Type v) [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] (D : Segments E ι η) (ℓ)
    (Q : Family E ι u), D.Apart u d ℓ → Q.Good D w₁ σ → Q.mass / 2 ≤ exp ((u' - u) * ℓ) * ∑ p, (Q.P p).least u' := by
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (show 0 < d / 128 by linarith [fine.mem.1, fine.mesh.pos]) (Fintype.card ι)
  have key (J : ℕ) : ∃ σ > 0, ∀ (E : Type v) [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] (D : Segments E ι η) (ℓ)
      (Q : Family E ι u), D.Apart u d ℓ → Q.Good D w₁ σ → (2 - J * (ε ^ 2 / 2)) * Q.mass < Q.energy →
      Q.mass / 2 ≤ exp ((u' - u) * ℓ) * ∑ p, (Q.P p).least u' := by
    induction J with
    | zero =>
      refine ⟨1, one_pos, fun E _ _ _ _ D ℓ Q _ h l => ?_⟩
      have : Q.energy ≤ _ := (sum_le_sum fun p _ => (Q.P p).energy_mem.2).trans (Q.sum_le ⊤)
      push_cast at l
      linarith [h.small]
    | succ J ih =>
      obtain ⟨τ, τ0, ih⟩ := ih
      obtain ⟨σ, σ0, step⟩ := (eventually_mem_nhdsWithin.and (mass_le_sum_least_or_exists_split.{v} fine hu hu' hw ε0 hε.le τ0)).exists
      refine ⟨σ, σ0, fun E _ _ _ _ D ℓ Q apart h l => ?_⟩
      obtain k | ⟨A, good, gain⟩ := step E D ℓ Q apart h
      · exact k
      have := ih E D ℓ _ apart good (by rw [Q.mass_split]; push_cast at l; linarith)
      obtain ⟨N, k⟩ := (Q.marked_split A).exists
      specialize k u' ⟨hu.1.trans hu'.1, hu'.2⟩ 0 (fun _ => 0) (bdd_const 0) fun _ => bdd_const 0
      simp only [Piece.marked_zero] at k
      rw [Q.mass_split] at this
      exact this.trans (mul_le_mul_of_nonneg_left k (exp_pos _).le)
  obtain ⟨J, l⟩ := exists_lt_nsmul (show 0 < ε ^ 2 / 2 by positivity) 2
  obtain ⟨σ, σ0, k⟩ := key J
  exact ⟨σ, σ0, fun E _ _ _ _ D ℓ Q apart h => k E D ℓ Q apart h
    ((mul_neg_of_neg_of_pos (by simpa using l) h.pos).trans_le (sum_nonneg fun p _ => (Q.P p).energy_mem.1))⟩

theorem piece_least_le_exp_mul_least : ∀ᶠ σ in 𝓝[>] 0, ∀ (E : Type v) [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] (D : Segments E ι η) (ℓ)
    (P : Piece E ι), D.Apart u d ℓ → 0 < P.least u →
    (∀ᶠ n in atTop, ∀ w ∈ Set.Icc σ w₁, P.marked u n (w • D.R) (w • D.F ·) ≤ P.least u * exp (D.v / 2 * w ^ 2 + σ)) →
    P.least u ≤ 4 * exp ((u' - u) * ℓ) * P.least u' := by
  obtain ⟨τ, τ0, later⟩ := family_mass_le_exp_mul_sum_least.{v} fine hu hu' hw
  filter_upwards [eventually_mem_nhdsWithin, eventually_small (f := (2 * ·)) (c := τ) (by simpa), eventually_small (f := (·)) one_pos]
    with σ (σ0 : 0 < σ) στ σ1 E _ _ _ _ D ℓ P apart pos fits
  obtain ⟨C, k, h, s, ς, stable, small, le⟩ := P.exists_slopes hu (ε := σ / 4) (e := σ / 12 * P.least u) (by positivity) (by positivity)
  let Q : Family E ι u := ⟨Fin k, fun i => P.part h i (s i), fun i => ς i, fun i => stable i i.2⟩
  simp only [sum_range, sum_add_distrib] at small le
  change ∑ p, Q.σ p ≤ _ * Q.mass + _ at small
  change _ ≤ Q.mass + ∑ p, Q.σ p at le
  have m0 : 0 ≤ Q.mass := sum_nonneg fun _ _ => val_nonneg ..
  have two : P.least u ≤ 2 * Q.mass := by nlinarith only [small, le, m0, pos, σ1]
  replace small : ∑ p, Q.σ p ≤ Q.mass * σ := by nlinarith only [small, two, m0, σ0]
  have := later E D ℓ Q apart ⟨by linarith, small.trans (by gcongr; linarith), by
    filter_upwards [P.sum_marked h s, fits] with N a b t m
    refine (a u hu _ _ (D.withinOneSegments.bdd.smul t) fun x => (D.wF x).bdd.smul t).trans ((b t ⟨by linarith [m.1], m.2⟩).trans ?_)
    grw [le, small, ← mul_one_add, add_comm 1, add_one_le_exp, mul_assoc, ← exp_add]
    gcongr _ * exp ?_; linarith⟩
  obtain ⟨N, a⟩ := (P.sum_marked h s).exists
  specialize a u' ⟨hu.1.trans hu'.1, hu'.2⟩ 0 (fun _ => 0) (bdd_const 0) fun _ => bdd_const 0
  simp only [Piece.marked_zero] at a
  linarith [this.trans (mul_le_mul_of_nonneg_left a (exp_pos _).le)]

end FiniteCoverTheory.Pack
