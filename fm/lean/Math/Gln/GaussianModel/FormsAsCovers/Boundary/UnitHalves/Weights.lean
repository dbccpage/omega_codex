import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Atoms
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.LevelSetGluing

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Grand.𝔸 Set
open FormsAsCovers.Infinity.Patch (IsFamily)
open Grand.Chain (box)
variable {n D M : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {w r : ℝ} {u v : P → ℝ}

theorem Tiny.exists_size (t : Tiny c u) (h : HasUnits c) : ∃ M, SizeLE u M := by
  obtain ⟨N, -, C, hC, l⟩ := t.exists_pos
  obtain ⟨M, s⟩ := ((h.convex_z.add ((IsConvex.of_unit (h.unit (Chain.shrink N (Chain.origin n)))).max .zero)).const_mul hC.le).exists_size
  exact ⟨M, fun p => (l p).trans (s.le p)⟩

def Nearly (c : P → Chain n) (u : P → ℝ) : Prop := ∃ v, IsConvex v ∧ Tiny c fun p => u p - v p

namespace Nearly

theorem of_tiny : Nearly c u → (Tiny c fun p => v p - u p) → Nearly c v | ⟨_, h, s⟩, t => ⟨_, h, (t.add s).congr (by simp)⟩

theorem add : Nearly c u → Nearly c v → Nearly c fun p => u p + v p | ⟨_, h, s⟩, ⟨_, k, t⟩ => ⟨_, h.add k, (s.add t).congr fun p => by ring⟩

theorem mul : Nearly c u → 0 ≤ r → Nearly c fun p => r * u p | ⟨_, h, s⟩, l => ⟨_, h.const_mul l, (s.mul r).congr fun p => by ring⟩

end Nearly

theorem nearly_cutTime (h : HasUnits c) (hw : 0 < w) : Nearly c fun p => -cutTime (c p) w :=
  have ⟨v, k, t⟩ := (isCut (Half.dim_ne_zero c) hw).concave h
  ⟨v, k, t.neg.congr fun p => by ring⟩

namespace Half.AtomFamily
variable (C : AtomFamily c w r D M) {p : P} {x : Euc (Fin n)}

open Classical in
def label (x : Euc (Fin n)) (p : P) : Fin n → 𝔸 := if h : ∃ a : C.Atom p, ‖real (C.pos a) - x‖ ≤ r / 2 then C.pos h.choose else 0

open Classical in
def life (x : Euc (Fin n)) (p : P) : ℝ := if h : ∃ a : C.Atom p, ‖real (C.pos a) - x‖ ≤ r / 2 then C.age h.choose else 0

theorem eq_of_near {a b : C.Atom p} (h : ‖real (C.pos a) - x‖ ≤ r / 2) (k : ‖real (C.pos b) - x‖ ≤ r / 2) : a = b :=
  C.apart a b (by grw [← sub_sub_sub_cancel_right _ _ x, norm_sub_le, h, k, add_halves])

theorem label_eq {a : C.Atom p} (h : ‖real (C.pos a) - x‖ ≤ r / 2) : C.label x p = C.pos a ∧ C.life x p = C.age a := by
  have e : ∃ a : C.Atom p, ‖real (C.pos a) - x‖ ≤ r / 2 := ⟨a, h⟩
  simp only [label, life, e, dite_true, C.eq_of_near e.choose_spec h, and_self]

theorem duration_eq_zero_or_exists_atom (x p) : C.life x p = 0 ∨ ∃ a : C.Atom p, ‖real (C.pos a) - x‖ ≤ r / 2 ∧ C.label x p = C.pos a ∧ C.life x p = C.age a :=
  (em' (∃ a : C.Atom p, ‖real (C.pos a) - x‖ ≤ r / 2)).imp (dite_eq_right ·) fun ⟨a, h⟩ => ⟨a, h, C.label_eq h⟩

theorem duration_nonneg (x p) : 0 ≤ C.life x p := (C.duration_eq_zero_or_exists_atom x p).elim (·.ge) fun ⟨a, _, _, e⟩ => e ▸ (C.age_pos a).le

theorem hasSum_local {F : (Fin n → 𝔸) → ℝ} (h : ∀ v, F v ≠ 0 → ‖real v - x‖ ≤ r / 2) (p : P) :
    HasSum (fun a : C.Atom p => F (C.pos a) * C.age a) (F (C.label x p) * C.life x p) := by
  obtain z | ⟨a, near, e, e'⟩ := C.duration_eq_zero_or_exists_atom x p
  · have (a : C.Atom p) : F (C.pos a) = 0 := by_contra fun m => (C.age_pos a).ne (z.symm.trans (C.label_eq (h _ m)).2)
    simp [this, z]
  · rw [e, e']
    exact hasSum_single a fun b => not_imp_comm.1 fun m => C.eq_of_near (h _ (left_ne_zero_of_mul m)) near

def Lipschitz (s : Finset (Euc (Fin n))) (K : ℝ) (ω : P → ℝ) : Prop :=
  ∀ p q, ∀ d ≥ 0, (∀ x ∈ s, C.label x p - C.label x q ∈ box d M) → |ω p - ω q| ≤ K * d

theorem exists_convex (h : HasUnits c) (j : ℕ) (K : ℝ) : ∃ A, ∀ {s : Finset (Euc (Fin n))} {b : Euc (Fin n) → P → ℝ} {ω u R H E : P → ℝ},
    s.card = j → IsConvex H → IsConvex (fun p => R p + H p) → (∃ M, ∀ p, u p + E p ≤ M * majorant p) → (∀ p, 0 ≤ u p) → (∀ p, ω p ∈ Icc 0 1) →
    C.Lipschitz s K ω → (∀ x ∈ s, ∀ p, 0 ≤ b x p ∧ u p ≤ b x p + E p ∧ ∀ a : C.Atom p, ‖real (C.pos a) - x‖ ≤ 3 / 8 * r → C.age a = b x p) →
    (∀ p, 0 < ω p → E p < u p → ∀ x ∈ s, ∃ a : C.Atom p, ‖real (C.pos a) - x‖ ≤ r / 4) →
    (∀ p, |R p - u p - ∑ x ∈ s, (cutTime (c p) w - b x p)| ≤ E p) → ∃ V, IsConvex V ∧ ∀ p, |ω p * u p + H p - V p| ≤ 8 * E p + A * C.Z p := by
  classical
  have hr := C.radius_pos
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max 8 (2 * K * r)) (one_lt_two (α := ℝ))
  rw [max_lt_iff] at hm
  have small (k : ℕ) : r / 2 ^ (k + m) ≤ r / 8 := by gcongr; grw [hm.1]; gcongr <;> simp
  refine ⟨4 * ((j + 1) * (m + 1)), fun {s b ω u R H E} card hH hR ⟨M₁, size⟩ hu hω lip hb near err => ?_⟩
  obtain ⟨M₂, size'⟩ := (C.tiny.mul ((j + 1) * (m + 1))).exists_size h
  have hE (p : P) := (abs_nonneg _).trans (err p)
  simp only [abs_le, Finset.sum_sub_distrib] at err
  have cost (k : ℕ) (p : P) : 0 ≤ ((k + m : ℕ) + 1) * C.Z p ∧ 0 ≤ j * (((k + m : ℕ) + 1) * C.Z p) ∧
      2 * E p + (j + 1) * (((k + m : ℕ) + 1) * C.Z p) ≤ (k + 1) * (2 * E p + (j + 1) * (m + 1) * C.Z p) := by
    have := hE p
    have := C.nonneg p
    have : 0 ≤ k * (2 * E p + (j + 1) * m * C.Z p) := by positivity
    exact ⟨by positivity, by positivity, by push_cast; linarith⟩
  let Q (t : ℝ) := {q // t ≤ ω q ∧ ∀ x ∈ s, ∃ a : C.Atom q, ‖real (C.pos a) - x‖ ≤ r / 4}
  have lab {t} (q : Q t) {x} (m : x ∈ s) : finite (C.label x q.1) ∈ lattice (Fin n) (D : ℚ)⁻¹ ∧ r < ‖real (C.label x q.1)‖ ∧
      ‖real (C.label x q.1) - x‖ ≤ r / 4 := by
    obtain ⟨a, l⟩ := q.2.2 x m
    rw [(C.label_eq (a := a) (by linarith)).1]; exact ⟨C.mem a, C.far a, l⟩
  let T (k : ℕ) (t : ℝ) (q : Q t) (p : P) := -∑ x ∈ s, C.T (k + m) (C.label x q.1) p
  have fam (k : ℕ) (t : ℝ) : IsFamily (T k t) := by
    convert IsFamily.sum .univ fun x : s => C.probes (k + m) (u := fun q : Q t => C.label x q.1) (R := ‖x.1‖ + r / 4)
      (fun q => ⟨by grw [← (lab q x.2).2.2]; exact norm_le_norm_add_norm_sub' .., (lab q x.2).1⟩) (-1) using 3
    simp [T, ← Finset.sum_attach s]
  have low (k : ℕ) {t} (q : Q t) (p : P) {x} (mem : x ∈ s) {ρ : ℝ} (o : 0 ≤ ρ) (l : C.label x p - C.label x q.1 ∈ box (r / 2 ^ (k + m)) M → b x p ≤ ρ) :
      cutTime (c p) w - C.T (k + m) (C.label x q.1) p ≤ ρ + ((k + m : ℕ) + 1) * C.Z p := by
    have := C.lower (k + m) (p := p) (lab q mem).1 (lab q mem).2.1 o fun a near => ?_
    · linarith
    have : ‖real (C.pos a) - x‖ ≤ 3 / 8 * r := by
      grw [norm_sub_le_norm_sub_add_norm_sub _ (real (C.label x q.1)), ← map_sub, near.1, small, (lab q mem).2.2]; linarith
    exact ((hb x mem p).2.2 a this).trans_le (l ((C.label_eq (a := a) (x := x) (by linarith)).1 ▸ near))
  let B (k : ℕ) (t : ℝ) (p : P) := if Nonempty (Q t) then max 0 (R p + ⨆ q, T k t q p) else 0
  have le_iff {k t p} {y : ℝ} : B k t p ≤ y ↔ 0 ≤ y ∧ ∀ q, R p + T k t q p ≤ y := by
    dsimp only [B]
    split_ifs with e
    · simp only [max_le_iff, ← le_sub_iff_add_le', ciSup_le_iff ((fam k t).bddAbove p)]
    · exact (and_iff_left fun q => (e ⟨q⟩).elim).symm
  have ge (k : ℕ) (t : ℝ) (p : P) := le_iff.1 (le_refl (B k t p))
  obtain ⟨V, cV, hV⟩ := exists_convex_of_levels (B := B) (E := fun p => 2 * E p + (j + 1) * (m + 1) * C.Z p) (M := 2 * M₁ + M₂) hH
    (fun k t => by
      by_cases e : Nonempty (Q t)
      · exact (hH.max (hR.add (fam k t).convex)).congr fun p => by simp only [B, e, ite_true, ← max_add_add_right, zero_add, add_right_comm]
      · simpa only [B, e, ite_false, zero_add])
    (fun k t p => (ge k t p).1) (fun k p t t' l => le_iff.2 ⟨(ge ..).1, fun q => (ge k t p).2 ⟨q.1, l.trans q.2.1, q.2.2⟩⟩) hu
    (fun p => by have := hE p; have := C.nonneg p; positivity) (fun p => by linarith [size p, size'.le p, hu p]) hω
    (fun k t p => le_iff.2 ⟨by linarith [cost k p, hu p, hE p], fun q => by
      have := Finset.sum_le_sum fun x mem => low k q p mem (hb x mem p).1 fun _ => le_rfl
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const (_ * _), card, nsmul_eq_mul] at this
      dsimp only [T]; linarith [cost k p, err p, hE p]⟩)
    (fun k t p far => le_iff.2 ⟨by linarith [cost k p, hE p], fun q => by
      obtain ⟨y, mem, no⟩ : ∃ x ∈ s, C.label x p - C.label x q.1 ∉ box (r / 2 ^ (k + m)) M := by
        by_contra! all
        have : K * (r / 2 ^ (k + m)) ≤ 2⁻¹ ^ (k + 1) := by rw [inv_pow, pow_add, pow_succ]; field_simp; linarith
        linarith [abs_le.1 (lip _ _ _ (by positivity) all), q.2.1]
      have := Finset.sum_le_sum fun x mem => low k q p mem (ρ := b x p - if x = y then b x p else 0) (by split_ifs <;> simp [(hb x mem p).1])
        fun yes => by rw [ite_eq_right (by rintro rfl; exact no yes), sub_zero]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const (_ * _), card, nsmul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq_of_mem' _ _ _ mem] at this
      dsimp only [T]; linarith [cost k p, err p, (hb y mem p).2.1]⟩)
    (fun k p pos => by
      by_contra! lt
      have o := (ge k (ω p) p).1
      have N := near p pos (by linarith [cost k p, hE p])
      have : ∑ x ∈ s, C.T (k + m) (C.label x p) p ≤ ∑ x ∈ s, (cutTime (c p) w - b x p + ((k + m : ℕ) + 1) * C.Z p) := Finset.sum_le_sum fun x mem => by
        obtain ⟨a, l⟩ := N x mem
        obtain ⟨-, le, e⟩ := hb x mem p
        rw [← e a (by linarith)] at le ⊢
        rw [(C.label_eq (a := a) (by linarith)).1]
        exact C.upper _ a (by linarith [cost k p, hE p])
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const (_ * _), card, nsmul_eq_mul] at this
      have G := (ge k (ω p) p).2 ⟨p, le_rfl, N⟩
      dsimp only [T] at G; linarith [cost k p, err p, hE p])
  exact ⟨V, cV, fun p => (hV p).trans_eq (by ring)⟩

theorem exists_duration_le_pow_mul_majorant : ∃ (m : ℕ) (A : ℝ), ∀ x p, C.life x p ≤ (1 + ‖x‖) ^ m * A * majorant p := by
  obtain ⟨m, A, H⟩ := C.growth
  have hr := C.radius_pos
  refine ⟨m, (1 + r) ^ m * A, fun x p => ?_⟩
  rw [← mul_assoc, mul_assoc _ A, ← mul_pow]
  obtain z | ⟨a, near, -, e⟩ := C.duration_eq_zero_or_exists_atom x p
  · grw [z, ← H p ∅]; simp
  have := C.age_pos a
  have l : 1 + ‖real (C.pos a)‖ ≤ (1 + ‖x‖) * (1 + r) := by nlinarith [norm_le_norm_add_norm_sub' (real (C.pos a)) x, norm_nonneg x]
  grw [e, ← H p {a}, Finset.sum_singleton, ← l, mul_div_cancel₀ _ (by positivity)]

end Half.AtomFamily
end FormsAsCovers.Boundary
