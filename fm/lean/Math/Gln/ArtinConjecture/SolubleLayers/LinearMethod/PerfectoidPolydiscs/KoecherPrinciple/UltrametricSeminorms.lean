import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
namespace KoecherPrinciple₂
variable (p : ℕ) [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K]

def ab : K →*₀ ℝ := (powMonoidWithZeroHom (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne').comp normHom

theorem ab_apply (u : K) : ab p u = ‖u‖ ^ Module.finrank ℚ_[p] K := rfl

structure IsUltrametricSeminorm {V : Type} [AddCommGroup V] [Module K V] (s : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ s x
  add : ∀ x y, s (x + y) ≤ max (s x) (s y)
  smul : ∀ (u : K) x, s (u • x) = ab p u * s x

variable {p} (U : Unif p K)

theorem ab_eq_one {u : K} : ab p u = 1 ↔ ‖u‖ = 1 := pow_eq_one_iff_of_nonneg (norm_nonneg u) Module.finrank_pos.ne'
theorem q_pos : 0 < ab p U.π := pow_pos (norm_pos_iff.2 U.ne) _
theorem q_lt : ab p U.π < 1 := pow_lt_one₀ (norm_nonneg _) U.lt Module.finrank_pos.ne'

theorem ab_sub {u v : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ab p (u - v) ≤ 1 :=
  pow_le_one₀ (norm_nonneg (u - v)) (sub_mem (H := LF.O K) hu hv)

include U in
theorem exists_potential (B : ℕ) : ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (u : T → K) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧ (∀ t, ab p (u t) = 1) ∧
    ∀ v : K, ab p v = 1 → B * Fintype.card T ≤ ∑ t, (max ε (ab p (v - u t)))⁻¹ := by
  classical
  have q0 := q_pos U; have q1 := q_lt U
  let Dg := {t : K // t ^ p ^ U.f = t}
  obtain ⟨_, _⟩ := (Nat.card_pos_iff (α := Dg)).1 (U.card_digits.symm ▸ pow_pos hp.1.pos U.f)
  have := Fintype.ofFinite Dg
  have Q : (Fintype.card Dg : ℝ) = (ab p U.π)⁻¹ := by
    rw [← Nat.card_eq_fintype_card, U.card_digits, Nat.cast_pow]; exact eq_inv_of_mul_eq_one_right U.norm_pow
  have one {ε : ℝ} {u v : K} (e0 : 0 < ε) (e1 : ε ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : 1 ≤ (max ε (ab p (u - v)))⁻¹ :=
    (one_le_inv₀ (by positivity)).2 (max_le e1 (ab_sub hu hv))
  have key (n : ℕ) : ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (u : T → K), (∀ t, ‖u t‖ ≤ 1) ∧
      ∀ v : K, ‖v‖ ≤ 1 → n * (1 - ab p U.π) * Fintype.card T ≤ ∑ t, (max (ab p U.π ^ n) (ab p (v - u t)))⁻¹ := by
    induction n with
    | zero => exact ⟨Unit, inferInstance, inferInstance, 0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨T, _, _, u, u1, h⟩ := ih
      have le (t : Dg × T) : ‖t.1 + U.π * u t.2‖ ≤ 1 := (LF.O K).add_mem _ _ (LF.norm_digit U t.1.2) ((LF.O K).mul_mem _ _ U.lt.le (u1 _))
      refine ⟨Dg × T, inferInstance, inferInstance, _, le, fun v hv => ?_⟩
      obtain ⟨d, ⟨d1, d2⟩, -⟩ := U.existsUnique_digit hv
      have e := Finset.single_le_sum (fun d _ => Finset.sum_nonneg (s := .univ) fun t _ =>
        sub_nonneg.2 (one (pow_pos q0 (n + 1)) (pow_le_one₀ q0.le q1.le) hv (le (d, t)))) (Finset.mem_univ ⟨d, d1⟩)
      have e' (t) : (max (ab p U.π ^ (n + 1)) (ab p (v - (d + U.π * u t))))⁻¹ = (ab p U.π)⁻¹ * (max (ab p U.π ^ n) (ab p ((v - d) / U.π - u t)))⁻¹ := by
        rw [← mul_inv, mul_max_of_nonneg _ _ q0.le, ← map_mul, mul_sub, mul_div_cancel₀ _ U.ne, pow_succ', sub_sub]
      simp only [e', Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Q] at e
      grw [← h _ (by rw [norm_div]; exact div_le_one_of_le₀ (U.max _ d2) (norm_nonneg _)), le_sub_iff_add_le] at e
      rw [Fintype.sum_prod_type, Fintype.card_prod]; refine le_trans (le_of_eq ?_) e
      push_cast [Q]; field_simp; ring
  obtain ⟨n, hn⟩ := exists_nat_ge (B / (1 - ab p U.π)); rw [div_le_iff₀ (sub_pos.2 q1)] at hn
  obtain ⟨T, _, _, u, u1, h⟩ := key n
  have e1 := pow_le_one₀ q0.le q1.le (n := n)
  refine ⟨T, ‹_›, ‹_›, fun t => if ‖u t‖ = 1 then u t else 1, _, pow_pos q0 n, e1, fun t => by dsimp only; split_ifs <;> simp [ab_eq_one, *], fun v hv => ?_⟩
  rw [ab_eq_one] at hv; grw [hn, h v hv.le]
  refine Finset.sum_le_sum fun t _ => ?_
  dsimp only; split_ifs with e; · rfl
  rw [(ab_eq_one (u := v - u t)).2, max_eq_right e1, inv_one]; · exact one (pow_pos q0 n) e1 hv.le norm_one.le
  rw [sub_eq_neg_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> simp [hv, e, u1]

variable {V : Type} [AddCommGroup V] [Module K V] {s : V → ℝ} (h : IsUltrametricSeminorm p (K := K) s) {x y : V}
include h

theorem IsUltrametricSeminorm.neg (x) : s (-x) = s x := by simpa [ab_apply] using h.smul (-1) x
theorem IsUltrametricSeminorm.sub (x y) : s (x - y) ≤ max (s x) (s y) := by simpa only [h.neg, sub_eq_add_neg] using h.add x (-y)

theorem IsUltrametricSeminorm.sub_eq (ne : s x ≠ s y) : s (x - y) = max (s x) (s y) := by
  have a := h.sub x y; have b := h.add (x - y) y; have c := h.sub x (x - y)
  rw [sub_add_cancel] at b; rw [sub_sub_cancel] at c
  grind

theorem IsUltrametricSeminorm.size_eq {ι : Type} {I : Finset ι} {y : ι → V} {m w t : ℝ} (hy : ∀ i ∈ I, s (y i) = m) (m0 : 0 < m) (w0 : 0 ≤ w) (t0 : 0 < t)
    (e : ∑ i ∈ I, ((s (x - y i))⁻¹ - m⁻¹) + (if w = 0 then 1 else 0) * ((s x)⁻¹ - m⁻¹) = w * t) : s x = m := by
  by_contra ne
  rw [Finset.sum_congr rfl fun i hi => by rw [h.sub_eq (by rwa [hy i hi]), hy i hi], Finset.sum_const] at e
  obtain l | l := lt_or_gt_of_ne ne
  · by_cases z : w = 0 <;> simp [l.le, z, sub_eq_zero, ne, t0.ne'] at e
  have a := sub_neg.2 (inv_strictAnti₀ m0 l); have b := nsmul_nonpos a.le I.card
  rw [max_eq_left l.le] at e; split_ifs at e with z
  exacts [by nlinarith, by linarith [mul_pos (w0.lt_of_ne' z) t0]]

theorem IsUltrametricSeminorm.potential {T : Type} [Fintype T] {u : T → K} {v : K} {ε : ℝ} (ne : ∀ t, s (x - u t • y) ≠ 0) (le : s (x - v • y) ≤ ε * s y) (t) :
    (max ε (ab p (v - u t)))⁻¹ * (s y)⁻¹ ≤ (s (x - u t • y))⁻¹ := by
  rw [← mul_inv, max_mul_of_nonneg _ _ (h.nonneg y), ← h.smul]
  refine inv_anti₀ ((h.nonneg _).lt_of_ne' (ne t)) ?_
  grw [← le, ← h.add, sub_smul, sub_add_sub_cancel]

theorem IsUltrametricSeminorm.sep {J : Type} [LinearOrder J] {e : J → V} {σ : J → ℝ} {m ε : ℝ} (m0 : 0 < m) (hσ : ∀ j, σ j ∈ Set.Ioc (ab p U.π) 1) (e1 : ε ≤ 1)
    (he : ∀ j, s (e j) = m * σ j) (H : ∀ j, ∀ i < j, σ i = σ j → ∀ u : K, ab p u = 1 → ε * s (e i) ≤ s (e j - u • e i))
    {i j} (ne : i ≠ j) (u : K) : ε * s (e i) ≤ s (e i - u • e j) := by
  have q0 := q_pos U; have q1 := q_lt U
  by_cases eq : s (e i) = s (u • e j); swap
  · rw [h.sub_eq eq]; exact le_max_of_le_left (mul_le_of_le_one_left (h.nonneg _) e1)
  rw [h.smul, he, he, mul_left_comm, mul_right_inj' m0.ne'] at eq
  obtain ⟨a, b⟩ := hσ i; obtain ⟨c, d⟩ := hσ j
  have u0 : u ≠ 0 := by rintro rfl; rw [map_zero] at eq; linarith
  have key {u : K} {i j} (eq : σ i = ab p u * σ j) : 1 ≤ ‖u‖ := not_lt.1 fun l => by
    have : ab p u ≤ ab p U.π := pow_le_pow_left₀ (norm_nonneg _) (U.max u l) _
    nlinarith [(hσ i).1, (hσ j).1, (hσ j).2]
  have u1 : ab p u = 1 := ab_eq_one.2 (le_antisymm (by
    simpa [one_le_inv_iff₀, u0] using key (u := u⁻¹) (i := j) (j := i) (by simp [eq, u0])) (key eq))
  rw [u1, one_mul] at eq
  obtain l | l := lt_or_gt_of_ne ne
  · refine (H j i l eq u⁻¹ (by simp [u1])).trans_eq ?_
    rw [← one_mul (s _), ← u1, ← h.smul, smul_sub, smul_inv_smul₀ u0, ← h.neg, neg_sub]
  · rw [he, eq, ← he]; exact H i j l eq.symm u u1

end KoecherPrinciple₂
end ArtinSoluble.L.BerkovichSpaces
