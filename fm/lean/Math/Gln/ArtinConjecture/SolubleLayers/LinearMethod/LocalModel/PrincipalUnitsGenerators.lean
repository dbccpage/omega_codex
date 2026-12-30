import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas

open Filter Topology IsUltrametricDist

namespace ArtinSoluble.L.Loc.LocalModelProperties
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_of_near {x : K} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)

theorem norm_le_of_add {x y z : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (e : z = x + y) : ‖z‖ ≤ r :=
  e ▸ (norm_add_le_max _ _).trans (max_le hx hy)

variable (K) in
def nearUnits {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Subgroup Kˣ where
  carrier := {u | ‖u.1 - 1‖ < r}
  one_mem' := by simpa
  mul_mem' {a b} (ha : _ < r) (hb : _ < r) := (norm_le_of_add (x := a * (b.1 - 1)) (y := a - 1)
    (by simp [norm_of_near (ha.trans h1)]) (le_max_left _ _) (by push_cast; ring)).trans_lt (max_lt ha hb)
  inv_mem' {a} (ha : _ < r) := show ‖a⁻¹.1 - 1‖ < r by
    rwa [show a⁻¹.1 - 1 = (1 - a) / a by simp [sub_div], norm_div, norm_of_near (ha.trans h1), div_one, norm_sub_rev]

theorem exists_gens [ProperSpace K] {p : ℕ} {r : ℝ} (hr : ‖(p : K)‖ = r) (r0 : 0 < r) (r1 : r < 1) :
    ∃ T : Set Kˣ, T.Finite ∧ (∀ t ∈ T, ‖t.1 - 1‖ ≤ r ^ 2) ∧
      ∀ V : Subgroup Kˣ, (V : Set Kˣ) ∈ 𝓝 1 → T ⊆ V → ∀ u : Kˣ, ‖u.1 - 1‖ ≤ r ^ 2 → u ∈ V := by
  have le {a b : ℕ} (h : a ≤ b) := pow_le_pow_of_le_one r0.le r1.le h
  have one {x : K} {n} (h : ‖x - 1‖ ≤ r ^ (n + 1)) := norm_of_near (h.trans_lt (pow_lt_one₀ r0.le r1 n.succ_ne_zero))
  obtain ⟨T, sub, fin, cov⟩ := (isCompact_closedBall (1 : K) (r ^ 2)).finite_cover_balls (pow_pos r0 3)
  replace sub {t} (h : t ∈ T) := mem_closedBall_iff_norm.1 (sub h)
  refine ⟨Units.val ⁻¹' T, fin.preimage Units.val_injective.injOn, fun t => sub, fun V hV hT => ?_⟩
  have A (n) (x : K) (hx : ‖x‖ ≤ r ^ (n + 2)) : ∃ t ∈ V, ‖t.1 - 1 - x‖ ≤ r ^ (n + 3) := by
    induction n generalizing x with
    | zero =>
      obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.1 (@cov (1 + x) (by simpa using hx))
      exact ⟨.mk0 t (norm_ne_zero_iff.1 (ne_zero_of_eq_one (one (sub ht)))), hT ht,
        by simpa [sub_sub] using (mem_ball_iff_norm'.1 h).le⟩
    | succ n ih =>
      obtain ⟨y, rfl⟩ : ∃ y, p * y = x := ⟨_, mul_div_cancel₀ _ (norm_pos_iff.1 (hr ▸ r0))⟩
      rw [norm_mul, hr, pow_succ', mul_le_mul_iff_right₀ r0] at hx
      obtain ⟨t, ht, h⟩ := ih y hx
      have k : ‖t.1 - 1‖ ≤ r ^ (n + 2) := norm_le_of_add (h.trans (le (by omega))) hx (by ring)
      have bin (m : ℕ) : ‖t.1 ^ m - 1 - m * (t - 1)‖ ≤ r ^ (n + 4) := by
        induction m with
        | zero => simpa using (pow_pos r0 _).le
        | succ m ih =>
          refine norm_le_of_add (x := t * (t.1 ^ m - 1 - m * (t - 1))) (y := m * (t - 1) ^ 2)
            (by rwa [norm_mul, one k, one_mul]) ?_ (by push_cast; ring)
          grw [norm_mul, norm_natCast_le_one, one_mul, norm_pow, k, ← pow_mul]; exact le (by omega)
      exact ⟨t ^ p, pow_mem ht p, norm_le_of_add (y := p * (t.1 - 1 - y)) (bin p)
        (by grw [norm_mul, hr, h, ← pow_succ']) (by push_cast; ring)⟩
  rw [Units.isEmbedding_val₀.nhds_eq_comap, ((Metric.nhds_basis_closedBall_pow r0 r1).comap _).mem_iff] at hV
  obtain ⟨N, -, hN⟩ := hV
  refine Nat.decreasingInduction (motive := fun n _ => ∀ u : Kˣ, ‖u.1 - 1‖ ≤ r ^ (n + 2) → u ∈ V) (fun n _ ih u hu => ?_)
    (fun u hu => hN (mem_closedBall_iff_norm.2 (hu.trans (le (by omega))))) N.zero_le
  obtain ⟨t, ht, h⟩ := A n _ hu
  simpa using div_mem ht (ih (t / u) (by simpa [div_sub_one, one hu] using h))

end ArtinSoluble.L.Loc.LocalModelProperties
