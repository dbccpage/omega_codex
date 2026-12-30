import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces

open Complex
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements

theorem sh_norm (ζ : ℂ) : ‖(toWeil (expUnit₃ ζ)).1.val‖ = Real.exp ζ.re := by
  rw [← norm_exp, ← mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _), ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← sq,
    ← normSq_eq_norm_sq, normSq_apply]
  show (exp ζ).re ^ 2 + (exp ζ).im ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = _
  ring

theorem sh_pos (ζ : ℂ) : WeilReal.pos (toWeil (expUnit₃ ζ)) = 2 * ζ.re := by
  rw [WeilReal.pos, sh_norm, Real.log_pow, Real.log_exp]
  norm_num

theorem sh_phase (ζ : ℂ) : WeilReal.phase (toWeil (expUnit₃ ζ)) = exp (ζ.im * I) := by
  rw [WeilReal.phase, sh_norm]
  show (((exp ζ).re : ℂ) + (exp ζ).im * I) / _ = _
  rw [re_add_im, ofReal_exp, ← exp_sub]
  congr 1
  linear_combination (re_add_im ζ).symm

theorem sh_exists {χ μ} (h : HasShifts χ μ) : ∃ l, ArtinRepresentations₂.Match l μ ∧ ∀ ζ, χ (toWeil (expUnit₃ ζ)) = tx l ζ := by
  have one : ∀ (β : ℝ) ζ, exp (β * WeilReal.pos (toWeil (expUnit₃ ζ)) * I) = tx {-β * I} ζ := fun β ζ => by
    simp only [tx, ex, Multiset.map_singleton, Multiset.sum_singleton, sh_pos]
    congr 1
    simp
    ring
  induction h with
  | zero => exact ⟨0, by simp [ArtinRepresentations₂.Match], fun ζ => by simp [tx]⟩
  | add _ _ h k =>
    obtain ⟨l, a, b⟩ := h
    obtain ⟨l', a', b'⟩ := k
    refine ⟨l + l', ?_, fun ζ => by rw [Pi.add_apply, b, b', tx, tx, tx, Multiset.map_add, Multiset.sum_add]⟩
    unfold ArtinRepresentations₂.Match at a a' ⊢
    simp only [Multiset.map_add]
    rw [add_add_add_comm, a, a', add_add_add_comm]
  | one β =>
    refine ⟨{-β * I}, ?_, one β⟩
    simp only [ArtinRepresentations₂.Match, Multiset.map_singleton]
    rw [add_comm]
    congr 2
    simp
  | sign β =>
    refine ⟨{-β * I}, ?_, fun ζ => by simp only [sh_phase, exp_ne_zero, if_false, mul_one, one]⟩
    simp only [ArtinRepresentations₂.Match, Multiset.map_singleton]
    congr 2
    · ring
    · simp
      ring
  | @induced β n hn =>
    refine ⟨{n / 2 - β * I, -(n / 2) - β * I}, ?_, fun ζ => ?_⟩
    · simp only [ArtinRepresentations₂.Match, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, ← Multiset.singleton_add, Multiset.map_add]
      have e1 : (2 : ℂ) - (n / 2 + 1 - β * I) = 1 - (n / 2 - β * I) := by ring
      have c2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
      have e2 : 1 + conj ((n : ℂ) / 2 - β * I) = 1 - (-(n / 2) - β * I) := by
        simp only [map_sub, map_div₀, map_mul, conj_natCast, conj_ofReal, conj_I, c2]; ring
      have e3 : 1 + conj ((n : ℂ) / 2 + 1 - β * I) = 2 - (-(n / 2) - β * I) := by
        simp only [map_sub, map_add, map_one, map_div₀, map_mul, conj_natCast, conj_ofReal, conj_I, c2]; ring
      rw [e1, e2, e3]
      abel
    · have r : ∀ z : ℂ, 2 * (z.re : ℂ) = z + conj z := fun z => by rw [add_conj]; push_cast; ring
      simp only [tx, ex, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, sh_pos, sh_phase]
      rw [r (exp _ ^ n), ← exp_nat_mul, ← exp_conj, mul_add, ← exp_add, ← exp_add]
      congr 2
      · simp
        ring
      · simp
        ring

theorem sh_unique {l l' : Multiset ℂ} (h : l.map (1 - ·) + l.map (2 - ·) = l'.map (1 - ·) + l'.map (2 - ·)) : l = l' := by
  have c : ∀ (s : Multiset ℂ) z, (s.map (1 - ·) + s.map (2 - ·)).count (1 - z) = s.count z + s.count (z + 1) := fun s z => by
    rw [Multiset.count_add, Multiset.count_map_eq_count' (fun x : ℂ => 1 - x) s sub_right_injective z, show 1 - z = 2 - (z + 1) by ring,
      Multiset.count_map_eq_count' (fun x : ℂ => 2 - x) s sub_right_injective (z + 1)]
  ext z
  by_contra ne
  have all : ∀ k : ℕ, l.count (z + k) ≠ l'.count (z + k) := fun k => by
    induction k with
    | zero => simpa using ne
    | succ k ih =>
      have := (c l (z + k)).symm.trans (h ▸ c l' (z + k))
      rw [Nat.cast_succ, ← add_assoc]
      omega
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => z + k) (fun a b e => by simpa using e) (s := ((l + l').toFinset : Set ℂ)) (fun k => ?_) (Finset.finite_toSet _)
  by_contra hk
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_add, not_or] at hk
  exact all k (by rw [Multiset.count_eq_zero.2 hk.1, Multiset.count_eq_zero.2 hk.2])

theorem s_sh : St_sh := by
  intro χ μ l h m
  obtain ⟨l', m', e⟩ := sh_exists h
  rwa [sh_unique (Eq.trans m (Eq.symm m'))]

end GeneralLinearForms.LanglandsGroupStatements
