import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Basic

open NumberField Filter Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.MathlibAdelesIsAdeles

theorem isRing (R : Type) [CommRing R] (h : ∀ m : ℕ, IsUnit ((m + 1 : ℕ) : R)) : IsRing R :=
  ⟨add_assoc, zero_add, neg_add_cancel, mul_assoc, mul_comm, one_mul, mul_add, fun m => by
    obtain ⟨y, e⟩ := (h m).exists_right_inv
    exact ⟨y, (congrArg (· * y) (nat_eq (m + 1))).trans e⟩⟩

variable {E : Type} [Field E] [NumberField E] {d : ℕ}

theorem box_iff (b : Fin d → E) (N : ℕ) (x : E) : Box b N x ↔ ∃ r : Fin d → ℚ, (∀ i, N * |r i| ≤ 1) ∧ x = ∑ i, (r i : E) * b i := by
  have key : ∀ (M : ℕ) (m : ℤ), N * m.natAbs ≤ M + 1 ↔ (N : ℚ) * |(m : ℚ) / (M + 1)| ≤ 1 := fun M m => by
    have : (0 : ℚ) < M + 1 := by positivity
    rw [abs_div, abs_of_pos this, ← mul_div_assoc, div_le_one this, ← Nat.cast_le (α := ℚ)]
    simp
  have k2 : ∀ (M : ℕ) (m : Fin d → ℤ), nat (M + 1) * x = comb b m ↔ x = ∑ i, (((m i : ℚ) / (M + 1) : ℚ) : E) * b i := fun M m => by
    have : ((M + 1 : ℕ) : E) ≠ 0 := by exact_mod_cast M.succ_ne_zero
    rw [nat_eq, comb_eq, ← eq_inv_mul_iff_mul_eq₀ this, Finset.mul_sum]
    refine Eq.congr_right (Finset.sum_congr rfl fun i _ => ?_)
    push_cast; ring
  constructor
  · rintro ⟨M, m, h1, h2⟩
    exact ⟨_, fun i => (key M _).1 (h1 i), (k2 M m).1 h2⟩
  · rintro ⟨r, h1, h2⟩
    have hp : 0 < ∏ i, (r i).den := Finset.prod_pos fun i _ => (r i).den_pos
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have : ∀ i, ∃ m : ℤ, (m : ℚ) / (M + 1) = r i := fun i => by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ i)
      refine ⟨(r i).num * c, ?_⟩
      have e : (M : ℚ) + 1 = (r i).den * c := by exact_mod_cast hM.symm.trans hc
      rw [div_eq_iff (by positivity), e, ← mul_assoc, Rat.mul_den_eq_num]
      push_cast; rfl
    choose m hm using this
    exact ⟨M, m, fun i => (key M _).2 (by rw [hm]; exact h1 i), (k2 M m).2 (by simpa only [hm] using h2)⟩

theorem ex_span : ∃ (d : ℕ) (b : Fin d → E), ∀ x, Box b 0 x :=
  ⟨_, Module.finBasis ℚ E, fun x => (box_iff _ _ _).2 ⟨(Module.finBasis ℚ E).repr x, fun i => by simp, by
    simpa only [Rat.smul_def] using ((Module.finBasis ℚ E).sum_repr x).symm⟩⟩

omit [NumberField E] in
theorem mult {ι : Type} [Fintype ι] (f : ι → E) (L : Submodule ℤ E) (h : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ (n : E) * f i ∈ L) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ x ∈ Submodule.span ℤ (Set.range f), (D : E) * x ∈ L := by
  choose n h0 h1 using h
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    have := L.smul_mem (c : ℤ) (h1 i)
    rw [hc]; convert this using 1; simp; ring
  | zero => simp
  | add x y _ _ a b => rw [mul_add]; exact L.add_mem a b
  | smul a x _ h => rw [mul_smul_comm]; exact L.smul_mem a h

omit [NumberField E] in
theorem mem_span (b : Fin d → E) (x : E) : x ∈ Submodule.span ℤ (Set.range b) ↔ ∃ m, comb b m = x := by
  simp only [Submodule.mem_span_range_iff_exists_fun, comb_eq, zsmul_eq_mul]

theorem mem_int (x : E) : x ∈ Submodule.span ℤ (Set.range (integralBasis E)) ↔ ∃ o : 𝓞 E, (o : E) = x := mem_span_integralBasis E

theorem lat (b : Fin d → E) (hb : ∀ x, Box b 0 x) : ∃ D : ℕ, D ≠ 0 ∧ ∀ o : 𝓞 E, ∃ m, comb b m = D * (o : E) := by
  obtain ⟨D, h0, h⟩ := mult (integralBasis E) (Submodule.span ℤ (Set.range b)) fun i => by
    obtain ⟨M, m, -, e⟩ := hb (integralBasis E i)
    exact ⟨M + 1, M.succ_ne_zero, (mem_span _ _).2 ⟨m, by rw [← e, nat_eq]⟩⟩
  exact ⟨D, h0, fun o => (mem_span _ _).1 (h _ ((mem_int _).2 ⟨o, rfl⟩))⟩

theorem small (b : Fin d → E) (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℕ, ∀ N, K ≤ N → ∀ x, Box b N x → ‖mixedEmbedding E x‖ ≤ δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((∑ i, ‖mixedEmbedding E (b i)‖) / δ)
  refine ⟨K + 1, fun N hN x hx => ?_⟩
  obtain ⟨r, h, rfl⟩ := (box_iff _ _ _).1 hx
  have hN' : (K : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN'
  rw [div_lt_iff₀ hδ] at hK
  rw [map_sum]
  refine (norm_sum_le _ _).trans (le_of_mul_le_mul_left ?_ h0)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (hK.le.trans (by nlinarith))
  have : (N : ℝ) * |(r i : ℝ)| ≤ 1 := by exact_mod_cast h i
  rw [← Rat.smul_def, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) this

theorem near (b : Fin d → E) (hb : ∀ x, Box b 0 x) (N : ℕ) : ∀ᶠ z in 𝓝 (0 : mixedEmbedding.mixedSpace E), ∀ x, mixedEmbedding E x = z → Box b N x := by
  choose c h1 h2 using fun i => (box_iff _ _ _).1 (hb (integralBasis E i))
  let L := (mixedEmbedding.latticeBasis E).constr ℝ fun i j => (c i j : ℝ)
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have : ∀ᶠ z in 𝓝 (0 : mixedEmbedding.mixedSpace E), ∀ j, N * |L z j| < 1 := eventually_all.2 fun j =>
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  filter_upwards [this] with z hz x e
  refine (box_iff _ _ _).2 ⟨fun j => ∑ i, (integralBasis E).repr x i * c i j, fun j => ?_, ?_⟩
  · have := (hz j).le
    rw [← e, Module.Basis.constr_apply_fintype] at this
    simp only [Finset.sum_apply, Pi.smul_apply, Module.Basis.equivFun_apply, mixedEmbedding.latticeBasis_repr_apply, smul_eq_mul] at this
    exact_mod_cast this
  · conv_lhs => rw [← (integralBasis E).sum_repr x]
    simp only [Rat.smul_def, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [h2 i]
    simp only [Finset.mul_sum, mul_assoc]

end GeneralLinearForms.RamanujanBridge.MathlibAdelesIsAdeles
