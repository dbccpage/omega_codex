import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Slopes
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}

theorem norm_iterate_eq (hs : ∀ x, ‖si x‖ = ‖x‖) (i : ℕ) (x : K) : ‖si^[i] x‖ = ‖x‖ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', hs, ih]

theorem iterate_map_finset_sum {ι : Type} (s : Finset ι) (f : ι → K) (i : ℕ) :
    si^[i] (∑ j ∈ s, f j) = ∑ j ∈ s, si^[i] (f j) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem Nul_iff_eventually_norm_le {m : ℕ → K} : IsNullSequence₃ m ↔ ∀ ε > 0, ∃ N, ∀ n, N ≤ n → ‖m n‖ ≤ ε := by
  unfold IsNullSequence₃
  rw [Metric.tendsto_atTop]
  simp only [dist_zero_right]
  constructor
  · intro h ε he
    obtain ⟨N, hN⟩ := h ε he
    exact ⟨N, fun n hn => (hN n hn).le⟩
  · intro h ε he
    obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
    exact ⟨N, fun n hn => by have := hN n hn; linarith⟩

theorem exists_norm_le_of_isNullSequence {m : ℕ → K} (h : IsNullSequence₃ m) : ∃ B > 0, ∀ n, ‖m n‖ ≤ B := by
  obtain ⟨B, hB⟩ := (Tendsto.norm h).bddAbove_range
  exact ⟨max B 1, by positivity, fun n => le_max_of_le_left (hB ⟨n, rfl⟩)⟩

theorem isNullSequence_single (k : ℕ) (c : K) : IsNullSequence₃ (Pi.single k c : ℕ → K) := by
  refine Nul_iff_eventually_norm_le.2 fun ε he => ⟨k + 1, fun n hn => ?_⟩
  rw [Pi.single_eq_of_ne (by omega)]; simpa using he.le

private def cv (si : K ≃+* K) (a : ℕ → K) : AddMonoid.End (ℕ → K) :=
  AddMonoidHom.mk' (fun b n => ∑ i ∈ Finset.range (n + 1), a i * si^[i] (b (n - i))) (by
    intro b c; funext n
    simp only [Pi.add_apply, iterate_map_add, mul_add, Finset.sum_add_distrib])

private theorem twistedConvolution_apply (a b : ℕ → K) (n : ℕ) :
    cv si a b n = ∑ i ∈ Finset.range (n + 1), a i * si^[i] (b (n - i)) := rfl

private theorem twistedConvolution_one (a : ℕ → K) : cv si a (Pi.single 0 1) = a := by
  funext n
  rw [twistedConvolution_apply, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [iterate_map_one]
  · intro i hi
    have := Finset.mem_range.1 hi
    rw [Pi.single_eq_of_ne (by omega), iterate_map_zero, mul_zero]

private theorem twistedConvolution_assoc (a b : ℕ → K) : cv si (cv si a b) = cv si a * cv si b := by
  refine AddMonoidHom.ext fun c => funext fun n => ?_
  change cv si (cv si a b) c n = cv si a (cv si b c) n
  simp only [twistedConvolution_apply, iterate_map_finset_sum, Finset.sum_mul, Finset.mul_sum, iterate_map_mul]
  have := Finset.sum_range_diag_flip (n + 1)
    (fun i j => a i * (si^[i] (b j) * si^[i] (si^[j] (c (n - i - j)))))
  refine Eq.trans ?_ (this.trans ?_)
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [← Function.iterate_add_apply, show i + (k - i) = k by omega,
      show n - i - (k - i) = n - k by omega, mul_assoc]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [show n + 1 - k = n - k + 1 by omega]

private theorem Nul_cv₂ [IsUltrametricDist K] (hs : ∀ x, ‖si x‖ = ‖x‖) {a b : ℕ → K}
    (ha : IsNullSequence₃ a) (hb : IsNullSequence₃ b) : IsNullSequence₃ (cv si a b) := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_le_of_isNullSequence ha
  obtain ⟨B, hB, hB'⟩ := exists_norm_le_of_isNullSequence hb
  refine Nul_iff_eventually_norm_le.2 fun ε he => ?_
  obtain ⟨M, hM⟩ := Nul_iff_eventually_norm_le.1 ha (ε / B) (by positivity)
  obtain ⟨N, hN⟩ := Nul_iff_eventually_norm_le.1 hb (ε / A) (by positivity)
  refine ⟨M + N, fun n hn => ?_⟩
  rw [twistedConvolution_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he.le fun i hi => ?_
  rw [norm_mul, norm_iterate_eq hs]
  by_cases h : M ≤ i
  · calc _ ≤ ε / B * B := mul_le_mul (hM i h) (hB' _) (norm_nonneg _) (by positivity)
      _ = ε := by field_simp
  · calc _ ≤ A * (ε / A) := mul_le_mul (hA' i) (hN _ (by omega)) (norm_nonneg _) hA.le
      _ = ε := by field_simp

private def sub [IsUltrametricDist K] (hs : ∀ x, ‖si x‖ = ‖x‖) : Subring (AddMonoid.End (ℕ → K)) where
  carrier := {f | ∃ a, IsNullSequence₃ a ∧ cv si a = f}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, Nul_cv₂ hs ha hb, twistedConvolution_assoc a b⟩
  one_mem' := ⟨Pi.single 0 1, isNullSequence_single _ _, AddMonoidHom.ext fun c => funext fun n => by
    change cv si _ c n = c n
    rw [twistedConvolution_apply, Finset.sum_range_succ']; simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, by simpa [IsNullSequence₃, Pi.add_def] using Tendsto.add ha hb, AddMonoidHom.ext fun c => funext fun n => ?_⟩
    change cv si _ c n = cv si a c n + cv si b c n
    simp [twistedConvolution_apply, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨0, tendsto_const_nhds, AddMonoidHom.ext fun c => funext fun n => by
    change cv si _ c n = 0
    simp [twistedConvolution_apply]⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simpa [IsNullSequence₃, Pi.neg_def] using Tendsto.neg ha, AddMonoidHom.ext fun c => funext fun n => ?_⟩
    change cv si _ c n = -cv si a c n
    simp [twistedConvolution_apply]

theorem s1_holds : S1 := by
  intro K _ _ _ si hs
  refine ⟨sub hs, inferInstance,
    AddMonoidHom.mk' (fun f => (f.1 : AddMonoid.End (ℕ → K)) (Pi.single 0 1)) (fun _ _ => rfl), ?_, ?_, rfl, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ h
    have h' : cv si a (Pi.single 0 1) = cv si b (Pi.single 0 1) := h
    rw [twistedConvolution_one, twistedConvolution_one] at h'
    subst h'; rfl
  · intro a
    constructor
    · rintro ⟨⟨_, b, hb, rfl⟩, rfl⟩
      change IsNullSequence₃ (cv si b (Pi.single 0 1))
      rwa [twistedConvolution_one]
    · intro ha
      exact ⟨⟨_, a, ha, rfl⟩, twistedConvolution_one a⟩
  · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ n
    change cv si a (cv si b (Pi.single 0 1)) n = ∑ i ∈ Finset.range (n + 1),
      cv si a (Pi.single 0 1) i * si^[i] (cv si b (Pi.single 0 1) (n - i))
    rw [twistedConvolution_one, twistedConvolution_one, twistedConvolution_apply]

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
