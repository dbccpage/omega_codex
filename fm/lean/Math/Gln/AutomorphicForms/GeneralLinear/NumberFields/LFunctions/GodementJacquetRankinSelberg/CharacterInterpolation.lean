import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Lemmas

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.TestFunctionsFourierInversion

theorem lebesgue {X : Type} [NormedAddCommGroup X] [ProperSpace X] {φ : X → ℂ} (h : IsLocallyConstant φ) (R : ℝ) :
    ∃ ε > 0, ∀ x y, ‖x‖ ≤ R → ‖y - x‖ < ε → φ y = φ x := by
  obtain ⟨ε, h0, hε⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : X) R) (c := fun c => φ ⁻¹' {c}) (fun c => h _)
    fun x _ => Set.mem_iUnion.2 ⟨φ x, rfl⟩
  refine ⟨ε, h0, fun x y hx hy => ?_⟩
  obtain ⟨c, hc⟩ := hε x (by simpa using hx)
  exact (hc (by simpa [dist_eq_norm] using hy : y ∈ _)).trans (hc (Metric.mem_ball_self h0)).symm

theorem union_mem {X ι : Type} (Φ : X → ℂ) (E : Submodule ℂ (X → ℂ)) (C : Set (Set X)) (hC : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C) (hE : ∀ A ∈ C, A.indicator Φ ∈ E)
    (U : ι → Set X) (s : Finset ι) (hs : ∀ y ∈ s, U y ∈ C) : ∀ A, A ∈ C ∨ A = Set.univ → (A ∩ ⋃ y ∈ s, U y).indicator Φ ∈ E := by
  induction s using Finset.induction_on with
  | empty => intro A _; convert E.zero_mem using 1; ext x; simp
  | insert y s _ ih =>
    intro A hA
    have hy := hs y (by simp)
    have h1 : A ∩ U y ∈ C := by
      rcases hA with hA | rfl
      · exact hC _ hA _ hy
      · simpa using hy
    have ih' := ih fun z hz => hs z (by simp [hz])
    have := E.sub_mem (E.add_mem (hE _ h1) (ih' A hA)) (ih' _ (.inl h1))
    rw [Finset.set_biUnion_insert]
    generalize (⋃ y ∈ s, U y) = V at this
    convert this using 1
    ext x
    by_cases a : x ∈ A <;> by_cases b : x ∈ U y <;> by_cases c : x ∈ V <;> simp [a, b, c]

variable {F : Type} [NormedField F] {n : ℕ}

theorem uniform [ProperSpace F] (N : ∀ x y : Mx n F, ‖mul x y‖ ≤ ‖x‖ * ‖y‖) (Φ : Mx n F → ℂ) (h : IsTest Φ) :
    ∀ᶠ t in 𝓝[>] 0, (∀ x y, ‖x - y‖ ≤ t → Φ x = Φ y) ∧ Level t Φ ∧ ∀ k, ‖k - one‖ ≤ t → ∀ x, Φ (mul k x) = Φ x := by
  obtain ⟨R, h1, hR⟩ := h.bounded
  obtain ⟨ε, h0, hε⟩ := lebesgue h.1 (2 * R)
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_half_pos (div_pos h0 (by positivity)) : 0 < min (1 / 2) (ε / (2 * R)))] with t ⟨t0, ht⟩
  rw [lt_min_iff, lt_div_iff₀ (show 0 < 2 * R by positivity)] at ht
  obtain ⟨t1, t2⟩ := ht
  have key (x y : Mx n F) (hy : ‖y - x‖ ≤ t ∨ ‖y - x‖ ≤ t * ‖x‖) : Φ y = Φ x := by
    by_cases hx : ‖x‖ ≤ 2 * R
    · refine hε x y hx ?_
      rcases hy with hy | hy <;> nlinarith
    · have e := norm_sub_norm_le x y
      rw [norm_sub_rev] at e
      have a : Φ x = 0 := by_contra fun a => by linarith [hR x a]
      have b : Φ y = 0 := by_contra fun b => by
        have := hR y b
        rcases hy with hy | hy <;> nlinarith
      rw [a, b]
  refine ⟨fun x y hy => key y x (.inl hy), fun k hk x => key _ _ (.inr ?_), fun k hk x => key _ _ (.inr ?_)⟩
  · have := N x (k - one)
    rw [mul_sub, mul_one] at this
    nlinarith [norm_nonneg x]
  · have := N (k - one) x
    rw [sub_mul, one_mul] at this
    nlinarith [norm_nonneg x]

variable [IsUltrametricDist F]

theorem tri {a b c : F} {r : ℝ} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact this.trans (max_le h h')

theorem triVec {a b c : Fin n → F} {r : ℝ} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun i => tri ((norm_le_pi_norm (a - b) i).trans h) ((norm_le_pi_norm (b - c) i).trans h')

theorem triMat {a b c : Mx n F} {r : ℝ} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun i => triVec ((norm_le_pi_norm (a - b) i).trans h) ((norm_le_pi_norm (b - c) i).trans h')

theorem cover (Φ : Mx n F → ℂ) (i : ℕ) (E : Submodule ℂ (Mx n F → ℂ)) (h : IsTest Φ) (hE : ∀ y, Φ y ≠ 0 → ∃ ε > 0, near i y ε Φ ∈ E) : Φ ∈ E := by
  choose! ε h0 hε using hE
  let S (y : Mx n F) : Set (Mx n F) := {x | ∀ k : Fin n, i ≤ k.val → ‖x k - y k‖ ≤ ε y}
  have nest (y z : Mx n F) (hle : ε y ≤ ε z) (hne : (S y ∩ S z).Nonempty) : S y ⊆ S z := by
    obtain ⟨w, hy, hz⟩ := hne
    intro x hx k hk
    exact triVec (triVec ((hx k hk).trans hle) (by rw [norm_sub_rev]; exact (hy k hk).trans hle)) (hz k hk)
  have hK : IsCompact {y | Φ y ≠ 0} := h.2.isCompact.of_isClosed_subset (h.1 {0}).isClosed_compl (subset_tsupport Φ)
  obtain ⟨s, hs, hc⟩ := hK.elim_nhds_subcover S fun y hy => by
    filter_upwards [Metric.closedBall_mem_nhds y (h0 y hy)] with x hx k _
    exact (norm_le_pi_norm (x - y) k).trans (by simpa [dist_eq_norm] using hx)
  have := union_mem Φ E {A | A = ∅ ∨ ∃ y, Φ y ≠ 0 ∧ A = S y} ?_ ?_ S s (fun y hy => .inr ⟨y, hs y hy, rfl⟩) _ (.inr rfl)
  · rwa [Set.univ_inter, Set.indicator_eq_self.2 hc] at this
  · rintro _ (rfl | ⟨y, hy, rfl⟩) _ (rfl | ⟨z, hz, rfl⟩)
    · simp
    · simp
    · simp
    rcases (S y ∩ S z).eq_empty_or_nonempty with e | e
    · exact .inl e
    rcases le_total (ε y) (ε z) with l | l
    · exact .inr ⟨y, hy, Set.inter_eq_left.2 (nest y z l e)⟩
    · exact .inr ⟨z, hz, Set.inter_eq_right.2 (nest z y l (Set.inter_comm _ _ ▸ e))⟩
  · rintro _ (rfl | ⟨y, hy, rfl⟩)
    · convert E.zero_mem using 1; ext x; simp
    · convert hε y hy using 1
      ext x
      simp only [near, Set.indicator_apply, S, Set.mem_setOf_eq]

variable [MeasurableSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ}

def alg (ψ : AddChar F ℂ) (e : F) : Subalgebra ℂ (F → ℂ) where
  carrier := {f | f ∈ Submodule.span ℂ (Set.range fun b a => ψ (a * b)) ∧ ∀ x y, ‖x - y‖ ≤ ‖e‖ → f x = f y}
  mul_mem' hf hg := by
    refine ⟨?_, fun x y h => by simp [hf.2 x y h, hg.2 x y h]⟩
    have := Submodule.mul_mem_mul hf.1 hg.1
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
    exact ⟨b + c, funext fun a => by simp [_root_.mul_add, AddChar.map_add_eq_mul]⟩
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun x y h => by simp [hf.2 x y h, hg.2 x y h]⟩
  algebraMap_mem' r := by
    refine ⟨?_, fun _ _ _ => rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, funext fun a => by simp⟩)

omit [IsUltrametricDist F] in
theorem separate (H : IsSelfDual μ ψ δ) (e : Fˣ) (x y : F) (h : ¬‖x - y‖ ≤ ‖e.val‖) : ∃ g ∈ alg ψ e, g x = 1 ∧ g y = 0 := by
  have he := norm_pos_iff.2 e.ne_zero
  have hδ := norm_pos_iff.2 δ.ne_zero
  have : ¬‖(x - y) * δ / e‖ ≤ ‖δ.val‖ := by
    rw [norm_div, norm_mul, div_le_iff₀ he]; intro h'; exact h (by nlinarith)
  rw [← H.ker] at this
  obtain ⟨z, hz⟩ := not_forall.1 this
  obtain ⟨hz, h1⟩ := Classical.not_imp.1 hz
  let f (a : F) := ψ (a * (z * δ / e))
  have hf : f ∈ alg ψ e := by
    refine ⟨Submodule.subset_span ⟨_, rfl⟩, fun a b hab => H.congr ?_⟩
    rw [← _root_.sub_mul, norm_mul, norm_div, norm_mul, ← mul_div_assoc, div_le_iff₀ he]
    calc _ ≤ ‖e.val‖ * (1 * ‖δ.val‖) := by gcongr
      _ = _ := by ring
  have hne : f x - f y ≠ 0 := by
    have e1 : f x = ψ (z * ((x - y) * δ / e)) * f y := by
      rw [← AddChar.map_add_eq_mul]; exact congrArg ψ (by ring)
    have e2 : f y ≠ 0 := norm_ne_zero_iff.1 (by rw [H.norm]; exact one_ne_zero)
    rw [e1, ← sub_one_mul]
    exact mul_ne_zero (sub_ne_zero.2 h1) e2
  exact ⟨(f x - f y)⁻¹ • (f - algebraMap ℂ _ (f y)), Subalgebra.smul_mem _ (sub_mem hf (Subalgebra.algebraMap_mem _ _)) _, by simp [hne], by simp⟩

omit [IsUltrametricDist F] in
theorem expand [ProperSpace F] (H : IsSelfDual μ ψ δ) (φ : F → ℂ) (B : ℝ) (h : IsLocallyConstant φ) : ∃ ν : F →₀ ℂ, ∀ a, ‖a‖ ≤ B → φ a = ν.sum fun b c => c * ψ (a * b) := by
  obtain ⟨ε, h0, hε⟩ := lebesgue h B
  obtain ⟨e, he⟩ := H.exists_small h0
  have key (s : Finset F) (hs : ∀ y ∈ s, ‖y‖ ≤ B) : ∃ f ∈ alg ψ e, ∀ y ∈ s, f y = φ y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert x s _ ih =>
      obtain ⟨f, hf, e1⟩ := ih fun y hy => hs y (by simp [hy])
      by_cases hx : ∃ y ∈ s, ‖x - y‖ ≤ ‖e.val‖
      · obtain ⟨y, hy, hxy⟩ := hx
        exact ⟨f, hf, (Finset.forall_mem_insert ..).2 ⟨by rw [hf.2 x y hxy, e1 y hy, hε y x (hs y (by simp [hy])) (hxy.trans_lt he)], e1⟩⟩
      · choose! g hg g1 g0 using fun y (hy : y ∈ s) => separate H e x y fun a => hx ⟨y, hy, a⟩
        refine ⟨f + (φ x - f x) • ∏ y ∈ s, g y, add_mem hf (Subalgebra.smul_mem _ (prod_mem hg) _), (Finset.forall_mem_insert ..).2 ⟨?_, fun y hy => ?_⟩⟩
        · simp [Finset.prod_eq_one g1]
        · simp [Finset.prod_eq_zero (f := fun c => g c y) hy (g0 y hy), e1 y hy]
  obtain ⟨s, hs, hc⟩ := (isCompact_closedBall (0 : F) B).elim_nhds_subcover (Metric.closedBall · ‖e.val‖) fun y _ => Metric.closedBall_mem_nhds y (norm_pos_iff.2 e.ne_zero)
  obtain ⟨f, hf, e1⟩ := key s fun y hy => by simpa using hs y hy
  obtain ⟨ν, hν⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf.1
  refine ⟨ν, fun a ha => ?_⟩
  obtain ⟨y, hy, hay⟩ := Set.mem_iUnion₂.1 (hc (by simpa using ha : a ∈ _))
  rw [Metric.mem_closedBall, dist_eq_norm] at hay
  rw [hε y a (by simpa using hs y hy) (hay.trans_lt he), ← e1 y hy, ← hf.2 a y hay, ← hν]
  simp [Finsupp.sum]

end WeightedShifting.TestFunctionsFourierInversion
