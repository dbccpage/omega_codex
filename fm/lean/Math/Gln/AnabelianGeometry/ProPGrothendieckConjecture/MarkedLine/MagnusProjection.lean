import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries Filter Topology
theorem exists_prod_ofFn_update_eq_mul_mul {G : Type} [Group G] {n : ℕ} (η : Fin n → G) (o : Fin n) (H : Subgroup G) (h : ∀ i ≠ o, η i ∈ H) :
    ∃ a ∈ H, ∃ b ∈ H, ∀ y, (List.ofFn (Function.update η o y)).prod = a * y * b := by
  obtain ⟨s, t, e⟩ := List.append_of_mem (List.mem_finRange o)
  have nd := List.nodup_finRange n
  rw [e, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at nd
  have k : ∀ s : List (Fin n), o ∉ s → (s.map η).prod ∈ H ∧ ∀ y, s.map (Function.update η o y) = s.map η := fun s hs =>
    ⟨H.list_prod_mem fun z hz => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz; exact h i (ne_of_mem_of_not_mem hi hs),
      fun y => List.map_congr_left fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hs) _ _⟩
  refine ⟨_, (k s nd.1.1).1, _, (k t nd.1.2).1, fun y => ?_⟩
  rw [List.ofFn_eq_map, e, List.map_append, List.map_cons, (k s nd.1.1).2, (k t nd.1.2).2]; simp [mul_assoc]
theorem continuous_hom_ext_of_marks_ne {Q M : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Monoid M] [TopologicalSpace M] [T2Space M] {n : ℕ} {x : Fin n → Q}
    (h1 : (List.ofFn x).prod = 1) (h2 : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤) (o : Fin n) (f g : Q →* M) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i ≠ o, f (x i) = g (x i)) (q : Q) : f q = g q := by
  obtain ⟨a, ha, b, hb, e⟩ := exists_prod_ofFn_update_eq_mul_mul x o (f.eqLocus g) h
  have e := e (x o)
  rw [Function.update_eq_self, h1] at e
  have ho : x o ∈ f.eqLocus g := (Subgroup.mul_mem_cancel_left _ ha).1 ((Subgroup.mul_mem_cancel_right _ hb).1 (e ▸ one_mem _))
  refine (h2.ge.trans (Subgroup.topologicalClosure_minimal _ (t := f.eqLocus g) ((Subgroup.closure_le _).2 ?_) (isClosed_eq hf hg))) (Subgroup.mem_top q)
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = o
  exacts [hi ▸ ho, h i hi]
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
def dropLetterHom (o : Fin n) : NoncommPowerSeries p n →* NoncommPowerSeries p n where
  toFun f w := if o ∈ w then 0 else f w
  map_one' := noncommSeries_ext fun w => by cases w <;> simp
  map_mul' f g := noncommSeries_ext fun w => by
    have k : ∀ i, o ∈ w ↔ o ∈ w.take i ∨ o ∈ w.drop i := fun i => by rw [← List.mem_append, List.take_append_drop]
    refine Eq.trans ?_ (mul_apply w _ _).symm
    show (if o ∈ w then 0 else (f * g) w) = ∑ i ∈ _, (if o ∈ w.take i then 0 else f (w.take i)) * if o ∈ w.drop i then 0 else g (w.drop i)
    rw [mul_apply]
    split_ifs with h
    · exact (Finset.sum_eq_zero fun i _ => by rcases (k i).1 h with h | h <;> simp [h]).symm
    · exact Finset.sum_congr rfl fun i _ => by rw [k i, not_or] at h; simp [h]
theorem continuous_dropLetterHom (o : Fin n) : Continuous (dropLetterHom (p := p) o) := continuous_noncommSeries_iff.2 fun w => by
  show Continuous fun f : NoncommPowerSeries p n => if o ∈ w then 0 else f w
  split_ifs
  exacts [continuous_const, continuous_noncommSeries_apply w]
theorem continuous_ringHom_of_vanishes_on_lengthIdeal {B : Type} [Ring B] [TopologicalSpace B] [DiscreteTopology B] (hB : (p : B) = 0) (ev : NoncommPowerSeries p n →+* B) (N : ℕ) (h : ∀ f ∈ J p n N, ev f = 0) : Continuous ev := by
  refine continuous_of_continuousAt_zero ev ?_
  rw [ContinuousAt, nhds_discrete B, tendsto_pure]
  have : ∀ᶠ f : NoncommPowerSeries p n in 𝓝 0, ∀ w ∈ {w : List (Fin n) | w.length < N}, ‖f w‖ < 1 :=
    (eventually_all_finite (List.finite_length_lt _ N)).2 fun w _ => (isOpen_lt (continuous_noncommSeries_apply w).norm continuous_const).mem_nhds (by simp)
  refine this.mono fun f hf => ?_
  choose! g hg using fun w hw => (PadicInt.norm_lt_one_iff_dvd _).1 (hf w hw)
  have := h (f - p • (show NoncommPowerSeries p n from g)) fun w hw => by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], noncommSeries_sub_apply, noncommSeries_smul_apply, hg w hw, sub_self]
  rwa [map_sub, map_nsmul, nsmul_eq_mul, hB, zero_mul, sub_zero, ← map_zero ev] at this
end ProPGrothendieck.MarkedLine
