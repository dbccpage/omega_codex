import Mathlib
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part23
open ComplementsTheory
noncomputable section
namespace ArtinSoluble.CFT0
open Filter Topology IdelicClassFields.LA

theorem exists_log {F : Type} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {p : ℕ} (p0 : (p : F) ≠ 0)
    (p1 : ‖(p : F)‖ < 1) : ∃ (U : Subgroup Fˣ) (L : U →* Multiplicative F), IsOpen (U : Set Fˣ) ∧ Continuous L ∧
      (∀ u ∈ U, ‖(u : F)‖ = 1) ∧ Dense {y | ∃ (u : U) (k : ℕ), (L u).toAdd = (p : F) ^ k * y} := by
  have K : IsApproximateDilation (fun z : F => (1 + z) ^ p - 1) p := ⟨p0, p1, fun _ h => binom h p⟩
  have pp := norm_pos_iff.2 p0
  have n1 : ∀ {u : F}, ‖u - 1‖ < ‖(p : F)‖ → ‖u‖ = 1 := fun {u} h => by
    simpa using norm_of_sub (x := u) (y := 1) (by simpa using h.trans p1)
  let U : Subgroup Fˣ :=
    { carrier := {u | ‖(u : F) - 1‖ < ‖(p : F)‖}
      one_mem' := by simpa using p0
      mul_mem' := fun {a b} ha hb => by
        show ‖(a * b : F) - 1‖ < _
        rw [show (a * b : F) - 1 = a * (b - 1) + (a - 1) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, n1 ha, one_mul]) ha)
      inv_mem' := fun {a} ha => by
        show ‖((a⁻¹ : Fˣ) : F) - 1‖ < _
        rwa [show ((a⁻¹ : Fˣ) : F) - 1 = (1 - a) / a by simp [sub_div], norm_div, n1 ha, div_one, norm_sub_rev] }
  have e : ∀ (u : F) n, (fun z => (1 + z) ^ p - 1)^[n] (u - 1) = u ^ p ^ n - 1 := fun u n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]; simp
  let l := kg (fun z : F => (1 + z) ^ p - 1) p
  let L : U →* Multiplicative F := .mk' (fun u => .ofAdd (l (u.1.1 - 1))) fun u v => by
    refine (K.lin u.2 (b := 1) (w := u.1.1 * v.1.1 - 1) (u * v).2 v.2 fun n => ?_).trans (by rw [one_mul]; rfl)
    have := norm_mul_le_of_le (K.norm_iterate_le_of_isApproximateDilation u.2 n) (K.norm_iterate_le_of_isApproximateDilation v.2 n)
    simp only [e] at this ⊢
    rw [sq]; refine le_of_eq_of_le (congrArg norm ?_) this; ring
  refine ⟨U, L, isOpen_lt (f := fun u : Fˣ => ‖(u : F) - 1‖) (by fun_prop) continuous_const, continuous_of_continuousAt_one _ ?_, fun _ => n1, fun y => ?_⟩
  · rw [ContinuousAt, map_one]
    exact squeeze_zero_norm (f := fun u : U => l (u.1.1 - 1)) (a := fun u : U => ‖u.1.1 - 1‖) (fun u => (K.norm u.2).le)
      (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have t : Tendsto (fun k : ℕ => ‖(p : F) ^ k * y‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pp.le p1).mul_const ‖y‖
  have ev := t.eventually_lt_const pp
  refine mem_closure_of_tendsto (b := atTop) (f := fun k : ℕ => l (p ^ k * y) / p ^ k) ?_ (ev.mono fun k h => ?_)
  · rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' (a := fun k : ℕ => ‖(p : F) ^ k * y‖ * (‖y‖ / ‖(p : F)‖)) (ev.mono fun k h => ?_) (by simpa using t.mul_const (‖y‖ / ‖(p : F)‖))
    rw [div_sub' (pow_ne_zero k p0), norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero k p0))]
    exact (K.sub h).trans_eq (by rw [norm_mul]; ring)
  · have h' : ‖(p : F) ^ k * y + 1 - 1‖ < ‖(p : F)‖ := by rwa [add_sub_cancel_right]
    refine ⟨⟨.mk0 (p ^ k * y + 1) (norm_ne_zero_iff.1 (by simp [n1 h'])), h'⟩, k, ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k p0)]; exact congrArg l (add_sub_cancel_right _ _)

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [TopologicalSpace A]

theorem exists_integral [Group A] [CompactSpace A] (f : A → ℚ_[p]) (hf : Continuous f) (h : ∀ a b, f (a * b) = f a + f b) :
    ∃ (c : ℚ_[p]) (g : A →* Multiplicative ℤ_[p]), c ≠ 0 ∧ Continuous g ∧ ∀ a, ((g a).toAdd : ℤ_[p]) = f a / c := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] C
  have lt := fun a => (hC _ ⟨a, rfl⟩).trans_lt hc
  have le : ∀ a, ‖f a / c‖ ≤ 1 := fun a => by rw [norm_div]; exact div_le_one_of_le₀ (lt a).le (norm_nonneg _)
  exact ⟨c, .mk' (fun a => .ofAdd ⟨f a / c, le a⟩) fun a b => Subtype.ext (show f (a * b) / c = f a / c + f b / c by rw [h, add_div]),
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (lt 1)), (hf.div_const c).subtype_mk le, fun _ => rfl⟩

theorem exists_dual [Group A] [CompactSpace A] {V : Type} [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V] [T2Space V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [FiniteDimensional ℚ_[p] V] (f : A → V) (hf : Continuous f)
    (h : ∀ a b, f (a * b) = f a + f b) (hs : Dense {y | ∃ a, ∃ c : ℚ_[p], c ≠ 0 ∧ f a = c • y}) {n : ℕ} (hn : n ≤ Module.finrank ℚ_[p] V) :
    ∃ (u : Fin n → A) (l : Fin n → A →* Multiplicative ℤ_[p]), (∀ i, Continuous (l i)) ∧ ∀ i j, l i (u j) = 1 ↔ i ≠ j := by
  classical
  have top : ⊤ ≤ Submodule.span ℚ_[p] (Set.range f) := fun y _ =>
    closure_minimal (by rintro y ⟨a, c, hc, e⟩; exact (Submodule.smul_mem_iff _ hc).1 (Submodule.subset_span ⟨a, e⟩))
      (Submodule.closed_of_finiteDimensional (Submodule.span ℚ_[p] (Set.range f))) (hs y)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V, Set.range b ⊆ Set.range f :=
    ⟨(Module.Basis.ofSpan top).reindex ((Module.Basis.ofSpan top).indexEquiv (Module.finBasis _ _)), by
      rw [Module.Basis.range_reindex]; exact Module.Basis.ofSpan_subset top⟩
  choose u hu using fun i => hb ⟨i, rfl⟩
  choose c l c0 hl e using fun i => exists_integral (fun a => b.coord i (f a))
    ((b.coord i).continuous_of_finiteDimensional.comp hf) (by simp [h])
  refine ⟨fun i => u (i.castLE hn), fun i => l (i.castLE hn), fun _ => hl _, fun i j => ?_⟩
  rw [← toAdd_eq_zero, ← PadicInt.coe_eq_zero, e, hu]
  simp [c0, Finsupp.single_apply_eq_zero]

theorem exists_extend [CommGroup A] [IsTopologicalGroup A] {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    {P U : Subgroup A} (hU : IsOpen (U : Set A)) (f : U →* Z) (hf : Continuous f) (h : ∀ u : U, u.1 ∈ P → f u = 1) :
    ∃ μ : A →* Z, Continuous μ ∧ (∀ a ∈ P, μ a = 1) ∧ ∀ u : U, μ u = f u ^ (P ⊔ U).index := by
  have : ∀ a : A, ∃ u : U, (u.1 : A ⧸ P) = a ^ (P ⊔ U).index := fun a => by
    obtain ⟨x, hx, u, hu, e⟩ := Subgroup.mem_sup.1 ((P ⊔ U).pow_index_mem a)
    exact ⟨⟨u, hu⟩, by rw [← QuotientGroup.mk_pow, ← e]; simpa using hx⟩
  choose u hu using this
  have key : ∀ (a : A) (v : U), (v.1 : A ⧸ P) = a ^ (P ⊔ U).index → f (u a) = f v := fun a v e => by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]; exact h _ (QuotientGroup.eq.1 ((hu a).trans e.symm))
  let μ : A →* Z := .mk' (fun a => f (u a)) fun a b => by rw [← map_mul]; exact key _ _ (by simp [hu, mul_pow])
  have e : ∀ v : U, μ v = f v ^ (P ⊔ U).index := fun v => by rw [← map_pow]; exact key _ _ (by simp)
  refine ⟨μ, continuous_of_continuousAt_one _ (ContinuousOn.continuousAt ?_ (hU.mem_nhds U.one_mem)),
    fun a ha => (key a 1 (by simp [(QuotientGroup.eq_one_iff a).2 ha])).trans f.map_one, e⟩
  exact continuousOn_iff_continuous_restrict.2 ((hf.pow _).congr fun v => (e v).symm)

end ArtinSoluble.CFT0
