import Gln.GaussianModel.Cohomology.CommutingProjectors.CommutingIdempotents
import Gln.GaussianModel.Cohomology.CommutingProjectors.MomentDistance
noncomputable section
namespace GaussianCohomology.Spin
open Set Function Filter MeasureTheory GaussianFoundations.Laurent
variable {R : Type} [OpField R] {ι κ Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {T : ι → R} {P : Label R Ω} {A : ι → Set Ω}
  {P' : Label R Ω'} {A' : ι → Set Ω'} {n n' : ℕ} {δ m : ℝ} {x : R}

open Classical in
def sg (p : Prop) : ℝ := if p then 1 else -1

@[simp] theorem sign_true : sg True = 1 := by simp [sg]
@[simp] theorem sign_false : sg False = -1 := by simp [sg]
@[simp] theorem abs_sign_eq_one (p) : |sg p| = 1 := by by_cases p <;> simp [*]
@[simp] theorem sign_mul_self₂ (p) : sg p * sg p = 1 := by by_cases p <;> simp [*]

def corr (v : R) : List R → ℝ
  | [] => ‖v‖
  | T :: l => 2 * corr (v * T) l - corr v l

def signFrequency (A : Fin n → Set Ω) (ω : Ω) : ℝ := (∑ i, sg (ω ∈ A i)) / n

omit [MeasurableSpace Ω] in
theorem abs_frequency_le_one (A : Fin n → Set Ω) (ω) : |signFrequency A ω| ≤ 1 := by
  grw [signFrequency, abs_div, Finset.abs_sum_le_sum_abs]; simp [div_self_le_one]

theorem integral_sign_mem_mul {μ : Measure Ω} {B} (b : MeasurableSet B) {F : Ω → ℝ} (i : Integrable F μ) :
    ∫ ω, sg (ω ∈ B) * F ω ∂μ = 2 * ∫ ω in B, F ω ∂μ - ∫ ω, F ω ∂μ := by
  rw [← integral_indicator b, ← integral_const_mul, ← integral_sub ((i.indicator b).const_mul _) i]
  congr! 2 with ω; by_cases ω ∈ B <;> simp [*]; ring

namespace Splits
variable (h : Splits P A T)
include h

theorem comp {f : κ → ι} (i : Injective f) : Splits P (A ∘ f) (T ∘ f) :=
  ⟨fun _ => h.meas _, fun _ _ => h.commute _ _, fun _ => h.mul _, fun n => by simpa using h.dvd (n.map i)⟩

theorem smul (γ : Sym) : Splits (γ • P) A (γ • T ·) :=
  ⟨h.meas, fun i j => (h.commute i j).map (MulSemiringAction.toRingHom _ R γ), fun i => by simp [← smul_mul', h.mul],
    fun n => let ⟨y, e⟩ := h.dvd n; ⟨γ • y, by simp [← e, List.smul_prod', comp_def]⟩⟩

theorem measurable_sign_mem (i) : Measurable fun ω => sg (ω ∈ A i) := .ite (h.meas i) measurable_const measurable_const
theorem measurable_frequency_comp (f : Fin n → ι) : Measurable (signFrequency (A ∘ f)) := .div_const (Finset.measurable_sum _ fun _ _ => h.measurable_sign_mem _) _
theorem meas_list (l : List ι) : MeasurableSet {ω | ∀ i ∈ l, ω ∈ A i} := by
  convert MeasurableSet.biInter l.finite_toSet.countable fun i _ => h.meas i; ext; simp

theorem rank (Z : R) {l : List ι} (n : l.Nodup) : ‖(l.map T).prod * Z‖ = ‖P {ω | ∀ i ∈ l, ω ∈ A i} * Z‖ := by
  have (l : List ι) : (l.map T).prod * P {ω | ∀ i ∈ l, ω ∈ A i} = (l.map T).prod := by
    induction l with
    | nil => simp
    | cons i l e =>
      have c := Commute.list_prod_right (l.map T) (T i) (by simp [h.commute])
      simp only [List.forall_mem_cons, List.map_cons, List.prod_cons]
      erw [← P.mul (h.meas i) (h.meas_list l)]
      rw [c.eq, mul_assoc, ← mul_assoc (T i), h.mul, ← c.left_comm, e, c.eq]
  obtain ⟨y, e⟩ := h.dvd n
  apply le_antisymm
  · rw [← this l, mul_assoc]; apply rank_mul_le_right
  · rw [← e, mul_assoc]; apply rank_mul_le_right

theorem integrable (l : List ι) : Integrable (fun ω => (l.map fun i => sg (ω ∈ A i)).prod) P.law := by
  induction l with
  | nil => simp
  | cons i l k => exact k.bdd_mul (c := 1) (h.measurable_sign_mem i).aestronglyMeasurable (by simp)

theorem correlation_eq_integral_prod_sign {l : List ι} (n : l.Nodup) : corr 1 (l.map T) = ∫ ω, (l.map fun i => sg (ω ∈ A i)).prod ∂P.law := by
  suffices ∀ s, (s ++ l).Nodup → corr (s.map T).prod (l.map T) = ∫ ω in {ω | ∀ i ∈ s, ω ∈ A i}, (l.map fun i => sg (ω ∈ A i)).prod ∂P.law by
    simpa using this [] n
  clear n
  induction l with
  | nil => intro s n; simpa [corr, P.rank (h.meas_list s)] using h.rank 1 n
  | cons i l e =>
    intro s n
    have a := e (s ++ [i]) (by simpa using n)
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at a ⊢
    rw [corr, a, e s (n.sublist (by simp)), integral_sign_mem_mul (h.meas i) (h.integrable l).restrict, Measure.restrict_restrict (h.meas i)]
    congr! 4; grind

theorem integral_prod {j} (f : Fin j → Fin n → ι) :
    ∫ ω, ∏ e, signFrequency (A ∘ f e) ω ∂P.law = (∑ c : Fin j → Fin n, ∫ ω, ∏ e, sg (ω ∈ A (f e (c e))) ∂P.law) / n ^ j := by
  simp only [signFrequency, Finset.prod_div_distrib, Fintype.prod_sum, integral_div, Fin.prod_const, comp_apply]
  rw [integral_finsetSum _ fun c _ => by simpa [List.prod_ofFn] using h.integrable (.ofFn fun e => f e (c e))]

theorem integral_mul (f : Fin n → ι) (f' : Fin n' → ι) : Integrable (fun ω => signFrequency (A ∘ f) ω * signFrequency (A ∘ f') ω) P.law ∧
    ∫ ω, signFrequency (A ∘ f) ω * signFrequency (A ∘ f') ω ∂P.law = (∑ i, ∑ j, ∫ ω, sg (ω ∈ A (f i)) * sg (ω ∈ A (f' j)) ∂P.law) / (n * n') := by
  have i (p : _ × _) (_ : p ∈ Finset.univ) : Integrable (fun ω => sg (ω ∈ A (f p.1)) * sg (ω ∈ A (f' p.2))) P.law := by simpa using h.integrable [_, _]
  simp only [signFrequency, div_mul_div_comm, Finset.sum_mul_sum, integral_div, comp_apply, ← Fintype.sum_prod_type']
  exact ⟨(integrable_finsetSum _ i).div_const _, by rw [integral_finsetSum _ i]⟩

def label (σ : Bool) (f : Fin n → ι) : Label R ℝ := P.map (sg σ * signFrequency (A ∘ f) ·) ((h.measurable_frequency_comp f).const_mul _)

theorem gap_le (s : ι → Bool) (c : Pairwise fun i j => corr 1 [T i, T j] = sg (s i) * sg (s j) * m) (pm : 0 ≤ m) (p : 0 < δ) {σ σ'}
    (f : Fin n → ι) (f' : Fin n' → ι) (i : Injective f) (i' : Injective f') (d : ∀ i j, f i ≠ f' j) (e : ∀ i, s (f i) = σ) (e' : ∀ i, s (f' i) = σ')
    (l : 1 ≤ n * δ ^ 2) (l' : 1 ≤ n' * δ ^ 2) : gap 1 (h.label σ f) (h.label σ' f') ≤ δ := by
  have two {i j} (n : i ≠ j) : ∫ ω, sg (ω ∈ A i) * sg (ω ∈ A j) ∂P.law = sg (s i) * sg (s j) * m := by
    simpa [c n] using (h.correlation_eq_integral_prod_sign (l := [i, j]) (by simpa)).symm
  have pos {n : ℕ} (l : 1 ≤ n * δ ^ 2) : (0 : ℝ) < n := by nlinarith [sq_pos_of_pos p]
  have sq {n σ} {f : Fin n → ι} (inj : Injective f) (e : ∀ i, s (f i) = σ) (l : 1 ≤ n * δ ^ 2) : ∫ ω, signFrequency (A ∘ f) ω * signFrequency (A ∘ f) ω ∂P.law ≤ m + δ ^ 2 := by
    have k i j : ∫ ω, sg (ω ∈ A (f i)) * sg (ω ∈ A (f j)) ∂P.law ≤ m + if i = j then 1 else 0 := by
      split_ifs with q; · simpa [q]
      simp [two (inj.ne q), e]
    have := pos l
    grw [(h.integral_mul f f).2, k, div_le_iff₀ (by positivity)]
    simp [Finset.sum_add_distrib]; nlinarith
  have mix : ∫ ω, signFrequency (A ∘ f) ω * signFrequency (A ∘ f') ω ∂P.law = sg σ * sg σ' * m := by
    have := pos l; have := pos l'
    simp [(h.integral_mul f f').2, two (d _ _), e, e']; field_simp
  have a := (h.integral_mul f f).1; have b := (h.integral_mul f' f').1; have k := (h.integral_mul f f').1.const_mul (2 * sg σ * sg σ')
  have := integral_mono_of_nonneg (f := fun ω => 2 * δ * |sg σ * signFrequency (A ∘ f) ω - sg σ' * signFrequency (A ∘ f') ω|) (.of_forall fun _ => by positivity)
    (((a.add b).sub k).add (integrable_const (δ ^ 2))) (.of_forall fun ω => (two_mul_le_add_sq _ _).trans_eq (by rw [sq_abs]; cases σ <;> cases σ' <;> simp <;> ring))
  rw [integral_add' ((a.add b).sub k) (integrable_const _), integral_sub' (a.add b) k, integral_add' a b, integral_const_mul, integral_const_mul, mix] at this
  grw [sq i e l, sq i' e' l'] at this
  rw [label, label, gap_map _ (by simp [abs_frequency_le_one]) (by simp [abs_frequency_le_one])]
  rw [show 2 * sg σ * sg σ' * (sg σ * sg σ' * m) = 2 * m by cases σ <;> cases σ' <;> simp] at this
  simp at this; nlinarith

theorem triangular [Finite ι] (h' : Splits P' A' T) (c : ∀ i, Commute x (T i)) {B B'} (b : MeasurableSet B) (b' : MeasurableSet B')
    (k : ∀ ω ∈ B, ∀ ω' ∈ B', ∃ i, ω ∉ A i ∧ ω' ∈ A' i) : P' B' * x * P B = 0 := by
  classical
  have := Fintype.ofFinite ι
  replace k : ∀ ω ∈ B, ∀ ω' ∈ B', ∃ i ∈ Finset.univ, ω ∉ A i ∧ ω' ∈ A' i := by simpa
  generalize (Finset.univ : Finset ι) = s at k
  induction s using Finset.induction generalizing B B' with
  | empty =>
    obtain rfl | ⟨ω, w⟩ := B.eq_empty_or_nonempty; · simp
    simp [eq_empty_of_forall_notMem (s := B') (by simpa using k ω w)]
  | insert i s _ ih =>
    have p := ih (b.inter (h.meas i)) b' fun ω w ω' w' => by have := k ω w.1 ω' w'; grind
    have q := ih (b.inter (h.meas i).compl) (b'.diff (h'.meas i)) fun ω w ω' w' => by have := k ω w.1 ω' w'.1; grind
    have r : P' (B' ∩ A' i) * x * P (B ∩ (A i)ᶜ) = 0 := by
      obtain ⟨y, e⟩ : ∃ y, y * T i = P' (A' i) := by simpa using h'.dvd (List.nodup_singleton i)
      have z w : T i * (P (A i)ᶜ * w) = 0 := by simp [← mul_assoc, P.compl (h.meas i), mul_sub, h.mul]
      rw [inter_comm B, ← P.mul (h.meas i).compl b, ← P'.mul b' (h'.meas i), ← e]
      simp [mul_assoc, (c i).symm.left_comm, z]
    rwa [P'.diff b' (h'.meas i), sub_mul, sub_mul, r, sub_zero, ← sdiff_eq, P.diff b (h.meas i), mul_sub, p, sub_zero] at q

omit h in
theorem gap_run {T : Bool × Fin n → R} {A A'} (h : Splits P A T) (h' : Splits P' A' T) (c : Pairwise fun i j => corr 1 [T i, T j] = sg i.1 * sg j.1 * m)
    (pm : 0 ≤ m) (p : 0 < δ) (l : 1 ≤ n * δ ^ 2) (k : ∀ i, Commute x (T i)) : gap x (h.label true (true, ·)) (h'.label true (true, ·)) ≤ 2 * δ := by
  have near {Ω : Type} [MeasurableSpace Ω] {P : Label R Ω} {A} (h : Splits P A T) : gap 1 (h.label true (true, ·)) (h.label false (false, ·)) ≤ δ :=
    h.gap_le _ c pm p _ _ (Prod.mk_right_injective _) (Prod.mk_right_injective _) (by simp) (by simp) (by simp) l l
  have ex {Ω Ω' : Type} {A : Bool × Fin n → Set Ω} {A' : Bool × Fin n → Set Ω'} σ {ω ω'} (l : signFrequency (A ∘ (σ, ·)) ω < signFrequency (A' ∘ (σ, ·)) ω') : ∃ i, ω ∉ A i ∧ ω' ∈ A' i := by
    contrapose! l; unfold signFrequency; gcongr with i; have := l (σ, i); grind [sg]
  have o {τ : ℝ} : MeasurableSet (Ioi τ) := measurableSet_Ioi
  refine le_trans ?_ ((add_le_add (near h) (near h')).trans_eq (two_mul _).symm)
  have a τ : h.label true (true, ·) (Ioi τ) * x * h'.label true (true, ·) (Ioi τ)ᶜ = 0 := by
    rw [label, label, Label.map_apply _ o.compl, Label.map_apply _ o]
    exact h'.triangular h k ((h'.measurable_frequency_comp _).const_mul _ o.compl) ((h.measurable_frequency_comp _).const_mul _ o) fun _ a _ b => ex true (by simp at a b; linarith)
  have b τ : h.label false (false, ·) (Ioi τ)ᶜ * x * h'.label false (false, ·) (Ioi τ) = 0 := by
    rw [label, label, Label.map_apply _ o.compl, Label.map_apply _ o]
    exact h'.triangular h k ((h'.measurable_frequency_comp _).const_mul _ o) ((h.measurable_frequency_comp _).const_mul _ o.compl) fun _ a _ b => ex false (by simp at a b; linarith)
  clear near
  generalize h.label true _ = u, h'.label true _ = u', h.label false _ = v, h'.label false _ = v' at a b ⊢
  rw [gap, gap, gap, ← integral_add integrable_rank integrable_rank]
  refine integral_mono integrable_rank (Integrable.add integrable_rank integrable_rank) fun τ => ?_
  simp only [Label.compl _ o, mul_one, one_mul] at a b ⊢
  grw [← rank_mul_le_left (u _ - _) (x * u' (Ioi τ)), ← rank_mul_le_right ((1 - v (Ioi τ)) * x) (u' _ - _), ← norm_sub_le]
  refine (congrArg _ ?_).le
  linear_combination (norm := noncomm_ring) a τ - b τ

end Splits
end GaussianCohomology.Spin
