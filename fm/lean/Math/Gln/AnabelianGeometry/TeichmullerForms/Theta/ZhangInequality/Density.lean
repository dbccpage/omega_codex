import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Density

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter Topology MeasureTheory Nil

variable {Γ Γ' I X : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] {f g : Γ → ℝ} {c d : ℝ} {P Q : Γ → Prop}

theorem meanLE_const (c : ℝ) : MeanLE (fun _ : Γ => c) c := ⟨⟨Unit, 0⟩, by simp⟩

theorem MeanLE.of_le (h : MeanLE f c) (hc : c ≤ d) : MeanLE f d := h.imp fun _ h y => (h y).trans hc

theorem MeanLE.const_mul (hf : MeanLE f c) (hd : 0 ≤ d) : MeanLE (fun y => d * f y) (d * c) :=
  hf.imp fun _ h y => (Finset.mul_expect ..).ge.trans (mul_le_mul_of_nonneg_left (h y) hd)

theorem MeanLE.sum {f : I → Γ → ℝ} (h : ∀ i, MeanLE (f i) c) (s : Finset I) :
    MeanLE (fun y => ∑ i ∈ s, f i y) (∑ _i ∈ s, c) := by
  induction s using Finset.cons_induction with
  | empty => exact meanLE_const 0
  | cons i s hi ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem MeanLE.translate (hf : MeanLE f c) (a : Γ) : MeanLE (fun y => f (y + a)) c :=
  hf.imp fun _ h y => by simpa only [add_right_comm y a] using h (y + a)

theorem MeanLE.comp (hf : MeanLE f c) (φ : Γ' →+ Γ) (hφ : Function.Surjective φ) :
    MeanLE (fun y => f (φ y)) c := by
  obtain ⟨A, h⟩ := hf
  choose s hs using hφ
  exact ⟨⟨A.ι, fun i => s (A.pt i)⟩, fun y => by simpa [hs] using h (φ y)⟩

namespace Zhang

theorem avg_conv_left_le {A : Sample Γ} (h : ∀ y, A.avg (fun a => f (y + a)) ≤ c) (B : Sample Γ) (y : Γ) :
    (B.conv A).avg (fun a => f (y + a)) ≤ c := by
  rw [Sample.avg_conv]
  exact B.avg_le fun i => by simpa only [add_assoc] using h (y + B.pt i)

theorem avg_conv_right_le {A : Sample Γ} (h : ∀ y, A.avg (fun a => f (y + a)) ≤ c) (B : Sample Γ) (y : Γ) :
    (A.conv B).avg (fun a => f (y + a)) ≤ c := by
  rw [Sample.avg_conv, Sample.avg_comm]
  exact B.avg_le fun i => by simpa only [add_assoc, add_comm (B.pt i)] using h (y + B.pt i)

def Mostly (P : Γ → Prop) (c : ℝ) : Prop := ∃ e, MeanLE e c ∧ (∀ y, 0 ≤ e y) ∧ ∀ y, e y < 1 → P y

theorem Mostly.mono (h : Mostly P c) (hP : ∀ y, P y → Q y) : Mostly Q c :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun y hy => hP y (h.2.2 y hy)⟩

theorem Mostly.and (hP : Mostly P (c / 2)) (hQ : Mostly Q (c / 2)) : Mostly (fun y => P y ∧ Q y) c :=
  let ⟨_, h₁, h₂, h₃⟩ := hP
  let ⟨_, k₁, k₂, k₃⟩ := hQ
  ⟨_, add_halves c ▸ h₁.add k₁, fun y => add_nonneg (h₂ y) (k₂ y),
    fun y hy => ⟨h₃ y (by linarith [k₂ y]), k₃ y (by linarith [h₂ y])⟩⟩

theorem Mostly.translate (h : Mostly P c) (a : Γ) : Mostly (fun y => P (y + a)) c :=
  let ⟨_, h₁, h₂, h₃⟩ := h; ⟨_, h₁.translate a, fun _ => h₂ _, fun _ => h₃ _⟩

theorem mostly_of_eventually (h : ∀ᶠ y in conull Γ, P y) (hc : 0 < c) : Mostly P c :=
  ⟨{y | P y}ᶜ.indicator 1,
    (mem_conull.1 h c hc).imp fun _ h y => (sub_zero _).ge.trans ((Real.le_norm_self _).trans (h y)),
    Set.indicator_nonneg (by simp), fun y hy => by by_contra h; simp [h] at hy⟩

theorem exists_mostly_le {F : Γ → ℂ} (h : BoundedInDensity F) (hc : 0 < c) :
    ∃ C > 0, Mostly (fun y => ‖F y‖ ≤ C) c :=
  let ⟨C, h⟩ := h c hc
  ⟨max C 1, by positivity, fun y => if ‖F y‖ ≤ C then 0 else 1, h, fun _ => by positivity,
    fun y hy => le_max_of_le_left (by by_contra h; simp [h] at hy)⟩

variable (Γ) in
def inDensity (l : Filter I) : Filter (I × Γ) where
  sets := {S | ∀ c > 0, ∀ᶠ n in l, Mostly (fun y => (n, y) ∈ S) c}
  univ_sets _ hc := .of_forall fun _ => mostly_of_eventually (by simp) hc
  sets_of_superset h hs c hc := (h c hc).mono fun _ h => h.mono fun _ h => hs h
  inter_sets h h' _ hc := ((h _ (half_pos hc)).and (h' _ (half_pos hc))).mono fun _ h => h.1.and h.2

variable {l : Filter I}

theorem eventually_inDensity {P : I × Γ → Prop} :
    (∀ᶠ z in inDensity Γ l, P z) ↔ ∀ c > 0, ∀ᶠ n in l, Mostly (fun y => P (n, y)) c := Iff.rfl

theorem tendsto_fst_inDensity : Tendsto Prod.fst (inDensity Γ l) l :=
  fun _ hs _ hc => mem_of_superset hs fun _ h => mostly_of_eventually (.of_forall fun _ => h) hc

theorem tendsto_add_inDensity (a : I → Γ) : Tendsto (fun z => z.2 + a z.1) (inDensity Γ l) (conull Γ) :=
  fun _ hs _ hc => .of_forall fun n => (mostly_of_eventually hs hc).translate (a n)

theorem tendsto_snd_inDensity : Tendsto Prod.snd (inDensity Γ l) (conull Γ) := by
  simpa using tendsto_add_inDensity (l := l) (0 : I → Γ)

theorem eventually_of_bounded {F : Γ → ℂ} (hF : BoundedInDensity F) (a : I → Γ) {P : I × Γ → Prop}
    (h : ∀ C > 0, ∀ᶠ z in inDensity Γ l, ‖F (z.2 + a z.1)‖ ≤ C → P z) : ∀ᶠ z in inDensity Γ l, P z := fun _ hc =>
  let ⟨C, hC, hF⟩ := exists_mostly_le hF (half_pos hc)
  (h C hC _ (half_pos hc)).mono fun n hn => (hn.and (hF.translate (a n))).mono fun _ h => h.1 h.2

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {t : ℝ}

theorem eventually_lt_measure [l.IsCountablyGenerated] {E : Set X} {P : X → I → Prop} (ht : t < μ.real E)
    (h : ∀ x ∈ E, ∀ᶠ n in l, P x n) : ∀ᶠ n in l, t < μ.real {x | P x n} := by
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  have hm : Monotone fun i => {x | ∀ n ∈ s i, P x n} := fun i j hij x hx n hn => hx n (hs.antitone hij hn)
  obtain ⟨i, hi⟩ := (((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop hm)).eventually_const_lt (ht.trans_le (measureReal_mono
      fun x hx => Set.mem_iUnion.2 (hs.mem_iff.1 (h x hx))))).exists
  exact mem_of_superset (hs.mem i) fun n hn => hi.trans_le (measureReal_mono fun x hx => hx n hn)

open TopologicalSpace
variable {U : Type*} [NormedAddCommGroup U] [SeparableSpace U]

theorem eventually_folner {f g : U → ℝ} (h : MeanLE f c) (hg : ∀ᶠ a in 𝓝 0, ∀ y, g (y + a) ≤ f y) :
    ∀ᶠ n in atTop, ∀ y, (folner U n).avg (fun a => g (y + a)) ≤ c := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨δ, hδ, hg⟩ := Metric.eventually_nhds_iff.1 hg
  choose d hd using fun y => (denseRange_denseSeq U).exists_dist_lt y hδ
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := A.ι))
  let e := (Fintype.equivFinOfCardEq hk).symm
  refine eventually_atTop.2 ⟨Encodable.encode (α := Σ k, Fin (k + 1) → ℕ) ⟨k, fun i => d (A.pt (e i))⟩ + 1,
    Nat.le_induction ?_ fun n _ ih => avg_conv_right_le ih _⟩
  rw [folner, Encodable.encodek]
  refine avg_conv_left_le (fun y => le_trans ?_ (hA y)) _
  refine le_trans (Finset.expect_le_expect fun i _ => ?_) (Fintype.expect_equiv e _ _ fun _ => rfl).le
  have (a : U) : g (y + denseSeq U (d a)) ≤ f (y + a) := by
    simpa using hg (y := denseSeq U (d a) - a) (by rw [dist_zero_right, ← dist_eq_norm']; exact hd a) (y + a)
  exact this _

theorem frequently_lt_measure {E : Set X} {P : X → U → Prop} (ht : t < μ.real E)
    (hP : ∀ᶠ a in 𝓝 0, ∀ x y, P x y → P x (y + a)) (h : ∀ x ∈ E, Mostly (P x) (1 / 2)) :
    ∃ᶠ y in conull U, t / 2 < μ.real {x | P x y} := fun hn => by
  let g (y : U) : X → ℝ := (toMeasurable μ {x | P x y}).indicator 1
  have hg (y) : Integrable (g y) μ := (integrable_const _).indicator (measurableSet_toMeasurable ..)
  have h0 (y x) : 0 ≤ g y x := Set.indicator_nonneg (by simp) x
  have key (x) (hx : x ∈ E) : ∀ᶠ n in atTop, ∀ y, (folner U n).avg (fun a => 1 - g (y + a) x) ≤ 1 / 2 := by
    obtain ⟨e, h₁, h₂, h₃⟩ := h x hx
    refine eventually_folner h₁ (g := fun y => 1 - g y x) (hP.mono fun a ha y => ?_)
    obtain hy | hy := lt_or_ge (e y) 1
    · simp [g, subset_toMeasurable μ {x | P x (y + a)} (ha x y (h₃ y hy)), h₂]
    · linarith [h0 (y + a) x]
  obtain ⟨n, ht⟩ := (eventually_lt_measure ht key).exists
  generalize folner U n = A at ht
  obtain ⟨y, hy⟩ := (eventually_all.2 fun i => (tendsto_add_conull (A.pt i)).eventually hn).exists
  have h₁ := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => A.le_avg fun _ => h0 _ _)
    (A.integrable_avg (G := fun x a => g (y + a) x) fun _ => hg _) (1 / 2)
  rw [← A.avg_integral fun _ => hg _] at h₁
  have h₂ : A.avg (fun a => ∫ x, g (y + a) x ∂μ) ≤ t / 2 := A.avg_le fun i => by
    rw [integral_indicator_one (measurableSet_toMeasurable ..), Measure.real, measure_toMeasurable]
    exact not_lt.1 (hy i)
  have h₃ : t < μ.real {x | 1 / 2 ≤ A.avg fun a => g (y + a) x} := ht.trans_le <| measureReal_mono fun x hx => by
    have := hx y
    rw [A.avg_sub, A.avg_const] at this
    exact Set.mem_ofPred.2 (by linarith)
  linarith

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
