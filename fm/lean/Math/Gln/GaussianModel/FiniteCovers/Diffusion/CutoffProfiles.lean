import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace FiniteCoverTheory.Diffusion
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set
open scoped NNReal

variable {Z : Flow} {α : Z → ℝ} {f : Z → ℝ → ℝ} {s t u c : ℝ} {θ : Z}

def cut (α : Z → ℝ) (t : ℝ) (θ : Z) : ℝ := min t (α θ)

theorem cut_le : cut α t ≤ α := fun _ => min_le_right ..

theorem cut_mono (l : s ≤ t) : cut α s ≤ cut α t := fun _ => min_le_min_right _ l

theorem isOpen_of_le {χ : Z → ℝ} (o : IsOpenProfile α) (n : 0 ≤ χ) (l : χ ≤ α) (c : LowerSemicontinuous χ) : IsOpenProfile χ :=
  ⟨n, c, o.bdd.range_mono _ l, o.compact.mono fun z a b => a (le_antisymm ((l z).trans b.le) (n z))⟩

theorem isOpen_cut (o : IsOpenProfile α) (n : 0 ≤ t) : IsOpenProfile (cut α t) :=
  isOpen_of_le o (fun z => le_min n (o.nonneg z)) cut_le (lowerSemicontinuous_const.inf o.lsc)

theorem comass_sub {β : Z → ℝ} (a : IsProfile α) (b : IsProfile β) : comass (α - β) = comass α - comass β := by
  simp only [comass, Pi.sub_apply, mul_sub]; exact integral_sub (a.integrable_mul Z.continuous_exp) (b.integrable_mul Z.continuous_exp)

def cutoffProfile (α : Z → ℝ) (f : Z → ℝ → ℝ) (u : ℝ) (θ : Z) : ℝ := ⨆ t : ℝ≥0, if f θ t < u then cut α t θ else 0

variable (o : IsOpenProfile α)
include o

theorem cutoffProfile_le_iff : cutoffProfile α f u θ ≤ c ↔ 0 ≤ c ∧ ∀ t ≥ 0, f θ t < u → cut α t θ ≤ c := by
  have n : 0 ≤ α θ := o.nonneg θ
  rw [cutoffProfile, ciSup_le_iff ⟨α θ, forall_mem_range.2 fun t => by split_ifs; exacts [cut_le θ, n]⟩]
  refine ⟨fun h => ⟨by simpa [cut, n] using h 0, fun t p l => ?_⟩, fun h t => by split_ifs with l; exacts [h.2 _ t.2 l, h.1]⟩
  lift t to ℝ≥0 using p
  simpa [l] using h t

theorem cutoffProfile_nonneg : 0 ≤ cutoffProfile α f u θ := ((cutoffProfile_le_iff o).1 le_rfl).1

theorem cut_le_cutoffProfile (p : 0 ≤ t) (l : f θ t < u) : cut α t θ ≤ cutoffProfile α f u θ := ((cutoffProfile_le_iff o).1 le_rfl).2 t p l

theorem cutoffProfile_le : cutoffProfile α f u ≤ α := fun θ => (cutoffProfile_le_iff o).2 ⟨o.nonneg θ, fun _ _ _ => cut_le θ⟩

theorem exists_lt_cut_of_lt_cutoffProfile (h : c ∈ Ico 0 (cutoffProfile α f u θ)) : ∃ t ≥ 0, f θ t < u ∧ c < cut α t θ := by
  simpa [cutoffProfile_le_iff o, h.1] using h.2.not_ge

theorem cutoffProfile_mono : Monotone (cutoffProfile α f) := fun _ _ l _ => (cutoffProfile_le_iff o).2 ⟨cutoffProfile_nonneg o, fun _ p h => cut_le_cutoffProfile o p (h.trans_le l)⟩

variable (cont : ∀ t, Continuous (f · t))
include cont

theorem isOpenProfile_cutoffProfile (u) : IsOpenProfile (cutoffProfile α f u) := by
  refine isOpen_of_le o (fun _ => cutoffProfile_nonneg o) (cutoffProfile_le o) fun θ c l => ?_
  obtain n | n := lt_or_ge c 0
  · exact .of_forall fun _ => n.trans_le (cutoffProfile_nonneg o)
  obtain ⟨t, p, a, b⟩ := exists_lt_cut_of_lt_cutoffProfile o ⟨n, l⟩
  filter_upwards [(cont t).continuousAt.eventually_lt_const a, (isOpen_cut o p).lsc θ c b] with z a b using b.trans_le (cut_le_cutoffProfile o p a)

theorem mass_cutoffProfile_mono : Monotone fun u => mass (cutoffProfile α f u) := fun _ _ l =>
  mass_mono (isOpenProfile_cutoffProfile o cont _).profile (isOpenProfile_cutoffProfile o cont _).profile (cutoffProfile_mono o l)

theorem comass_cutoffProfile_mono : Monotone fun u => comass (cutoffProfile α f u) := fun _ _ l =>
  comass_mono (isOpenProfile_cutoffProfile o cont _).profile (isOpenProfile_cutoffProfile o cont _).profile (cutoffProfile_mono o l)

omit o cont in
theorem integrable_of_monotone {g : ℝ → ℝ} (h : Monotone g) (M : ℝ) : IntegrableOn g (Ioo 0 M) :=
  ((h.monotoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self

omit o cont in
theorem integral_ite_le {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (M : ℝ) : ∫ u in Ioo 0 M, (Iic a).indicator (fun _ => b) u ≤ a * b := by
  rw [integral_indicator_const _ measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic, smul_eq_mul]
  gcongr
  exact (measureReal_mono (s₂ := Ioc 0 a) (fun u h => ⟨h.2.1, h.1⟩) (by simp)).trans (by simp [p])

theorem integral_comass_sub_cutoffProfile_le (n : 0 ≤ f) {t : ℕ → ℝ} (mono : Monotone t) (zero : t 0 = 0) {m} (top : cut α (t m) = α) (M : ℝ) :
    ∫ u in Ioo 0 M, (comass α - comass (cutoffProfile α f u)) ≤
      ∑ i ∈ .range m, ∫ θ, f θ (t (i + 1)) * Z.exp θ * (cut α (t (i + 1)) - cut α (t i)) θ := by
  have p i : 0 ≤ t i := zero ▸ mono i.zero_le
  have γ i := (isOpen_cut o (p (i + 1))).profile.sub (isOpen_cut o (p i)).profile (cut_mono (mono i.le_succ))
  let g (i) (u) (θ) := (Iic (f θ (t (i + 1)))).indicator (fun _ => Z.exp θ * (cut α (t (i + 1)) - cut α (t i)) θ) u
  have pos i θ := mul_nonneg (Z.exp_pos θ).le ((γ i).nonneg θ)
  have int i : Integrable (Function.uncurry (g i)) ((volume.restrict (Ioo 0 M)).prod volume) :=
    (((γ i).integrable_mul Z.continuous_exp).comp_snd _).indicator (s := {x : ℝ × Z | x.1 ≤ f x.2 (t (i + 1))})
      (measurableSet_le measurable_fst ((cont _).measurable.comp measurable_snd))
  have int' i u : Integrable (g i u) := ((γ i).integrable_mul Z.continuous_exp).indicator (s := {θ | u ≤ f θ (t (i + 1))})
    (measurableSet_le measurable_const (cont _).measurable)
  have key u θ k : Z.exp θ * (cut α (t k) θ - cutoffProfile α f u θ) ≤ ∑ i ∈ .range k, g i u θ := by
    have low k (h : cut α (t k) θ ≤ cutoffProfile α f u θ) : Z.exp θ * (cut α (t k) θ - cutoffProfile α f u θ) ≤ ∑ i ∈ .range k, g i u θ :=
      (mul_nonpos_of_nonneg_of_nonpos (Z.exp_pos θ).le (by linarith)).trans (Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => pos i θ) _)
    induction k with
    | zero => exact low _ ((min_le_left ..).trans (zero ▸ cutoffProfile_nonneg o))
    | succ k ih =>
      obtain l | l := lt_or_ge (f θ (t (k + 1))) u
      · exact low _ (cut_le_cutoffProfile o (p _) l)
      · have : g k u θ = _ := indicator_of_mem (mem_Iic.2 l) _
        rw [Finset.sum_range_succ, this, Pi.sub_apply]; linarith
  calc _ ≤ ∫ u in Ioo 0 M, ∑ i ∈ .range m, ∫ θ, g i u θ := by
        refine integral_mono ((integrable_const _).sub (integrable_of_monotone (comass_cutoffProfile_mono o cont) M))
          (integrable_finsetSum _ fun i _ => (int i).integral_prod_left) fun u => ?_
        have r := (isOpenProfile_cutoffProfile o cont u).profile
        dsimp only
        rw [← comass_sub o.profile r, ← integral_finsetSum _ fun i _ => int' i u]
        exact integral_mono ((o.profile.sub r (cutoffProfile_le o)).integrable_mul Z.continuous_exp) (integrable_finsetSum _ fun i _ => int' i u)
          fun θ => by simpa [top] using key u θ m
    _ ≤ _ := by
        rw [integral_finsetSum (f := fun i u => ∫ θ, g i u θ) _ fun i _ => (int i).integral_prod_left]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_integral_swap (int i)]
        exact integral_mono (int i).integral_prod_right ((γ i).integrable_mul ((cont _).mul Z.continuous_exp)) fun θ =>
          (integral_ite_le (n _ _) (pos i θ) M).trans (mul_assoc ..).ge

end FiniteCoverTheory.Diffusion
