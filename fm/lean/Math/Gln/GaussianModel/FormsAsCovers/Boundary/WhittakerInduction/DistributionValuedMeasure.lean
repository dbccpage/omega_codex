import Gln.GaussianModel.AllRanks.TestFunctions.Families
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff
import Mathlib.Topology.PartitionOfUnity

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Test Filter Topology Set

variable {X : Type} [TopologicalSpace X] {S : Set X}

structure Part (S : Set X) where
  k : ℕ
  pt : Fin k → X
  ω : Fin k → C(X, ℝ)
  mem (i) : pt i ∈ S
  nonneg (i x) : 0 ≤ ω i x
  sum {x} : x ∈ S → ∑ i, ω i x = 1

def Part.Fine (π : Part S) (U : X → Set X) : Prop := ∀ i, tsupport (π.ω i) ⊆ U (π.pt i)

def parts (S : Set X) : Filter (Part S) where
  sets := {A | ∃ U : X → Set X, (∀ a ∈ S, U a ∈ 𝓝 a) ∧ ∀ π : Part S, π.Fine U → π ∈ A}
  univ_sets := ⟨fun _ => univ, by simp⟩
  sets_of_superset := fun ⟨U, a, b⟩ l => ⟨U, a, fun π f => l (b π f)⟩
  inter_sets := fun ⟨U, a, b⟩ ⟨V, c, d⟩ => ⟨U ⊓ V, fun x m => inter_mem (a x m) (c x m),
    fun π f => ⟨b π fun i => (f i).trans inter_subset_left, d π fun i => (f i).trans inter_subset_right⟩⟩

theorem eventually_parts {Q : X → C(X, ℝ) → Prop} (h : ∀ a ∈ S, ∃ U ∈ 𝓝 a, ∀ f : C(X, ℝ), tsupport f ⊆ U → Q a f) :
    ∀ᶠ π in parts S, ∀ i, Q (π.pt i) (π.ω i) := by
  choose! U m h using h
  exact ⟨U, m, fun π f i => h _ (π.mem i) _ (f i)⟩

theorem eventually_fine {Q : X → X → Prop} (h : ∀ a ∈ S, ∀ᶠ x in 𝓝 a, Q a x) : ∀ᶠ π in parts S, ∀ i x, π.ω i x ≠ 0 → Q (π.pt i) x :=
  eventually_parts (Q := fun a f => ∀ x, f x ≠ 0 → Q a x) fun a m => ⟨_, h a m, fun _ s _ z => s (subset_tsupport _ z)⟩

theorem parts_neBot [T2Space X] [LocallyCompactSpace X] (c : IsCompact S) : (parts S).NeBot := by
  refine forall_mem_nonempty_iff_neBot.1 fun A ⟨U, m, h⟩ => ?_
  obtain ⟨t, ts, cov⟩ := c.elim_nhds_subcover (fun a => interior (U a)) fun a s => interior_mem_nhds.2 (m a s)
  let e := t.equivFin.symm
  obtain ⟨f, a, b, d, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact (s := fun i => interior (U (e i))) (fun _ => isOpen_interior) c
    fun x s => have ⟨a, m, k⟩ := mem_iUnion₂.1 (cov s); mem_iUnion.2 ⟨e.symm ⟨a, m⟩, by simpa using k⟩
  exact ⟨⟨_, (e ·), f, fun i => ts _ (e i).2, fun i x => (d i x).1, fun s => by simpa using b s⟩, h _ fun i => (a i).trans interior_subset⟩

theorem Part.mean_le (π : Part S) {x} (m : x ∈ S) {y : Fin π.k → ℝ} {ε : ℝ} (h : ∀ i, π.ω i x ≠ 0 → y i ≤ ε) : ∑ i, π.ω i x * y i ≤ ε := by
  refine (Finset.sum_le_sum (g := fun i => π.ω i x * ε) fun i _ => ?_).trans (by rw [← Finset.sum_mul, π.sum m, one_mul])
  by_cases z : π.ω i x = 0
  exacts [by simp [z], mul_le_mul_of_nonneg_left (h i z) (π.nonneg i x)]

theorem tendsto_of_bound {α : Type*} {l : Filter α} {f : α → ℝ} {x : ℝ} (C : ℝ) (h : ∀ ε > 0, ∀ᶠ a in l, |f a - x| ≤ C * ε) : Tendsto f l (𝓝 x) :=
  Metric.tendsto_nhds.2 fun _ p => have ⟨δ, q, lt⟩ := exists_pos_mul_lt p C; (h δ q).mono fun _ b => b.trans_lt lt

variable {ι : Type} [Fintype ι]

structure IsFamily {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : X → Test ι V) : Prop where
  continuous (y) : Continuous (Φ · y)
  steady {K} : IsCompact K → ∃ N, Steady Φ (𝓟 K) N

abbrev Pairing (X ι : Type) [TopologicalSpace X] [Fintype ι] := Test ι ℝ →ₗ[ℝ] C(X, ℝ) →ₗ[ℝ] ℝ

def IsPairing (S : Set X) (K : Pairing X ι) : Prop :=
  ∀ N ≠ 0, ∃ k, ∃ C ≥ 0, ∀ (φ : Test ι ℝ) (f : C(X, ℝ)), φ.level ∣ N → ∀ B ≥ 0, (∀ x ∈ S, |f x| ≤ B) → |K φ f| ≤ C * φ.seminorm k * B

def riemann (K : Pairing X ι) (Φ : X → Test ι ℝ) (π : Part S) : ℝ := ∑ i, K (Φ (π.pt i)) (π.ω i)

variable {K : Pairing X ι} {Φ : X → Test ι ℝ} {N : ℕ}

theorem IsPairing.sum_le (h : IsPairing S K) (c : IsCompact S) (z : N ≠ 0) : ∃ k, ∃ C ≥ 0, ∀ {I : Type} [Fintype I] (φ : I → Test ι ℝ) (f : I → C(X, ℝ)),
    (∀ i, (φ i).level ∣ N) → ∀ B ≥ 0, (∀ x ∈ S, (∑ i, f i x • φ i).seminorm k ≤ B) → |∑ i, K (φ i) (f i)| ≤ C * B := by
  obtain ⟨k, C, p, b⟩ := h N z
  obtain ⟨A, pa, a⟩ := seminorm_wave_le_size_pow ι k
  obtain ⟨l, D, pd, d⟩ := coeff_le_weight ι ℝ k
  have pw (j : WaveIndex ι) : 0 ≤ j.weight⁻¹ := inv_nonneg.2 (zero_le_one.trans j.one_le_weight)
  refine ⟨l, C * A * D * N ^ (9 * Fintype.card ι) * ∑' j : WaveIndex ι, j.weight⁻¹, mul_nonneg (by positivity) (tsum_nonneg pw), fun {I} _ φ f dv B pb le => ?_⟩
  have s (i) := hasSum_modulatedWindow (K.flip (f i)) (φ := φ i) <| by
    obtain ⟨B, le⟩ := c.exists_bound_of_continuousOn (f i).continuous.continuousOn
    exact ⟨k, C * |B|, fun ψ e => (b ψ _ (e.trans (dv i)) _ (abs_nonneg B) fun x m => (le x m).trans (le_abs_self B)).trans_eq (by ring)⟩
  refine ((hasSum_sum fun i _ => s i).norm_le_of_bounded ((WaveIndex.summable_weight ι).hasSum.mul_left
    (C * A * D * N ^ (9 * Fintype.card ι) * B)) fun j => ?_).trans_eq (by ring)
  have e : ∑ i, coeff j (φ i) • K.flip (f i) (modulatedWindow j) = K (modulatedWindow j) (∑ i, coeff j (φ i) • f i) := by simp
  have := pw j
  have := j.one_le_size
  by_cases! n : ∀ i, coeff j (φ i) = 0
  · simp only [n, zero_smul, Finset.sum_const_zero, norm_zero]; positivity
  obtain ⟨i, n⟩ := n
  rw [e]
  refine (b _ _ ((fits_of_coeff n).level_dvd.trans (dv i)) (D * (N ^ (9 * Fintype.card ι) * B) * j.weight⁻¹ / j.size ^ k) (by positivity) fun x m => ?_).trans ?_
  · rw [le_div_iff₀' (by positivity)]
    refine le_trans (by simp [mul_comm]) ((d (∑ i, f i x • φ i) j).trans ?_)
    have := (∑ i, f i x • φ i).seminorm_nonneg l
    gcongr
    exacts [Nat.le_of_dvd z.bot_lt (level_sum_dvd fun i _ => (level_smul_dvd ..).trans (dv i)), le x m]
  · grw [a]; apply le_of_eq; field_simp

theorem IsPairing.riemann_le (h : IsPairing S K) (c : IsCompact S) (z : N ≠ 0) : ∃ k, ∃ C ≥ 0, ∀ Φ : X → Test ι ℝ, ∀ B ≥ 0,
    (∀ x ∈ S, (Φ x).level ∣ N ∧ (Φ x).seminorm k ≤ B) → ∀ π : Part S, |riemann K Φ π| ≤ C * B := by
  obtain ⟨k, C, p, b⟩ := h.sum_le c z
  refine ⟨k, C, p, fun Φ B pb le π => b _ _ (fun i => (le _ (π.mem i)).1) B pb fun x m => ?_⟩
  refine (seminorm_sum_le ..).trans ?_
  simp only [seminorm_smul, Real.norm_of_nonneg (π.nonneg _ _)]
  exact π.mean_le m fun i _ => (le _ (π.mem i)).2

def value (S : Set X) (K : Pairing X ι) (Φ : X → Test ι ℝ) : ℝ := limUnder (parts S) (riemann K Φ)

variable [T2Space X] [LocallyCompactSpace X] [FirstCountableTopology X]

omit [T2Space X] in
theorem IsFamily.tendsto {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {Φ : X → Test ι V} (h : IsFamily Φ) (a k) :
    Tendsto (fun x => (Φ x - Φ a).seminorm k) (𝓝 a) (𝓝 0) :=
  have ⟨_, c, m⟩ := exists_compact_mem_nhds a
  have ⟨_, s⟩ := h.steady c
  (s.comp (f := id) (tendsto_principal.2 m)).tendsto (fun y => (h.continuous y).tendsto a) k

theorem IsPairing.tendsto (h : IsPairing S K) (c : IsCompact S) (f : IsFamily Φ) : Tendsto (riemann K Φ) (parts S) (𝓝 (value S K Φ)) := by
  have := parts_neBot c
  obtain ⟨N, s⟩ := f.steady c
  obtain ⟨k, C, p, b⟩ := h.sum_le c s.ne_zero
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε pe => ?_⟩))
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt pe (2 * C)
  have near : ∀ᶠ π in parts S, ∀ x ∈ S, (Φ x - ∑ i, π.ω i x • Φ (π.pt i)).seminorm k ≤ δ := by
    filter_upwards [eventually_fine fun a _ => (f.tendsto a k).eventually (ge_mem_nhds q)] with π fine x m
    rw [← one_smul ℝ (Φ x), ← π.sum m, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine (seminorm_sum_le ..).trans ?_
    simp only [← smul_sub, seminorm_smul, Real.norm_of_nonneg (π.nonneg _ _)]
    exact π.mean_le m (fine · x)
  refine ⟨_, image_mem_map near, ?_⟩
  rintro _ ⟨π, u, rfl⟩ _ ⟨σ, v, rfl⟩
  have := b (Sum.elim (Φ ∘ π.pt) (Φ ∘ σ.pt)) (Sum.elim π.ω (-σ.ω)) (Sum.rec (s.level <| π.mem ·) (s.level <| σ.mem ·)) (δ + δ) (by positivity) fun x m => by
    have := (seminorm_sub_le ..).trans (add_le_add (v x m) (u x m))
    rw [sub_sub_sub_cancel_left] at this
    simpa [sub_eq_add_neg] using this
  refine lt_of_le_of_lt (le_of_eq ?_) (this.trans_lt (by linarith))
  simp [Real.dist_eq, riemann, sub_eq_add_neg]

theorem IsPairing.value_eq (h : IsPairing S K) (c : IsCompact S) (φ : Test ι ℝ)
    (e : ∀ a ∈ S, ∃ U ∈ 𝓝 a, ∀ f : C(X, ℝ), tsupport f ⊆ U → K (Φ a) f = K φ f) : value S K Φ = K φ 1 := by
  have := parts_neBot c
  refine (tendsto_const_nhds.congr' ((eventually_parts e).mono fun π e => ?_)).limUnder_eq
  obtain ⟨k, C, -, b⟩ := h _ φ.level_ne_zero
  simpa [riemann, e, sub_eq_zero] using b φ (1 - ∑ i, π.ω i) dvd_rfl 0 le_rfl fun x m => by simp [π.sum m]

omit [TopologicalSpace X] in
theorem of_local {Q : Test ι ℝ → Prop} (add : ∀ φ ψ, Q φ → Q ψ → Q (φ + ψ)) {φ : Test ι ℝ} (c : HasCompactSupport φ) (zero : Q 0)
    (h : ∀ y ∈ tsupport φ, ∃ O ∈ 𝓝 y, ∀ ψ : Test ι ℝ, HasCompactSupport ψ → tsupport ψ ⊆ O → Q ψ) : Q φ := by
  suffices ∃ O, IsOpen O ∧ tsupport φ ⊆ O ∧ ∀ ψ : Test ι ℝ, HasCompactSupport ψ → tsupport ψ ⊆ O → Q ψ from
    have ⟨_, _, s, k⟩ := this; k φ c s
  refine c.isCompact.induction_on (p := fun s => ∃ O, IsOpen O ∧ s ⊆ O ∧ ∀ ψ : Test ι ℝ, HasCompactSupport ψ → tsupport ψ ⊆ O → Q ψ)
    ⟨∅, isOpen_empty, le_rfl, fun ψ _ s => ?_⟩ (fun _ _ l ⟨O, o, s, k⟩ => ⟨O, o, l.trans s, k⟩)
    (fun _ _ ⟨O, o, s, k⟩ ⟨O', o', s', k'⟩ => ⟨_, o.union o', union_subset_union s s', fun ψ c l => ?_⟩) fun y m => ?_
  · convert zero; exact Test.ext fun y => image_eq_zero_of_notMem_tsupport fun m => s m
  · obtain ⟨A, B, a, b, la, lb, e⟩ := c.isCompact.binary_compact_cover o o' l
    obtain ⟨χ, one, -, -, lχ⟩ := exists_plateau a o la
    have t : tsupport (ψ - χ.mul ψ) ⊆ B := closure_minimal (fun y z => by
      by_contra n
      by_cases m : y ∈ A
      · simp [one y m] at z
      · simp [image_eq_zero_of_notMem_tsupport (f := ψ) (x := y) (by simp [e, m, n])] at z) b.isClosed
    simpa using add (χ.mul ψ) _ (k _ (c.mul_left (f := χ)) ((tsupport_mul_subset_left (f := χ) (g := ψ)).trans lχ))
      (k' _ (b.of_isClosed_subset (isClosed_tsupport _) t) (t.trans lb))
  · obtain ⟨O, o, k⟩ := h y m
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 o), _, isOpen_interior, le_rfl, fun ψ c l => k ψ c (l.trans interior_subset)⟩

end FormsAsCovers.Boundary
