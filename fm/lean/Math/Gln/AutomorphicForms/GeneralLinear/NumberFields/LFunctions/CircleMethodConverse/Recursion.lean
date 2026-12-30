import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Cutoff

noncomputable section
namespace GeneralLinearForms.Arcs.RecursiveChain
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

variable (D : Data E n) (a : ℕ → Place E → ℂ)

def W (i : ℕ) (g : GA (n + 1) E) : ℂ := ∑' y : Above (n + 1) → E, D.chain a i (global (upper y) * g)

def Chain : Prop := ∀ i, Continuous (D.chain a i) ∧ Integrable (D.chain a i) .haar ∧
    ∀ t : ℝ, ∃ Ω, IsCompact Ω ∧ ∀ x, D.chain a i x ≠ 0 → detPos x ≤ t → x ∈ Ω

lemma rows_zero (g : GA (n + 1) E) : D.rows a 0 g = W D a (n + 1) g := by
  unfold Data.rows W
  rw [← Function.Injective.tsum_eq (upper_injective (n := n + 1) (R := E))]
  · refine tsum_congr fun y => ite_eq_left fun i l _ h => ?_
    rcases h.lt_or_eq with h | rfl
    · rw [upper_of_lt _ h]; simp [Matrix.one_apply, h.ne']
    · rw [upper_self]; simp
  · intro γ h
    have := (ite_ne_right_iff.1 h).1
    refine ⟨_, upper_entries (fun i j l => ?_) fun i => ?_⟩
    · rw [this i j (Nat.zero_le _) l.le]; simp [Matrix.one_apply, l.ne']
    · rw [this i i (Nat.zero_le _) le_rfl]; simp

lemma last_upper {R : Type} [CommRing R] (y : Above (n + 1) → R) (g : GL (Fin (n + 1)) R) : (upper y * g).1 (.last n) = g.1 (.last n) := by
  ext j
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n), upper_self, one_mul]
  · intro l _ h
    rw [upper_of_lt _ ((Fin.le_last l).lt_of_ne h), zero_mul]
  · simp

variable {D a}

lemma finite_terms (h : Chain D a) (i : ℕ) {K : Set (GA (n + 1) E)} (c : IsCompact K) :
    ∃ s : Finset (Above (n + 1) → E), ∀ g ∈ K, ∀ y ∉ s, D.chain a i (global (upper y) * g) = 0 := by
  obtain ⟨T, hT⟩ := exists_subset_slab_of_isCompact₂ c
  obtain ⟨Ω, cΩ, hΩ⟩ := (h i).2.2 T
  have f := (finite_moves c cΩ).preimage (upper_injective (n := n + 1) (R := E)).injOn
  refine ⟨f.toFinset, fun g m y hy => ?_⟩
  by_contra e
  refine hy (f.mem_toFinset.2 ⟨g, m, hΩ _ e ?_⟩)
  rw [detPos_mul, detPos_global, zero_add]
  exact (abs_le.1 (mem_boundedDeterminantSet_iff.1 (hT m))).2

lemma W_cont (h : Chain D a) (i : ℕ) : Continuous (W D a i) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨K, c, m⟩ := exists_compact_mem_nhds g
  obtain ⟨s, hs⟩ := finite_terms h i c
  have : Continuous fun g => ∑ y ∈ s, D.chain a i (global (upper y) * g) :=
    continuous_finsetSum _ fun y _ => (h i).1.comp (continuous_const.mul continuous_id)
  refine this.continuousAt.congr ?_
  filter_upwards [m] with x hx
  exact (tsum_eq_sum fun y hy => hs x hx y hy).symm

lemma W_zero (hk : St_ker E) : W D a 0 = seed 1 (kap D) := by
  ext g
  have i : Integrable fun y => kap D (upper y * g) * adeleClassCharacter 1 (-simple y) := by
    refine (Series.continuous_integrand (kap_cont D) g).integrable_of_hasCompactSupport (HasCompactSupport.mul_right ?_)
    exact (kap_compact D hk).comp_isClosedEmbedding (g := fun y => upper y * g)
      ((Homeomorph.mulRight g).isClosedEmbedding.comp isClosedEmbedding_upper)
  rw [seed, ← tsum_integral_cell_right i]
  refine tsum_congr fun γ => ?_
  simp only [Data.chain, whittaker, Series.waveRightInvariant, upper_unipotentMul, global_upper, mul_assoc]
  rfl

lemma row_cont (g : GA (n + 1) E) : Continuous fun x : GA (n + 1) E => D.cut ((g * x⁻¹).1 (.last n)) :=
  (cut_cont D).comp (continuous_pi fun j => (Units.continuous_val.comp (continuous_const.mul continuous_inv)).matrix_elem _ j)

lemma support_step (hk : St_ker E) (ha : Bdd a) (h : Chain D a) (i : ℕ) (g : GA (n + 1) E) : ∃ Ω, IsCompact Ω ∧
    ∀ x ∉ Ω, ∀ y, D.chain a i (global (upper y) * (g * x⁻¹)) * ker (a i) D.φ (n + 2) 0 x = 0 := by
  obtain ⟨C, hC⟩ := good D hk ha
  obtain ⟨Ω, cΩ, hΩ⟩ := (h i).2.2 (detPos g + C)
  obtain ⟨T, hT⟩ := exists_subset_slab_of_isCompact₂ cΩ
  obtain ⟨Ω', c', h'⟩ := (hC i).compact (detPos g + T)
  refine ⟨Ω', c', fun x hx y => ?_⟩
  by_contra e
  obtain ⟨e1, e2⟩ := mul_ne_zero_iff.1 e
  have d : detPos (global (upper y) * (g * x⁻¹)) = detPos g - detPos x := by
    rw [detPos_mul, detPos_mul, detPos_global, detPos_inv]; ring
  have l := (hC i).low x e2
  have := (abs_le.1 (mem_boundedDeterminantSet_iff.1 (hT (hΩ _ e1 (by linarith))))).1
  exact hx (h' x e2 (by linarith))

lemma step_cont (hk : St_ker E) (ha : Bdd a) (h : Chain D a) (i : ℕ) (g : GA (n + 1) E) :
    Continuous fun x => D.cut ((g * x⁻¹).1 (.last n)) * W D a i (g * x⁻¹) * ker (a i) D.φ (n + 2) 0 x := by
  obtain ⟨C, hC⟩ := good D hk ha
  exact ((row_cont g).mul ((W_cont h i).comp (continuous_const.mul continuous_inv))).mul (hC i).continuous

lemma step_compact (hk : St_ker E) (ha : Bdd a) (h : Chain D a) (i : ℕ) (g : GA (n + 1) E) :
    HasCompactSupport fun x => D.cut ((g * x⁻¹).1 (.last n)) * W D a i (g * x⁻¹) * ker (a i) D.φ (n + 2) 0 x := by
  obtain ⟨Ω, c, hΩ⟩ := support_step hk ha h i g
  refine HasCompactSupport.intro c fun x hx => ?_
  simp only [W, mul_assoc (D.cut _), ← tsum_mul_right, hΩ x hx, tsum_zero, mul_zero]

lemma W_succ (hk : St_ker E) (ha : Bdd a) (h : Chain D a) (i : ℕ) (g : GA (n + 1) E) :
    W D a (i + 1) g = ∫ x, D.cut ((g * x⁻¹).1 (.last n)) * W D a i (g * x⁻¹) * ker (a i) D.φ (n + 2) 0 x ∂.haar := by
  obtain ⟨C, hC⟩ := good D hk ha
  obtain ⟨Ω, c, hΩ⟩ := support_step hk ha h i g
  obtain ⟨s, hs⟩ := finite_terms h i (c.image (f := fun x => g * x⁻¹) (continuous_const.mul continuous_inv))
  have z : ∀ x, ∀ y ∉ s, D.chain a i (global (upper y) * (g * x⁻¹)) * ker (a i) D.φ (n + 2) 0 x = 0 := fun x y hy => by
    by_cases m : x ∈ Ω
    · rw [hs _ ⟨x, m, rfl⟩ y hy, zero_mul]
    · exact hΩ x m y
  have e : ∀ y, D.chain a (i + 1) (global (upper y) * g) =
      ∫ x, D.cut ((g * x⁻¹).1 (.last n)) * (D.chain a i (global (upper y) * (g * x⁻¹)) * ker (a i) D.φ (n + 2) 0 x) ∂.haar := fun y => by
    simp only [Data.chain, mul_assoc]
    congr 1 with x
    rw [global_upper, last_upper]
  rw [W, tsum_eq_sum (s := s) fun y hy => by simp [e, z _ y hy]]
  simp only [e]
  rw [← integral_finsetSum]
  · congr 1 with x
    rw [← Finset.mul_sum, mul_assoc, W, ← tsum_mul_right, tsum_eq_sum (z x)]
  · intro y _
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro c fun x hx => by rw [hΩ x hx, mul_zero])
    exact (row_cont g).mul (((h i).1.comp (continuous_const.mul (continuous_const.mul continuous_inv))).mul (hC i).continuous)

lemma W_upper (hk : St_ker E) (ha : Bdd a) (h : Chain D a) (i : ℕ) (y : Above (n + 1) → Adele E) (g : GA (n + 1) E) :
    W D a i (upper y * g) = adeleClassCharacter 1 (simple y) * W D a i g := by
  induction i generalizing g with
  | zero => rw [W_zero hk, seed_upper]
  | succ i ih =>
    rw [W_succ hk ha h, W_succ hk ha h, ← integral_const_mul]
    congr 1 with x
    rw [mul_assoc (upper y), last_upper, ih]; ring

theorem rows_upper (hk : St_ker E) (D : Data E n) (a : ℕ → Place E → ℂ) (ha : Bdd a) (h : Chain D a) (y : Above (n + 1) → Adele E) (g : GA (n + 1) E) :
    D.rows a 0 (upper y * g) = adeleClassCharacter 1 (simple y) * D.rows a 0 g := by
  rw [rows_zero, rows_zero, W_upper hk ha h]

lemma exists_of_integral_ne {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} (h : ∫ x, f x ∂μ ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! e
  simp [e] at h

lemma W_zero_support (hk : St_ker E) {g : GA (n + 1) E} (e : W D a 0 g ≠ 0) : ∃ y, upper y * g ∈ unitsOff (n + 1) ∅ := by
  rw [W_zero hk] at e
  obtain ⟨y, e⟩ := exists_of_integral_ne e
  exact ⟨y, Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul e)⟩

lemma W_support (hk : St_ker E) (ha : Bdd a) (h : Chain D a) (i : ℕ) {g : GA (n + 1) E} (e : W D a i g ≠ 0) :
    ∃ y, ∀ v j l, ‖(comp v (upper y * g)).1 j l‖ ≤ 1 := by
  induction i generalizing g with
  | zero =>
    obtain ⟨y, m⟩ := W_zero_support hk e
    exact ⟨y, fun v => (mem_max.1 (mem_unitsOff.1 m v (by simp))).1⟩
  | succ i ih =>
    rw [W_succ hk ha h] at e
    obtain ⟨x, e⟩ := exists_of_integral_ne e
    obtain ⟨y, m⟩ := ih (right_ne_zero_of_mul (left_ne_zero_of_mul e))
    have e2 := right_ne_zero_of_mul e
    rw [ker_zero] at e2
    refine ⟨y, fun v => ?_⟩
    have := int_mul (m v) (B := (comp v x).1) fun j l => mem_integral.1 ((ite_ne_right_iff.1 e2).1 j l) v
    rwa [← Units.val_mul, ← map_mul, mul_assoc, inv_mul_cancel_right] at this

end GeneralLinearForms.Arcs.RecursiveChain
