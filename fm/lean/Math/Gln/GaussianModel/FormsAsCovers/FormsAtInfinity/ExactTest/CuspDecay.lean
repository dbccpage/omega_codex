import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.PartitionOfUnity
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ClosedFormDecomposition

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Newton Thom Filter Topology
open Polar (pol move congruence)
open Matrix (of)
open scoped ContDiff MatrixGroups

variable {n m N a : ℕ} {K δ : ℝ}

theorem mild_of_bdd {ι : Type} {U S : Set (Point n)} {w} {f : ι → Point n → ℝ} (h : BoundedUpToOrder U w 2 f) (c : IsCompact S) (s : S ⊆ U) :
    ∃ C ≥ 0, ∀ i, ∀ x ∈ S, Mild (f i) x (C * |w i|) := by
  have op {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ι → Point n → Point n →L[ℝ] E)
      (h : ∀ v, ∃ C ≥ 0, ∀ i, ∀ x ∈ S, ‖u i x v‖ ≤ C * |w i|) : ∃ C ≥ 0, ∀ i, ∀ x ∈ S, ‖u i x‖ ≤ C * |w i| := by
    let b := Module.finBasis ℝ (Point n)
    obtain ⟨K, k, l⟩ := b.exists_opNorm_le (F := E)
    choose C _ h using fun j => h (b j)
    obtain ⟨D, top⟩ := Finite.exists_le C
    exact ⟨K * |D|, by positivity, fun i x m => (l (M := |D| * |w i|) (by positivity) fun j => by grw [h j i x m, top j, ← le_abs_self D]).trans (by linarith)⟩
  obtain ⟨A, a, h₀⟩ := h.1.le S c s
  obtain ⟨B, b, h₁⟩ := op (fun i => fderiv ℝ (f i)) fun v => (h.2 v).1.le S c s
  obtain ⟨C, c, h₂⟩ := op (fun i => fderiv ℝ (fderiv ℝ (f i))) fun u => op (fun i x => fderiv ℝ (fderiv ℝ (f i)) x u) fun v =>
    (Bdd₀.le ((h.2 v).2 u) S c s).imp fun C l => ⟨l.1, fun i x m => by
      simpa [fderiv_clm_apply (((h.1.smooth i x (s m)).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)) (differentiableAt_const v)]
        using l.2 i x m⟩
  refine ⟨A + B + C, by positivity, fun i x m => ⟨eventually_of_mem (h.1.isOpen.mem_nhds (s m)) (h.1.smooth i), fun k l => ?_⟩⟩
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]; exact (h₀ i x m).trans (by gcongr; linarith)
  · rw [norm_iteratedFDeriv_one]; exact (h₁ i x m).trans (by gcongr; linarith)
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]; exact (h₂ i x m).trans (by gcongr; linarith)

structure Falls (N a : ℕ) (K : ℝ) (c : Point n → ℝ) : Prop where
  label {x y : Point n} : x.1 = y.1 → c x = c y
  fixed {γ} : γ ∈ congruence n N → ∀ x, c (move 1 γ.1 x) = c x
  le (g : Matrix (Fin n) (Fin n) ℂ) : IsUnit g.det → ∃ γ ∈ congruence n N, ∃ R ≥ 2, Sized R (g * γ.1) ∧
    Mild (fun h => c (of.symm (of h * g), 0)) unit (K / R ^ a)

theorem Partition.exists_bit [NeZero n] {h ψ C D} (p : Partition (n := n) N δ h ψ C D) : ∃ E, ∀ {e K c}, Falls N (D * e) K c → 0 ≤ K → ∀ s ≥ 0, ∀ i : ℕ,
    Bit N δ (h i) (i + 2) (s * (K / (i + 2) ^ e)) E fun x => s * (c x * ψ i x) := by
  obtain ⟨E, last⟩ := pol fun B => 32 * (2 * ((n * B) ^ 2 * B + 1) * ((n * B) ^ 2 * B + 1) ^ 2 + 1) ^ 2 * B ^ C
  refine ⟨E, fun {e K c} f k s s0 i => ⟨fun e => by simp only [f.label e, (p.bit i).label e], fun m x => by simp only [f.fixed m, (p.bit i).fixed m],
    fun ne => (p.bit i).support (right_ne_zero_of_mul (right_ne_zero_of_mul ne)), fun B l x le g => ?_⟩⟩
  have two : 2 ≤ B := by linarith [i.cast_nonneg (α := ℝ)]
  obtain ⟨γ, m, R, r, sized, mild⟩ := f.le _ g.1
  obtain ⟨I, big, z⟩ := p.late R r x γ m sized
  obtain lt | lt := le_or_gt I i
  · exact .zero (z.mono fun y z => by simp [z.2 i lt]) (by positivity)
  have : 0 ≤ (n * B) ^ 2 * B := by positivity
  have mv := (mild_move (h := 1) (by linarith) (norm_matrix.1 (norm_unit.trans (by linarith))) g.3 le).mono (b := (n * B) ^ 2 * B + 1) (by linarith)
  have fst := (mv.comp (Mild.linear (.fst ℝ _ _) (a := 1) (b := (n * B) ^ 2 * B + 1) (by linarith) zero_le_one (fun y => by simpa using norm_fst_le y)
    (by simpa using mv.2 0 (by simp))) (by linarith)).mono (le_add_of_nonneg_right zero_le_one)
  replace mild := mild.mono (b := K / (i + 2) ^ e) (by rw [pow_mul]; gcongr; exact le_trans (by norm_cast; omega) big)
  rw [show unit = (move 1 (of x.1)⁻¹ x).1 by simp [Polar.move, unit, Matrix.mul_nonsing_inv _ g.1]] at mild
  have mc := (fst.comp mild (le_add_of_nonneg_left (by positivity))).congr (g := c) (.of_forall fun y => f.label (by simp [Polar.move, Matrix.nonsing_inv_mul_cancel_right _ _ g.1]))
  exact ((((Mild.affine (x := x) (a := s) 0 s (by simpa) (by simp [abs_of_nonneg s0])).congr (g := fun _ => s) (by simp)).mul
    (mc.mul ((p.bit i).mild B l x le g)))).mono (le_of_eq_of_le (by generalize (n * B) ^ 2 * B + 1 = T; ring) (mul_le_mul_of_nonneg_left (last B two) (by positivity)))

def coef (U : Forms (m + 2)) : Point (m + 2) → ℂ := berezinMean (density U) 0

theorem coef_label (U : Forms (m + 2)) {x y : Point _} (e : x.1 = y.1) : coef U x = coef U y := by simp [coef, berezinMean, mean_apply, e]

theorem coef_right (U : Forms (m + 2)) (γ x) : coef (right γ U) x = coef U (of.symm (of x.1 * γ.1), 0) := by
  have a (x) : density (right γ U) x = density U (rightAt γ x) := by simp only [density_apply, ← topOf_right, right_etaPow]
  exact .trans (by simp [coef, berezinMean, mean_apply, a, rightAt, Pi.zero_def]) (coef_label U (x := rightAt γ x) rfl)

theorem enough_falls (m) : ∀ᶠ S in enough (m + 2), ∀ {d ht N a} {U : ℕ → Forms (m + 2)}, IsModerate d ht → (∀ B ∈ S, B ∈ under (fun _ => ht) U) →
    Reduces (congruence _ N) ht a → (∀ j, ∀ γ ∈ congruence _ N, right γ (U j) = U j) → ∀ {β : ℂ → ℝ}, ContDiff ℝ ∞ β → ∀ M ≥ 1,
    (∀ z ∈ tsupport β, ‖z‖ ∈ Set.Icc M⁻¹ M) → ∀ t : ℂ →L[ℝ] ℝ, ∃ K > 0, ∀ j, Falls N a K fun x => β (detAt x) * t (coef (U j) x) := by
  obtain ⟨A, a, e⟩ := exists_topOf (m + 2)
  filter_upwards [boundedUpToOrder_right_of_finite_ops a 2] with S s d ht N a U p u red fix β sm M one supp t
  replace s := s (c := 1) (U := U) p (by simp) (by simpa using u)
  simp only [Pi.one_apply, one_mul] at s
  replace s : BoundedUpToOrder (dom _) _ 2 fun a : ℕ × SL(m + 2, ℂ) => density (right a.2 (U a.1)) :=
    ((s.comp (Bdd.const (f := zoom 0) isOpen_dom (fun _ _ => ((zoom 0).restrictScalars ℝ).contDiff.contDiffAt) 2) fun K c s =>
      ⟨_, c.image (zoom 0).continuous, by rintro _ ⟨x, m, rfl⟩; exact (zoom_mem ..).2 (s m), fun _ => Set.mapsTo_image _ _⟩).times
      fun x hx => (Coef.smooth _ x hx).fun_inv (topOf_ne hx)).congr fun a x _ => by
        rw [density_apply, e (right a.2 (U a.1))]; rfl
  let T := {r : ℂ | ‖r ^ (m + 2)‖ ∈ Set.Icc M⁻¹ M}
  have ne {r} (k : r ∈ T) : r ≠ 0 := ne_zero_pow (by simp) (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) k.1))
  have le {r} (k : r ∈ T) : ‖r‖ ≤ M := (le_total ‖r‖ 1).elim (·.trans one) fun l => le_trans (by rw [norm_pow]; exact le_self_pow₀ l (by simp)) k.2
  have compact : IsCompact T := Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage (by fun_prop)) (isBounded_iff_forall_norm_le.2 ⟨M, @le⟩)
  have det (r : ℂ) : (of (r • unit (n := m + 2))).det = r ^ (m + 2) := (Matrix.det_smul 1 r).trans (by simp)
  obtain ⟨C₁, c₁, mild⟩ := mild_of_bdd (BoundedUpToOrder.bilin ((ContinuousLinearMap.id ℝ ℝ).smulRight t) (Bdd.const (f := fun x => β (detAt x)) isOpen_dom
    (fun _ _ => (sm.comp contDiff_detAt).contDiffAt) 2) (s.berezinMean.reindex (·, 0))) (compact.image (f := fun r => (r • unit, 1, 0)) (by fun_prop))
    (Set.image_subset_iff.2 fun r k => ⟨one_ne_zero, (det r).trans_ne (pow_ne_zero _ (ne k))⟩)
  obtain ⟨C₀, mod⟩ := p.le
  obtain ⟨C₂, c₂⟩ := compact.exists_bound_of_continuousOn (f := fun r => C₀ * (1 + ‖r⁻¹ • unit (n := m + 2)‖ + ‖r ^ (m + 2)‖) ^ d)
    fun r k => ContinuousAt.continuousWithinAt (by have := ne k; fun_prop (disch := assumption))
  obtain ⟨C₃, red⟩ := red (2 + 2 * M)
  refine ⟨2 * C₁ * M ^ 2 * |C₂| * |C₃| * 2 ^ a + 1, by positivity, fun j => ⟨fun e => by simp only [detAt, e, coef_label _ e], fun {γ} k x => ?_, fun g u => ?_⟩⟩
  · conv_rhs => rw [← fix j γ k, coef_right]
    rw [coef_label _ (y := (of.symm (of x.1 * γ.1), 0)) (by simp [Polar.move])]; simp [detAt, Polar.move]
  by_cases k : g.det ∈ tsupport β
  swap
  · obtain ⟨R, two, s⟩ := exists_sized u
    have : Tendsto (fun h => (of h * g).det) (𝓝 unit) (𝓝 g.det) :=
      (Continuous.matrix_mul (A := fun h : Capelli.Mat _ => of h) continuous_id continuous_const).matrix_det.tendsto' _ _ (by simp [unit])
    exact ⟨1, one_mem _, R, two, by simpa, .zero ((this.eventually (notMem_tsupport_iff_eventuallyEq.1 k)).mono fun _ z => mul_eq_zero_of_left z _) (by positivity)⟩
  replace k := supp _ k
  obtain ⟨γ, mem, R, R1, b₁, b₂, fall⟩ := red (of.symm g, 1, 0) ⟨one_ne_zero, u.ne_zero⟩ (by
    simp [size, yAt, detAt]; linarith [k.2, inv_le_of_inv_le₀ (by positivity) k.1])
  change ht (of.symm (g * γ.1)) * _ ≤ _ at fall
  have dg : (g * γ.1).det = g.det := by simp
  refine ⟨γ, mem, 2 * R, by linarith, .mono (a := R) ⟨dg ▸ u, norm_matrix.1 b₁, b₂⟩ (by linarith), ?_⟩
  obtain ⟨r, root⟩ := IsAlgClosed.exists_pow_nat_eq g.det (n := m + 2) (by simp)
  replace k : r ∈ T := by rwa [← root] at k
  let σ : SL(m + 2, ℂ) := ⟨r⁻¹ • (g * γ.1), by simp [root, u.ne_zero]⟩
  have low : ht (fun i k => σ i k) ≤ |C₂| * (|C₃| / R ^ a) := by
    have := mod (r⁻¹ • unit) ((det _).trans_ne (by simpa using ne k)) (of.symm (g * γ.1)) (dg.trans_ne u.ne_zero)
    rw [det, inv_pow, norm_inv, inv_inv, show times (r⁻¹ • unit) (of.symm (g * γ.1)) = fun i k => σ i k from smul_one_mul r⁻¹ (g * γ.1)] at this
    exact this.trans (mul_le_mul ((le_abs_self _).trans ((c₂ r k).trans (le_abs_self _))) ((le_div_iff₀ (by positivity)).2 (fall.trans (le_abs_self _)))
      (p.nonneg _) (abs_nonneg _))
  have aff : Mild (fun h => ((r • h, 1, 0) : Point (m + 2))) unit M := (Mild.affine (r • .inl ℝ _ _) ((0, 1, 0) : Point (m + 2))
    (ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun h => by simpa [norm_smul, mul_nonneg, zero_le_one.trans one] using mul_le_mul_of_nonneg_right (le k) (norm_nonneg h))
    (by simpa [norm_smul, one] using mul_le_mul (le k) (norm_unit (n := m + 2)) (norm_nonneg _) (by linarith))).congr (by simp)
  refine ((aff.comp (mild (j, σ) _ ⟨r, k, rfl⟩) one).congr (.of_forall fun h => ?_)).mono ?_
  · change β (of h * g).det * t _ = β (r • of h).det * t (coef (right σ (U j)) _)
    conv_lhs => rw [← fix j γ mem]
    rw [coef_right, coef_right]
    change _ = _ * t (coef (U j) (of.symm ((r • of h) * (r⁻¹ • (g * γ.1))), 0))
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (ne k), one_smul, Matrix.det_smul, Fintype.card_fin, root, Matrix.det_mul, mul_comm g.det, ← mul_assoc (of h)]; rfl
  change 2 * (C₁ * |ht fun i k => σ i k|) * _ ≤ _
  grw [abs_of_nonneg (p.nonneg _), low, ← zero_le_one (α := ℝ), add_zero, mul_pow]
  exact le_of_eq (by field_simp)

theorem under_newton [NeZero n] {B : FormOperator n} (r : B ∈ ops n) (N) : ∀ᶠ k in atTop, ∀ {ht : Capelli.Mat n → ℝ} {μ f b}, IsModerate N ht → Capelli.HasCharacter μ f →
    BoundedBy ht f → b ≠ 0 → B ∈ under (fun _ => ht) (newtonTerm (seed μ k b (W f))) := by
  filter_upwards [converges r N 1] with k c ht μ f b mod ch bd z M
  have y := (isInput_W mod ch bd).ready mod (isCompact_singleton (x := b)) (by simpa) k
  have grows {V : ℕ → ({b} : Set ℂ) → Forms _} (h : Grows (fun x => ht x.1) (-(1 : ℕ)) fun j b => B (V j b)) :
      B ∈ under (fun j g => scale j * ht g) (V · ⟨b, rfl⟩) := fun M => (h M).imp fun C l j => by simpa [scale, mul_assoc] using l j ⟨b, rfl⟩
  obtain ⟨C, l⟩ := made_tame mod.isWeight (Z_made 0) y.tame B r M
  obtain ⟨E, g⟩ := grows (c mod.isWeight _ y.d₁ y.d₂).step M
  refine ⟨max C (2 * E), fun j x hx s => ?_⟩
  have := mod.nonneg x.1
  obtain _ | j := j <;> rw [newtonTerm]
  · replace l := l ⟨b, rfl⟩ x hx s
    simp only [show ∀ (A : FormOperator n) V (i : ({b} : Set ℂ)), each _ A V i = A (V i) from fun _ _ _ => rfl] at l
    exact l.trans (mul_le_mul_of_nonneg_right (le_max_left ..) this)
  have := scale_pos (j + 1)
  rw [map_smul, Forms.smul_apply, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg this.le]
  grw [g j x hx s, ← le_max_right]; simp only [← scale_succ j]; exact le_of_eq (by field_simp)

theorem right_newton [NeZero n] {γ : SL(n, ℂ)} {f} (z : Fixes γ f) (μ k b j) : right γ (newtonTerm (seed μ k b (W f)) j) = newtonTerm (seed μ k b (W f)) j := by
  have t {B : FormOperator n} (c : Commute (right γ) B) (V) : right γ (B V) = B (right γ V) := LinearMap.congr_fun c V
  obtain _ | j := j <;> simp only [newtonTerm, map_smul, map_sub, t (right_made γ (Z_made _)), t (right_seed ..), z.right W_nice]

end FormsAsCovers.Infinity.Exact
