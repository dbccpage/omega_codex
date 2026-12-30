import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.Limit
import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.WindowDivisors

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Set
open scoped ENNReal
variable {𝒰 : Ultrafilter ℕ}

def Below (𝒰 : Ultrafilter ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop := ∀ η > 0, ∀ᶠ n in 𝒰, f n ≤ a + η

namespace Below
variable {f g : ℕ → ℝ} {a b c : ℝ}

theorem of_tendsto (t : Tendsto f 𝒰 (𝓝 a)) : Below 𝒰 f a := fun _ p => t.eventually_le_const (by linarith)

theorem mono (h : Below 𝒰 f a) (l : ∀ n, g n ≤ f n) (k : a ≤ b) : Below 𝒰 g b := fun η p => (h η p).mono fun n _ => by linarith [l n]

theorem add (h : Below 𝒰 f a) (k : Below 𝒰 g b) : Below 𝒰 (fun n => f n + g n) (a + b) := fun _ p =>
  ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ _ => by linarith

theorem sum {ι : Type} {s : Finset ι} {f : ι → ℕ → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Below 𝒰 (f i) (a i)) : Below 𝒰 (∑ i ∈ s, f i ·) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => exact of_tendsto (by simp)
  | cons i s n k => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (k h.2)

theorem mul (h : Below 𝒰 f a) (p : 0 < c) : Below 𝒰 (c * f ·) (c * a) := fun _ q =>
  (h _ (div_pos q p)).mono fun _ l => (mul_le_mul_of_nonneg_left l p.le).trans_eq (by field_simp)

theorem le (h : Below 𝒰 f a) (t : Tendsto f 𝒰 (𝓝 b)) : b ≤ a := le_of_forall_pos_le_add fun η p => le_of_tendsto t (h η p)

end Below

variable {L L₁ L₂ : Lin} [World L] [World L₁] [World L₂] {Γ : Passage L L₁ L₂ 𝒰} {y : ℕ → L.SubspaceFlag} {A : L₂.SubspaceFlag}

theorem Passage.Tends.below (t : Γ.Tends y A) (f : ∀ n, (y n).height ≠ ∞) : Below 𝒰 (fun n => -(y n).height.toReal) (-A.height.toReal) := fun η p =>
  by_contra fun h => by
    rw [← Ultrafilter.eventually_not] at h
    obtain ⟨n, l⟩ := h.exists
    linarith [ENNReal.toReal_le_of_le_ofReal (b := A.height.toReal - η) (by linarith [(y n).height.toReal_nonneg])
      (t.height_le (h.mono fun n _ => (ENNReal.ofReal_toReal (f n)).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))))]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {z : ℕ → Z} {B : ℝ} {U : Set Z} {V : L₁.Div}

theorem abs_mul_response_sub_le {a a' N R Y : ℝ} {m m' y : L.SubspaceFlag} (n : ‖m‖ ≤ N) (r : |a'| ≤ R) (l : ‖y‖ ≤ Y) (v o) :
    |a * response v o m y - a' * response v o m' y| ≤ (N + R) * Y * dist (a, Sq.mk m) (a', Sq.mk m') := by
  have d : |a - a'| ≤ dist (a, Sq.mk m) (a', Sq.mk m') := le_max_left ..
  have d' : d2 m m' ≤ dist (a, Sq.mk m) (a', Sq.mk m') := le_max_right ..
  have := y.norm_nonneg; have := m.norm_nonneg.trans n; have := (abs_nonneg _).trans r
  grw [abs_sub_le _ (a' * response v o m y), ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_rampPairing_le, abs_rampPairing_sub_left, rampDist_le_l2Dist, n, d, d', r, l]
  linarith

variable (Γ T) in
theorem Passage.exists_isWindowDivisor_term (z : ℕ → Z) (B) {U : ℕ → Set Z} (m : ∀ n, MeasurableSet (U n)) :
    ∃ V, 0 ≤ V ∧ ∀ n, IsWindowDivisor T (z n) (U n ∩ zone Z B) (Γ.Λ.term n V) := by
  have m (n) := (m n).inter (jordan_zone B).1
  choose W w using fun n => Principle.exists_isWindowDivisor T (z n) (m n) inter_subset_right
  obtain ⟨V, e⟩ := Γ.Λ.exists_div W (.of_forall fun n => by simpa [abs_of_nonneg (w n).1] using (w n).ddeg_le_of_subset_zone (m n) inter_subset_right)
  exact ⟨V, Γ.nonneg_iff.2 fun n => e n ▸ (w n).1, fun n => e n ▸ w n⟩

variable [Sheaves L₂] [Places L₂] {P : Probe L₂ Z}

variable (Γ T z B P) in
structure Follows : Prop where
  far : Tendsto z 𝒰 (comap Z.pos atTop)
  law : P.μ.map P.ζ = volume.restrict (zone Z B)
  part {U : Set Z} {V : L₁.Div} : Jordan U → U ⊆ zone Z B → (∀ n, IsWindowDivisor T (z n) U (Γ.Λ.term n V)) → order (Γ.e.div V) =ᵐ[volume] (P.ζ ⁻¹' U).indicator (order P.J)

variable (Γ P) in
def Passage.respond (κ : Z → ℝ) (m : Z → L.SubspaceFlag) (A : L₂.SubspaceFlag) : ℝ := ∫ v, κ (P.ζ v) * response v (order P.J v) (Γ.up (m (P.ζ v))) A ∂P.μ

@[fun_prop] theorem measurable_ζ (P : Probe L₂ Z) : Measurable P.ζ := P.measurable
@[fun_prop] theorem measurable_order' (V : L₂.Div) : Measurable (order V) := measurable_order V

namespace Follows
variable (F : Follows Γ T z B P)
include F

theorem order_eq (j : Jordan U) (w : ∀ n, IsWindowDivisor T (z n) (U ∩ zone Z B) (Γ.Λ.term n V)) :
    order (Γ.e.div V) =ᵐ[volume] (P.ζ ⁻¹' U).indicator (order P.J) := by
  have a : ∀ᵐ v ∂P.μ, P.ζ v ∈ zone Z B := ae_of_ae_map (p := (· ∈ zone Z B)) P.measurable.aemeasurable (F.law ▸ ae_restrict_mem (jordan_zone B).1)
  filter_upwards [F.part (j.inter (jordan_zone B)) inter_subset_right w, ae_weight.1 a] with v e m
  rcases (order_nonneg P.J v).eq_or_lt' with h | h
  · classical simp [e, indicator_apply, h]
  · classical simp only [e, indicator_apply, mem_preimage (f := P.ζ), mem_inter_iff, m h, and_true]

theorem integral {f : Z → ℝ} (m : Measurable f) : ∫ v, f (P.ζ v) ∂P.μ = ∫ ζ in zone Z B, f ζ := by
  rw [← F.law, integral_map P.measurable.aemeasurable m.aestronglyMeasurable]

theorem tendsto {f : Z → ℝ} (b : BddReal f) (c : ∀ᵐ ζ, ContinuousAt f ζ) :
    Tendsto (fun n => ∫ ω, f (offset T (z n) ω) ∂near T (z n) B) 𝒰 (𝓝 (∫ v, f (P.ζ v) ∂P.μ)) := F.integral b.1 ▸ (tendsto_near T b c B).comp F.far

theorem exists_cells {E : Type} [PseudoMetricSpace E] {f : Z → E} {ε : ℝ} (r : Riemann f) (p : 0 < ε) : ∃ (t : ℕ) (x : Fin t → Z) (k : Z → Fin t),
    Measurable k ∧ (∀ l, Jordan (k ⁻¹' {l})) ∧ (∀ l, P.μ.real (P.ζ ⁻¹' (k ⁻¹' {l})) ≤ ε) ∧ BddReal (fun ζ => dist (f ζ) (f (x (k ζ)))) ∧
      ∫ v, dist (f (P.ζ v)) (f (x (k (P.ζ v)))) ∂P.μ ≤ ε ∧
        ∀ᶠ n in 𝒰, ∫ ω, dist (f (offset T (z n) ω)) (f (x (k (offset T (z n) ω)))) ∂near T (z n) B ≤ ε := by
  obtain ⟨t, x, k, m, c, s, l⟩ := r.exists_cells B p
  have b := r.bddReal (g := (x <| k ·)) (Measurable.of_discrete.comp m)
  rw [← F.integral b.1] at l
  refine ⟨t, x, k, m, fun l => ⟨m (.singleton l), c.mono fun _ e => e.mono fun _ e => by simp [e]⟩, fun l => ?_, b, l.le,
    (F.tendsto b ?_).eventually_le_const l⟩
  · rw [← map_measureReal_apply P.measurable (m (.singleton l)), F.law, measureReal_restrict_apply (m (.singleton l))]; exact s l
  · filter_upwards [c, r.3] with ζ e c using ContinuousAt.congr (c.dist (tendsto_const_nhds (x := f (x (k ζ))))) (e.mono fun _ e => by simp [e])

theorem cell_le (j : Jordan U) (t : Γ.Tends y A) (a g : ℝ) (m) {S : ℕ → Set Z} (s : ∀ n, MeasurableSet (S n)) :
    Below 𝒰 (fun n => ∫ ω in offset T (z n) ⁻¹' (U ∩ S n), (a * response ω.2 (depth D ω) m (y n) - g) ∂near T (z n) B)
      (∫ v in P.ζ ⁻¹' U, max (a * response v (order P.J v) (Γ.up m) A - g) 0 ∂P.μ) := by
  have u (n) := j.1.inter (s n); have o := (jordan_zone (Z := Z) B).1
  obtain ⟨V, p, v⟩ := Γ.exists_isWindowDivisor_term T z B u
  obtain ⟨W, q, w⟩ := Γ.exists_isWindowDivisor_term T z B fun n => j.1.diff (s n)
  have p' := Γ.e.div_nonneg p; have q' := Γ.e.div_nonneg q
  have add := F.order_eq (V := V + W) j fun n => by
    simpa [← union_inter_distrib_right] using (v n).add (w n) (disjoint_left.2 fun _ h k => k.1.2 h.1.2)
  have inf : ddeg (Γ.e.div (V ⊓ W)) = 0 := tendsto_nhds_unique (Γ.tendsto_divisorDegree _) <| tendsto_const_nhds.congr fun n => by
    have k : IsWindowDivisor T (z n) ∅ (Γ.Λ.term n (V ⊓ W)) := by rw [Γ.Λ.term_inf]; convert (v n).inf (w n); grind
    rw [k.degree_eq₂ .empty]; simp
  rw [Γ.e.div_inf, ← integral_order (le_inf p' q'), integral_eq_zero_iff_of_nonneg (order_nonneg _) (integrable_order _)] at inf
  let E := P.ζ ⁻¹' U ∩ {v | order (Γ.e.div V) v ≠ 0}
  have me : MeasurableSet E := (P.measurable j.1).inter (measurable_order _ (.compl (.singleton 0)))
  have e : order (Γ.e.div V) =ᵐ[volume] E.indicator (order P.J) := by
    filter_upwards [add, inf, order_add p' q', order_inf p' q'] with v a b c d
    classical simp only [map_add, c, d, indicator_apply, Pi.zero_apply, E] at a b ⊢
    grind
  refine (Below.of_tendsto (((Γ.tendsto_resp p m t).const_mul a).sub ((Γ.tendsto_divisorDegree V).mul_const g))).mono (fun n => ?_) ?_
  · rw [integral_sub (BddReal.integrable (by fun_prop)) (integrable_const _), integral_const_mul, restrict_near T (u n), (v n).resp_eq ((u n).inter o),
      (v n).degree_eq₂ ((u n).inter o), setIntegral_const, smul_eq_mul]
  · rw [resp_eq me e, degree_eq₂ me e p', ← integral_const_mul, ← smul_eq_mul _ g, ← setIntegral_const,
      ← integral_sub (BddReal.integrable (by fun_prop)) (integrable_const _)]
    have b : BddReal fun v => a * response v (order P.J v) (Γ.up m) A - g := by fun_prop
    exact (integral_mono b.integrable (b.max (.const 0)).integrable fun v => le_max_left _ 0).trans
      (setIntegral_mono_set (b.max (.const 0)).integrable (.of_forall fun _ => le_max_right ..) (.of_forall inter_subset_left))

theorem sets_le (t : Γ.Tends y A) {a g : Z → ℝ} {m : Z → L.SubspaceFlag} (ba : BddReal a) (bg : BddReal g) (bm : BddFlags m) (ca : ∀ᵐ ζ, ContinuousAt a ζ)
    (cg : Continuous g) (cm : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) {S : ℕ → Set Z} (s : ∀ n, MeasurableSet (S n)) :
    Below 𝒰 (fun n => ∫ ω in offset T (z n) ⁻¹' S n,
        (a (offset T (z n) ω) * response ω.2 (depth D ω) (m (offset T (z n) ω)) (y n) - g (offset T (z n) ω)) ∂near T (z n) B)
      (∫ v, max (a (P.ζ v) * response v (order P.J v) (Γ.up (m (P.ζ v))) A - g (P.ζ v)) 0 ∂P.μ) := fun η p => by
  obtain ⟨N, bn⟩ := bm.bounded; obtain ⟨R, br⟩ := ba.bounded
  let K := (N + R) * (‖A‖ + 1)
  have k₀ : 0 ≤ K := by have := (m 1).norm_nonneg.trans (bn 1); have := (abs_nonneg _).trans (br 1); have := A.norm_nonneg; positivity
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt p (2 * K + 3)
  obtain ⟨_, x, k, mk, j, -, bd, i, i'⟩ := F.exists_cells (((Riemann.of_real ba ca).prod (.of_flags bm cm)).prod (.of_real bg (.of_forall cg.tendsto))) e
  have key {r r' : ℝ} {u u' : (ℝ × Sq (L.Sub Unit)) × ℝ} (h : |r - r'| ≤ K * dist u.1 u'.1) : |r - u.2 - (r' - u'.2)| ≤ (K + 1) * dist u u' := by
    have : |u.2 - u'.2| ≤ dist u u' := le_max_right ..
    grw [show dist u.1 u'.1 ≤ dist u u' from le_max_left ..] at h; grind
  have h := abs_cells_le (ν := P.μ) (K := K + 1) (F := fun l v => max (a (x l) * response v (order P.J v) (Γ.up (m (x l))) A - g (x l)) 0)
    (G := fun v => max (a (P.ζ v) * response v (order P.J v) (Γ.up (m (P.ζ v))) A - g (P.ζ v)) 0) (mk.comp P.measurable) (fun _ => by fun_prop) (by fun_prop)
    (bd.comp P.measurable) fun v => (abs_max_sub_max_le_abs ..).trans <| key (u := (_, _)) (u' := (_, _)) <|
      (abs_mul_response_sub_le ((Γ.norm_up _).trans_le (bn _)) (br _) (lt_add_one _).le ..).trans_eq congr(K * max _ $(Γ.d2_up ..))
  filter_upwards [i', t.norm.eventually_le_const (lt_add_one _),
    Below.sum (s := .univ) (fun l _ => F.cell_le (j l) t (a (x l)) (g (x l)) (m (x l)) s) ε e] with n i' b l
  have o := measurable_offset T (z n)
  have h' := abs_cells_le (ν := (near T (z n) B).restrict (offset T (z n) ⁻¹' S n)) (K := K + 1)
    (F := fun l ω => a (x l) * response ω.2 (depth D ω) (m (x l)) (y n) - g (x l))
    (G := fun ω => a (offset T (z n) ω) * response ω.2 (depth D ω) (m (offset T (z n) ω)) (y n) - g (offset T (z n) ω)) (mk.comp o) (fun _ => by fun_prop)
    (by fun_prop) (bd.comp o) fun ω => key (u := (_, _)) (u' := (_, _)) (abs_mul_response_sub_le (bn _) (br _) b ..)
  grw [i] at h; grw [setIntegral_le_integral (bd.comp o).integrable (.of_forall fun _ => dist_nonneg), i'] at h'
  simp only [preimage_comp, Measure.restrict_restrict' (o (s n)), preimage_inter] at h h' l
  linarith [abs_le.1 h, abs_le.1 h']

theorem weights_le (t : Γ.Tends y A) {a g : Z → ℝ} {m : Z → L.SubspaceFlag} (ba : BddReal a) (bg : BddReal g) (bm : BddFlags m) (ca : ∀ᵐ ζ, ContinuousAt a ζ)
    (cg : Continuous g) (cm : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) {u : ℕ → Z → ℝ} (s : ∀ n, Measurable (u n)) (i : ∀ n ζ, u n ζ ∈ Icc 0 1) :
    Below 𝒰 (fun n => ∫ ω, u n (offset T (z n) ω) *
        (a (offset T (z n) ω) * response ω.2 (depth D ω) (m (offset T (z n) ω)) (y n) - g (offset T (z n) ω)) ∂near T (z n) B)
      (∫ v, max (a (P.ζ v) * response v (order P.J v) (Γ.up (m (P.ζ v))) A - g (P.ζ v)) 0 ∂P.μ) := fun η p => by
  have all {Q : ℕ → ℝ → Prop} (h : ∀ τ : ℕ → ℝ, ∀ᶠ n in 𝒰, Q n (τ n)) : ∀ᶠ n in 𝒰, ∀ τ, Q n τ :=
    (h fun n => Classical.epsilon (¬Q n ·)).mono fun n h τ => by_contra fun k => Classical.epsilon_spec (p := (¬Q n ·)) ⟨τ, k⟩ h
  exact .mono (all fun τ => F.sets_le t ba bg bm ca cg cm (S := fun n => u n ⁻¹' Ici (τ n)) (fun n => s n measurableSet_Ici) η p) fun n =>
    integral_mul_le ((s n).comp (measurable_offset ..)) (fun _ => i ..) (by fun_prop)

theorem respond_sub (t : Γ.Tends y A) {g : Z → ℝ} {m : Z → L.SubspaceFlag} (bg : BddReal g) (bm : BddFlags m) (cg : Continuous g)
    (cm : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) {κ : ℕ → Z → ℝ} {C : ℝ} (p : 0 < C) (b : ∀ n, BddReal (κ n)) (i : ∀ n ζ, κ n ζ ∈ Icc 0 C)
    (s : ∀ n, ∀ ζ ∉ zone Z B, κ n ζ = 0) : Below 𝒰 (fun n => T.respond (κ n) m (Z.pos (z n)) (z n) (y n) - T.total (fun ζ => κ n ζ * g ζ) (z n))
      (C * ∫ v, max (response v (order P.J v) (Γ.up (m (P.ζ v))) A - g (P.ζ v)) 0 ∂P.μ) := by
  refine ((F.weights_le t (.const 1) bg bm (.of_forall fun _ => continuousAt_const) cg cm (u := (κ · · / C)) (fun n => (b n).1.div_const _)
    fun n ζ => ⟨div_nonneg (i n ζ).1 p.le, (div_le_one p).2 (i n ζ).2⟩).mul p).mono (fun n => le_of_eq ?_) (by simp)
  have := b n
  rw [respond_eq T (s n), total_eq T (B := B) fun ζ h => by simp [s n ζ h], ← integral_const_mul,
    ← integral_sub (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop))]
  congr 1 with ω; field_simp

theorem respond_le (t : Γ.Tends y A) {κ : Z → ℝ} {m : Z → L.SubspaceFlag} (b : BddReal κ) (bm : BddFlags m) (c : ∀ᵐ ζ, ContinuousAt κ ζ)
    (cm : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (s : ∀ ζ ∉ zone Z B, κ ζ = 0) :
    Below 𝒰 (fun n => T.respond κ m (Z.pos (z n)) (z n) (y n)) (Γ.respond P κ m A) := by
  have r : BddReal fun v => κ (P.ζ v) * response v (order P.J v) (Γ.up (m (P.ζ v))) A := by fun_prop
  obtain ⟨M, l⟩ := r.bounded
  refine ((F.sets_le t b (.const (-M)) bm c continuous_const cm fun _ => .univ).add
    (.of_tendsto (F.tendsto (.const (-M)) (.of_forall fun _ => continuousAt_const)))).mono (fun n => ?_) ?_
  · rw [respond_eq T s, integral_sub (BddReal.integrable (by fun_prop)) (integrable_const _)]; simp
  · simp only [max_eq_left (sub_nonneg.2 (neg_le_of_abs_le (l _)))]
    rw [integral_sub r.integrable (integrable_const _)]; simp [Passage.respond]

end Follows
end FiniteCoverTheory.Shadows.Principle
