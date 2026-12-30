import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CoefficientBounds

namespace FormsAsCovers.Infinity.Thom

open Topology Filter Set Newton MeasureTheory
open scoped ContDiff MatrixGroups

variable {ι κ X E Ω : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace Ω]
  {U : Set X} {w : ι → ℝ} {n k : ℕ} {F : ι → X → E}

namespace BoundedUpToOrder

theorem reindex (h : BoundedUpToOrder U w k F) (j : κ → ι) : BoundedUpToOrder U (fun a => w (j a)) k fun a => F (j a) := by
  have b {F : ι → X → E} (h : Bdd₀ U w F) : Bdd₀ U (fun a => w (j a)) fun a => F (j a) :=
    ⟨h.isOpen, fun _ => h.smooth _, fun K c s => (h.le K c s).imp fun _ l => ⟨l.1, fun _ => l.2 _⟩⟩
  induction k generalizing F with
  | zero => exact b h
  | succ k i => exact ⟨b h.1, fun v => i (h.2 v)⟩

theorem of_local (o : IsOpen U) (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ BoundedUpToOrder V w k F) [LocallyCompactSpace X] : BoundedUpToOrder U w k F := by
  have b {F : ι → X → E} (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ Bdd₀ V w F) : Bdd₀ U w F := by
    refine ⟨o, fun i x hx => (h x hx).elim fun _ b => b.2.smooth i x b.1, fun K c s => ?_⟩
    refine c.induction_on (p := fun K => ∃ C ≥ 0, ∀ i, ∀ x ∈ K, ‖F i x‖ ≤ C * |w i|) ⟨0, by simp⟩
      (fun _ _ s => .imp fun _ l => ⟨l.1, fun i x m => l.2 i x (s m)⟩) (fun _ _ ⟨C, p, l⟩ ⟨D, q, m⟩ => ⟨C + D, by positivity, fun i x h => ?_⟩) fun x m => ?_
    · rcases h with h | h; exacts [(l i x h).trans (by gcongr; linarith), (m i x h).trans (by gcongr; linarith)]
    obtain ⟨V, m, b⟩ := h x (s m)
    obtain ⟨L, a, s, c⟩ := local_compact_nhds (b.isOpen.mem_nhds m)
    exact ⟨L, nhdsWithin_le_nhds a, b.le L c s⟩
  induction k generalizing F with
  | zero => exact b h
  | succ k i => exact ⟨b fun x m => (h x m).imp fun _ a => ⟨a.1, a.2.1⟩, fun v => i fun x m => (h x m).imp fun _ a => ⟨a.1, a.2.2 v⟩⟩

theorem times {c : X → ℂ} (h : BoundedUpToOrder U w k F) (s : ∀ x ∈ U, ContDiffAt ℝ ∞ c x) : BoundedUpToOrder U w k fun i x => c x • F i x :=
  bilin (.lsmul ℝ ℂ) (Bdd.const h.base.isOpen s k) h

theorem clm {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (h : BoundedUpToOrder U w k F) (L : E →L[ℂ] E') : BoundedUpToOrder U w k fun i x => L (F i x) :=
  bilin (.id ℝ _) (Bdd.const (f := fun _ => L.restrictScalars ℝ) h.base.isOpen (fun _ _ => contDiffAt_const) k) h

variable [FiniteDimensional ℝ X] [CompleteSpace E]

theorem kernels (K : ι → Kernel n Ω) (b : ∀ i, ∫ a, ‖(K i).φ a‖ ∂(K i).μ ≤ 1) {F : ι → X × Flat n → E}
    (f : ∀ i (z : X × Flat n), z.1 ∈ U → ContDiffAt ℝ ∞ (F i) z) (h : BoundedUpToOrder U (fun a : ι × Ω => w a.1) k fun a x => F a.1 (x, (K a.1).pos a.2)) :
    BoundedUpToOrder U w k fun i x => ∫ a, (K i).φ a • F i (x, (K i).pos a) ∂(K i).μ := by
  have o := h.base.isOpen
  have z {F : ι → X × Flat n → E} (f : ∀ i (z : X × Flat n), z.1 ∈ U → ContDiffAt ℝ ∞ (F i) z)
      (h : Bdd₀ U (fun a : ι × Ω => w a.1) fun a x => F a.1 (x, (K a.1).pos a.2)) :
      Bdd₀ U w fun i x => ∫ a, (K i).φ a • F i (x, (K i).pos a) ∂(K i).μ := by
    refine ⟨o, fun i x hx => (K i).contDiffAt_integral o (f i) hx, fun L c s => (h.le L c s).imp fun C l => ⟨l.1, fun i x hx => ?_⟩⟩
    refine (norm_integral_le_of_norm_le ((K i).integrable.norm.mul_const (C * |w i|)) (.of_forall fun a => Kernel.norm_smul_le fun _ => l.2 (i, a) x hx)).trans ?_
    rw [integral_mul_const]; exact mul_le_of_le_one_left (mul_nonneg l.1 (abs_nonneg _)) (b i)
  induction k generalizing F with
  | zero => exact z f h
  | succ k ih =>
    refine ⟨z f h.1, fun v => (ih (F := fun i z => fderiv ℝ (F i) z (v, 0)) (fun i z hz => ((f i z hz).fderiv_right (by simp)).clm_apply contDiffAt_const)
      ((h.2 v).congr fun a x hx => ?_)).congr fun i x hx => ((K i).deriv_integral o (f i) hx).2 v⟩
    have := (((f a.1 (x, (K a.1).pos a.2) hx).differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x ((K a.1).pos a.2))).fderiv
    exact (DFunLike.congr_fun this v).symm

theorem tsum {c : ℕ → ℝ} {F : ι × ℕ → X → E} (h : BoundedUpToOrder U (fun a => w a.1) k F) (s : Summable c) (b : ∀ i, Bdd U 1 fun d => F (i, d)) :
    BoundedUpToOrder U w k fun i x => ∑' d, c d • F (i, d) x := by
  have t {F : ℕ → X → E} (b : Bdd U 1 F) := (b.scale c).index (w' := fun a : Unit × ℕ => (1 : Unit → ℝ) a.1 * c a.2) Prod.snd 1 (by simp)
  have z {F : ι × ℕ → X → E} (h : Bdd₀ U (fun a => w a.1) F) (b : ∀ i, Bdd U 1 fun d => F (i, d)) : Bdd₀ U w fun i x => ∑' d, c d • F (i, d) x := by
    refine ⟨h.isOpen, fun i => ((t (b i)).tsum s).base.smooth (), fun K k u => ?_⟩
    obtain ⟨C, p, l⟩ := h.le K k u
    exact ⟨(∑' k, |c k|) * C, by positivity, fun i x hx => tsum_of_norm_bounded ((s.abs.hasSum.mul_right C).mul_right |w i|)
      fun d => by grw [norm_smul, l (i, d) x hx]; simp [mul_assoc]⟩
  induction k generalizing F with
  | zero => exact z h b
  | succ k ih => exact ⟨z h.1 b, fun v => (ih (h.2 v) fun i => (b i).der v).congr fun i x hx =>
      (((t (b i)).deriv_tsum s () hx).2 v).trans (tsum_congr fun d => by rw [fderiv_fun_const_smul ((b i).base.diff d hx)]; rfl)⟩

end BoundedUpToOrder

theorem exists_order {B : FormOperator n} (b : B ∈ diffOps n) (k) : ∀ᶠ l in atTop, ∀ {ι : Type} {w} {U : ι → Forms n},
    BoundedUpToOrder (dom n) w l (fun i => U i) → BoundedUpToOrder (dom n) w k fun i => B (U i) := by
  have le (k) : ∀ᶠ l in atTop, ∀ {ι : Type} {w} {U : ι → Forms n}, BoundedUpToOrder (dom n) w l (fun i => U i) → BoundedUpToOrder (dom n) w k fun i => U i :=
    (eventually_ge_atTop k).mono fun l g _ _ _ => by induction l, g using Nat.le_induction with | base => exact id | succ _ _ i => exact (i ·.pred)
  induction b using Algebra.adjoin_induction generalizing k with
  | mem B m =>
    obtain ⟨h, rfl⟩ | ⟨A, rfl⟩ | ⟨e, X, rfl⟩ := m
    · exact (le k).mono fun _ l _ _ _ u => (l u).times h.smooth
    · exact (le k).mono fun _ l _ _ _ u => (l u).clm A
    filter_upwards [le (k + 1)] with _ l ι w U u
    have d (v) : BoundedUpToOrder (dom n) w k fun i x => wirtingerDeriv e (U i) x v :=
      ((((l u).2 v).add (((l u).2 (Complex.I • v)).clm (.lsmul ℂ ℂ (-tw e Complex.I)))).clm (.lsmul ℂ ℂ (2⁻¹ : ℂ))).congr
        fun i x _ => by simp [wirtingerDeriv, sub_eq_add_neg]
    let β := Module.finBasis ℂ (Point n)
    refine (BoundedUpToOrder.sum isOpen_dom .univ fun a _ => (d (β a)).times (c := fun x => tw e (β.coord a (X x))) fun x hx => ?_).congr fun i x hx => ?_
    · exact ((contDiff_tw e).comp ((β.coord a).toContinuousLinearMap.restrictScalars ℝ).contDiff).contDiffAt.comp x (X.smooth x hx)
    · conv_lhs => rw [wd_apply hx, ← β.sum_repr (X x), wirtinger_sum_right]
      simp [wirtinger_smul_right]
  | algebraMap c => exact (le k).mono fun _ l _ _ _ u => (l u).clm (.lsmul ℂ ℂ c)
  | add _ _ _ _ a b => exact ((a k).and (b k)).mono fun _ l _ _ _ u => (l.1 u).add (l.2 u)
  | mul _ B _ _ a b => exact (a k).exists.elim fun j p => (b j).mono fun _ l _ _ U u => p (U := fun i => B (U i)) (l u)

theorem boundedUpToOrder_right_of_finite_ops {B : FormOperator n} (b : B ∈ ops n) (k) : ∀ᶠ S in enough n, ∀ {ι : Type} {N ht} {c : ι → ℝ} {U : ι → Forms n}, IsModerate N ht →
    (∀ i, 0 ≤ c i) → (∀ B ∈ S, B ∈ under (fun i g => c i * ht g) U) →
    BoundedUpToOrder (dom n) (fun a : ι × SL(n, ℂ) => c a.1 * ht fun i j => a.2 i j) k fun a x => B (right a.2 (U a.1)) x ∅ := by
  have z {B : FormOperator n} (b : B ∈ ops n) {ι : Type} {N ht} {c : ι → ℝ} {U : ι → Forms n} (m : IsModerate N ht) (p : ∀ i, 0 ≤ c i)
      (u : B ∈ under (fun i g => c i * ht g) U) :
      Bdd₀ (dom n) (fun a : ι × SL(n, ℂ) => c a.1 * ht fun i j => a.2 i j) fun a x => B (right a.2 (U a.1)) x ∅ := by
    refine ⟨isOpen_dom, fun _ x hx => contDiffAt_pi.1 (Forms.smooth _ x hx) _, fun K k s => ?_⟩
    have d := (contDiff_detAt (n := n)).continuous
    obtain ⟨M, l⟩ := k.bddAbove_image (f := size) fun x m => ContinuousAt.continuousWithinAt <| by
      have := (smooth_yAt x (s m)).continuousAt; have := norm_ne_zero_iff.2 (s m).1; have := norm_ne_zero_iff.2 (s m).2
      unfold size; fun_prop (disch := assumption)
    obtain ⟨C, C0, a⟩ := ((eventually_ge_atTop 0).and (under_eventually (fun i g => mul_nonneg (p i) (m.nonneg g)) u M)).exists
    obtain ⟨D, D0, h⟩ := m.compact (k.image continuous_fst) (by rintro _ ⟨x, m, rfl⟩; exact (s m).2)
    refine ⟨C * D, by positivity, fun ⟨i, γ⟩ x hx => ?_⟩
    rw [← Module.End.mul_apply, ← right_ops γ b, Module.End.mul_apply, right_empty]
    have := p i
    have t : ht (rightAt γ x).1 ≤ _ := h _ ⟨x, hx, rfl⟩ (fun i j => γ i j) (show γ.1.det ≠ 0 by simp)
    grw [a i _ (by simpa using s hx) (by simpa using l ⟨x, hx, rfl⟩), t, ← le_abs_self]; linarith
  induction k generalizing B with
  | zero => exact (enough_mem b).mono fun _ s _ _ _ _ _ m p u => z b m p (u _ s)
  | succ k ih =>
    filter_upwards [enough_mem b, eventually_all.2 fun a : Bool × CoordinateIndex n => ih (mul_mem (IsGen.der a.1 (axis a.2)).mem b)] with S s h ι N ht c U m p u
    refine ⟨z b m p (u _ s), fun v => ?_⟩
    let ξ : CoordinateIndex n → Coef n := Sum.elim (fun a => ∑ l, v.1 a.1 l • invEntryCoef l a.2) (Sum.elim (fun i => algebraMap ℂ _ (v.2.1 i)) fun i => ∑ l, v.2.2 l • invEntryCoef l i)
    refine (BoundedUpToOrder.sum isOpen_dom .univ fun a _ => (h a m p u).times ((ξ a.2).bar a.1).smooth).congr fun a x hx => ?_
    have t (r : Fin n → ℂ) (k) : ∑ j, (∑ l, r l * (Matrix.of x.1)⁻¹ l j) * x.1 j k = r k := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]; simp [mul_assoc, ← Finset.mul_sum, sum_inv_mul hx]
    have e : v = frameAt x (fun i j => ξ (.inl (i, j)) x, fun i => ξ (.inr (.inl i)) x, fun i => ξ (.inr (.inr i)) x) := by ext <;> simp [frameAt, ξ, t]
    dsimp only
    rw [(hasFDerivAt_pi'.1 ((Forms.smooth _).diff hx).hasFDerivAt ∅).fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_wirtinger_add]
    conv_lhs => rw [e, wirtinger_frameAt, wirtinger_frameAt true, add_comm]
    simp [Fintype.sum_prod_type, wd_apply hx, coord]

end FormsAsCovers.Infinity.Thom
