import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.PartialSums
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.TailLengths
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.PoissonFamily

namespace FormsAsCovers.Infinity.True.ResonantSeries

open Newton Thom Filter Topology
open Tail (Natural naturalDerivativeProd naturalVectorField natAt)
open scoped ContDiff Matrix

variable {n k r d : ℕ} {ι κ : Type} {u : ℝ} {w : ι → ℝ} {F : ι → Point n → ExteriorFockSpace (Idx n)} {X : ℕ → κ → Forms (k + 2)}

theorem exists_natural {K : Set (Point n)} (c : IsCompact K) (sub : K ⊆ dom n) : ∃ H ≥ 1, ∀ x ∈ K, Natural H 1 x := by
  have bound {f : Point n → ℝ} (h : ∀ x ∈ dom n, ContinuousAt f x) : ∀ᶠ H in atTop, ∀ x ∈ K, f x ≤ H :=
    let ⟨C, le⟩ := c.exists_bound_of_continuousOn fun x m => (h x (sub m)).continuousWithinAt
    (eventually_ge_atTop C).mono fun _ l x m => (le_abs_self _).trans ((le x m).trans l)
  have mat (e i j) (x) (m : x ∈ dom n) : ContinuousAt (Tail.mat e · i j) x := by
    cases e; exacts [((gC i j).smooth x m).continuousAt, ((invEntryCoef j i).smooth x m).continuousAt]
  obtain ⟨H, one, s, a⟩ := ((eventually_ge_atTop 1).and ((bound (f := size) fun x m => by
    have : ContinuousAt yAt x := funext yC_apply_eq_yAt ▸ (yC.smooth x m).continuousAt
    have : ContinuousAt detAt x := (detCoef.smooth x m).continuousAt
    have := norm_ne_zero_iff.2 m.1; have := norm_ne_zero_iff.2 m.2
    unfold size; fun_prop (disch := assumption)).and (eventually_all.2 fun a => bound (f := (‖Tail.atom a 1 ·‖)) fun x m => .norm (by
      have this (e i j) := mat e i j x m
      have inv (i j) : ContinuousAt (invEntryCoef i j) x := ((invEntryCoef i j).smooth x m).continuousAt
      cases a
      exacts [(this _ _ _).div_const _, (((this _ _ _).mul (this _ _ _)).sub ((this _ _ _).mul (this _ _ _))).div_const _,
        continuousAt_const.mul (tendsto_finsetSum _ fun _ _ => (inv _ _).mul (by fun_prop)), .div_const (by fun_prop) _, continuousAt_pi.1 continuousAt_snd.fst _])))).exists
  exact ⟨H, one, fun x m => ⟨sub m, s x m, (a · x m), by grw [← one]; simp⟩⟩

theorem boundedUpToOrder_smul {c : ι → Point n → ℂ} (b : Bdd (dom n) 1 c) (h : BoundedUpToOrder (dom n) w r F) : BoundedUpToOrder (dom n) w r fun i x => c i x • F i x := .bilin (.lsmul ℝ ℂ) (b r) h

theorem DecaysGeometrically.boundedUpToOrder₂ (h : DecaysGeometrically r u d X) : BoundedUpToOrder (dom _) (fun a : ℕ × κ => ratio u ^ a.1) r fun a => X a.1 a.2 := by
  have pos := ratio_pos (u := u)
  let Low (X : ℕ → κ → Forms (k + 2)) := ∀ L H, ∃ C, ∀ j i x, Natural H 1 x → ‖Tail.word 1 x L (X j i x)‖ ≤ C * ratio u ^ j
  replace h (D : List _) (l : D.length ≤ r) : Low fun j i => naturalDerivativeProd 1 D (X j i) := fun L H => (h D l L H).imp fun _ h j i x => by simpa using h j i 1 x
  have base {X} (h : Low X) : Bdd₀ (dom _) (fun a : ℕ × κ => ratio u ^ a.1) fun a => X a.1 a.2 := by
    refine ⟨isOpen_dom, fun _ => Forms.smooth _, fun K c sub => ?_⟩
    obtain ⟨H, one, nat⟩ := exists_natural c sub
    obtain ⟨C, pC, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun s : Finset (Idx (k + 2)) => Polar.words_of_word (I := (ℕ × κ) × K) (w := fun a => X a.1.1 a.1.2 a.2)
      (l := 1) (x := (·.2)) (b := (ratio u ^ ·.1.1)) (fun _ => by positivity)
      (fun L => (h L H).imp fun _ h a => h _ _ _ (nat _ a.2.2))
      (fun a v => (Polar.per_inverse one_ne_zero (sub a.2.2).2 v).1) s.card)).exists
    refine ⟨H ^ Fintype.card (Idx (k + 2)) * C, by positivity, fun a x m => (pi_norm_le_iff_of_nonempty _).2 fun s =>
      (words_coeff (le s (a, ⟨x, m⟩)) (one_pos.trans_le one) fun i => (pi_norm_le_iff_of_nonempty _).2 ?_).trans ?_⟩
    · have inv (i j) : ‖(Matrix.of x.1)⁻¹ i j‖ ≤ H := by simpa using ((Polar.natural_iff one_pos).1 (nat x m)).2.2.2.1.1 i j
      obtain i | i := i <;> rintro (j | j) <;>
        simp [Polar.inFrame_apply, Matrix.mulVec, dotProduct, Pi.single_apply, inv, zero_le_one.trans one]
      split <;> simp [one, zero_le_one.trans one]
    · dsimp only; grw [abs_of_pos (pow_pos pos _), mul_assoc, pow_le_pow_right₀ one s.card_le_univ]
  induction r generalizing X with
  | zero => exact base (h [] le_rfl)
  | succ r p =>
    have next (e ξ) := p (X := fun j i => wd e (naturalVectorField 1 ξ) (X j i)) fun D l => by simpa [naturalDerivativeProd] using h (D ++ [(e, ξ)]) (by simpa)
    refine ⟨base (h [] (by simp)), fun v => ?_⟩
    have := Module.Free.of_divisionRing ℝ (Point (k + 2))
    let b := Module.finBasis ℝ (Point (k + 2))
    let ξ (x : Point (k + 2)) : Point (k + 2) := (fun i c => ∑ j, invEntryCoef i j x * v.1 j c, fun i => ∑ j, invEntryCoef i j x * v.2.1 j, v.2.2)
    refine (BoundedUpToOrder.sum isOpen_dom .univ fun i _ => .bilin (.lsmul ℝ ℝ) (Bdd.const (f := fun x => b.coord i (ξ x)) isOpen_dom (fun x m =>
      (b.coord i).toContinuousLinearMap.contDiff.comp_contDiffAt x <| have this (i) (c : _ → ℂ) := ContDiffAt.sum (s := .univ) fun j _ => ((invEntryCoef i j).smooth x m).mul (contDiffAt_const (c := c j))
        .prodMk (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun _ => this i _) (.prodMk (contDiffAt_pi.2 fun i => this i _) contDiffAt_const)) r)
      ((next false (b i)).add (next true (b i)))).congr fun a x m => ?_
    have inv (c : _ → ℂ) (i) : ∑ j, x.1 i j * ∑ l, invEntryCoef j l x * c l = c i :=
      congrFun (show Matrix.of x.1 *ᵥ (Matrix.of x.1)⁻¹ *ᵥ c = c by rw [Matrix.mulVec_mulVec, Newton.mul_inv m, Matrix.one_mulVec]) i
    conv_lhs => rw [show v = natAt 1 x (ξ x) by ext <;> simp [natAt, ξ, inv, -invEntryCoef_apply], ← b.sum_repr (ξ x)]
    simp only [map_sum, LinearMap.map_smul_of_tower, map_smul]
    simp only [fderiv_eq_wirtinger_add, wd_apply m]; rfl

theorem boundedUpToOrder_fderiv_apply {v : ι → Point n → Point n} (h : BoundedUpToOrder (dom n) w (r + 1) F) (b : Bdd (dom n) 1 v) : BoundedUpToOrder (dom n) w r fun i x => fderiv ℝ (F i) x (v i x) := by
  let e := Module.finBasis ℝ (Point n)
  refine (BoundedUpToOrder.sum isOpen_dom .univ fun i _ => .bilin (.lsmul ℝ ℝ) (b.clm (e.coord i).toContinuousLinearMap r) (h.2 (e i))).congr fun i x _ => ?_
  conv_lhs => rw [← e.sum_repr (v i x)]
  simp only [map_sum, map_smul]; rfl

theorem decaysGeometrically_of_boundedUpToOrder {ρ} (h : BoundedUpToOrder (dom _) (fun a : ℕ × κ => ratio u ^ a.1) r fun a => X a.1 a.2) (supp : ∀ j i, X j i ∈ within _ ρ) (d) : DecaysGeometrically r u d X := fun D len L H => by
  obtain ⟨M, one, big⟩ := exists_ge_ge 1 (H * (1 + H * (|ρ| * (1 + H))))
  have family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → Point (k + 2) → E) (s : ∀ z : ℝ × _, (z.1 : ℂ) ≠ 0 → ContDiffAt ℝ ∞ (fun z => f z.1 z.2) z) :
      Bdd (dom _) 1 fun a : (ℕ × κ) × Set.Icc 1 M => f a.2 :=
    (Bdd.const (isOpen_Ioi.prod isOpen_dom) fun z m => s z (Complex.ofReal_ne_zero.2 (ne_of_gt m.1))).slice isOpen_dom isCompact_Icc (fun _ m => one_pos.trans_le m.1) (·.2.2)
  have real : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have der (D : List _) : ∀ q, q + D.length = r → BoundedUpToOrder (dom _) (fun a : (ℕ × κ) × Set.Icc 1 M => ratio u ^ a.1.1) q fun a => naturalDerivativeProd a.2 D (X a.1.1 a.1.2) := by
    induction D with
    | nil => rintro q rfl; exact h.reindex Prod.fst
    | cons v D p =>
      intro q e
      have this (c : ℂ) := boundedUpToOrder_fderiv_apply (p (q + 1) (by simp at e; omega)) (family (c • natAt · · v.2) fun z _ => by
        simp only [natAt, LinearMap.coe_mk, AddHom.coe_mk, div_eq_mul_inv]; fun_prop (disch := assumption))
      exact ((boundedUpToOrder_smul (family (fun _ _ => 2⁻¹) fun _ _ => contDiffAt_const) (this 1)).add
        (boundedUpToOrder_smul (family (fun _ _ => -(2⁻¹ * tw v.1 .I)) fun _ _ => contDiffAt_const) (this .I))).congr fun a x m => by
          simp only [naturalDerivativeProd, List.map_cons, List.prod_cons, Module.End.mul_apply, wd_apply m, wirtingerDeriv, one_smul, Tail.naturalVectorField_apply]; module
  have word (L : List _) : ∀ {F}, BoundedUpToOrder (dom (k + 2)) (fun a : (ℕ × κ) × Set.Icc 1 M => ratio u ^ a.1.1) 0 F →
      BoundedUpToOrder (dom _) (fun a : (ℕ × κ) × Set.Icc 1 M => ratio u ^ a.1.1) 0 fun a x => Tail.word a.2 x L (F a x) := by
    induction L with
    | nil => exact fun h => .bilin (.id ℝ _) (family (fun _ _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Idx (k + 2)) => ℂ) ∅) (fun _ _ => contDiffAt_const) 0) h
    | cons q L p =>
      refine fun h => p (.sum isOpen_dom .univ fun a _ => boundedUpToOrder_smul (family (fun l x => tw q.1 (Tail.per false l x q.2 a)) fun z _ => ?_)
        (.bilin (.id ℝ _) (family (fun _ _ => (Tail.cl false q.1 a).restrictScalars ℝ) (fun _ _ => contDiffAt_const) 0) h))
      cases a <;> simp only [Polar.per_false, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply] <;> fun_prop (disch := assumption)
  obtain ⟨C, pC, le⟩ := (word L (der D _ (Nat.sub_add_cancel len)).base).le (Metric.closedBall 0 (H * M) ∩ {x | 1 ≤ H * ‖x.2.1‖ ∧ 1 ≤ H * ‖detAt x‖})
    ((isCompact_closedBall ..).inter_right ((isClosed_le continuous_const (by fun_prop)).and (isClosed_le continuous_const (contDiff_detAt.continuous.norm.const_mul H))))
    fun x m => ⟨fun z => by norm_num [z] at m, fun z => by norm_num [z] at m⟩
  refine ⟨C * M ^ |d + (2⁻¹ - u)|, fun j i l x o nat => ?_⟩
  have := ratio_pos (u := u)
  by_cases z : naturalDerivativeProd l D (X j i) x = 0
  · rw [z, map_zero, norm_zero]; positivity
  have small := (le_self_pow₀ o two_ne_zero).trans ((nat.le_of_ne (diffOps_within (list_prod_mem (List.forall_mem_map.2 fun q _ =>
    Algebra.subset_adjoin (.inr (.inr ⟨_, _, rfl⟩)))) _ (supp j i)) z).trans big)
  obtain ⟨m, s, g, -, -, α, -⟩ := (Polar.natural_iff (one_pos.trans_le o)).1 nat
  obtain ⟨p, p', -, det, -⟩ := Polar.size_parts s
  have pH := (norm_nonneg _).trans p
  refine (le ((j, i), ⟨l, o, small⟩) x ⟨?_, (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 m.1)).1 p', (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 m.2)).1 det⟩).trans ?_
  · grw [mem_closedBall_zero_iff, ← small]
    exact max_le ((pi_norm_le_iff_of_nonempty _).2 fun i => (pi_norm_le_iff_of_nonempty _).2 (g.1 i))
      (max_le (p.trans (le_mul_of_one_le_right pH o)) ((pi_norm_le_iff_of_nonempty _).2 α))
  dsimp only
  rw [abs_of_pos (pow_pos this j), ← mul_div_assoc, le_div_iff₀ (by positivity), mul_right_comm]
  grw [Real.rpow_le_rpow_of_exponent_le o (le_abs_self _), small]

theorem boundedUpToOrder_potential {U : ι → Forms (k + 2)} {A : FormOperator (k + 2)} (e : ∀ X x, topOf X x = A X (zoom 0 x) ∅) (b : BoundedUpToOrder (dom _) w r fun i => A (U i)) :
    BoundedUpToOrder (dom _) w r fun i => Single.potential (U i) := by
  have s : BoundedUpToOrder (dom _) w r fun i => density (U i) :=
    (((BoundedUpToOrder.bilin (.id ℝ _) (Bdd.const (f := fun _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Idx (k + 2)) => ℂ) ∅) isOpen_dom (fun _ _ => contDiffAt_const) r) b).comp
      (Bdd.const (f := zoom 0) isOpen_dom (fun _ _ => ((zoom 0).restrictScalars ℝ).contDiff.contDiffAt) r) fun K c s =>
        ⟨_, c.image (zoom 0).continuous, by rintro _ ⟨x, m, rfl⟩; exact (zoom_mem ..).2 (s m), fun _ => Set.mapsTo_image _ _⟩).times
      fun x hx => (Coef.smooth _ x hx).fun_inv (topOf_ne hx)).congr fun i x _ => by rw [density_apply, e (U i)]; rfl
  exact (BoundedUpToOrder.bilin (ContinuousLinearMap.lsmul ℝ ℂ).flip (Bdd.const isOpen_dom (etaPow _ _).smooth r) s.solve).times (cut 1).smooth

theorem potential_mem_firm : Single.potential ∈ boundedPreservingSubalgebra (k + 2) := let ⟨_, a, e⟩ := exists_topOf (k + 2)
  ⟨Single.potential_fam, fun b r => boundedUpToOrder_potential e (b.op (ops_le a) r), fun _ => ⟨_, fun _ _ => cut_within zero_le_one _⟩⟩

theorem wanes_potential (q) {B : FormOperator (k + 2)} (b : B ∈ ops _) : ∀ᶠ r in atTop, ∀ {κ u d} {X : ℕ → κ → Forms (k + 2)}, DecaysGeometrically r u d X →
    ∀ e, DecaysGeometrically q u e fun j i => B (Single.potential (X j i)) := by
  obtain ⟨⟨A, a, e⟩, l, last⟩ := And.intro (exists_topOf (k + 2)) (exists_order (ops_le b) q).exists
  filter_upwards [exists_order (ops_le a) l] with r first κ u d X h
  exact decaysGeometrically_of_boundedUpToOrder (last (boundedUpToOrder_potential e (first h.boundedUpToOrder₂))) fun _ _ => diffOps_within (ops_le b) _ (cut_within zero_le_one _)

end FormsAsCovers.Infinity.True.ResonantSeries
