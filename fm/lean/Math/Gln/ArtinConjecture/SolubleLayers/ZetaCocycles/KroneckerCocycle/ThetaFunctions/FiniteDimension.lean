import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
noncomputable section
open Matrix Filter Topology Set MeasureTheory Module
open scoped Real ComplexOrder ComplexConjugate
namespace ArtinSoluble.Z.K.Th
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' H'' : Matrix J J ℂ} {θ θ' f : (J → ℂ) → ℂ} {a b z w : J → ℂ}

def hermitianFormLeftLinear (H : Matrix J J ℂ) (w : J → ℂ) : (J → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z => herm H z w, fun _ _ => herm_add_left⟩, fun _ _ => herm_smul_left _⟩

@[simp] theorem hermitianFormLeftLinear_apply : hermitianFormLeftLinear H w z = herm H z w := rfl

@[fun_prop] theorem continuous_herm {T : Type*} [TopologicalSpace T] {u v : T → J → ℂ} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun t => herm H (u t) (v t) :=
  hu.dotProduct (continuous_const.matrix_mulVec hv.star)

theorem herm_pos (h : H.PosDef) (hz : z ≠ 0) : 0 < (herm H z z).re := by
  have := h.dotProduct_mulVec_pos (star_ne_zero.2 hz)
  rw [star_star] at this
  exact (Complex.pos_iff.1 this).1

theorem analytic_shift (h : ∀ z, AnalyticAt ℂ f z) (z : J → ℂ) : AnalyticAt ℂ (shift H a f) z :=
  (((analyticAt_const.mul ((hermitianFormLeftLinear H a).analyticAt z)).add analyticAt_const).neg.cexp).mul
    ((h _).comp (analyticAt_id.add analyticAt_const))

theorem diff (h : θ ∈ theta L H) : Differentiable ℂ θ := fun z => (h.1 z).differentiableAt

theorem diff_shift (h : θ ∈ theta L H) (a : J → ℂ) : Differentiable ℂ (shift H a θ) :=
  fun z => (analytic_shift h.1 z).differentiableAt

theorem shift_eq_zero : shift H a f z = 0 ↔ f (z + a) = 0 := by simp [shift_apply]

theorem normalizedValue_eq_zero_iff : normalisedValue H f z = 0 ↔ f z = 0 := by simp [normalisedValue]

theorem norm_phase : ‖phase H a b‖ = 1 := by simp [phase, Complex.norm_exp]

theorem norm_normalisedValue_shift (h : H.IsHermitian) : ‖normalisedValue H (shift H a f) z‖ = ‖normalisedValue H f (z + a)‖ := by
  rw [normalizedValue_shift h, norm_mul, norm_phase, one_mul]

def heisenbergCommutator (H : Matrix J J ℂ) (a b : J → ℂ) : ℂ := Complex.exp (-(herm H a b).im * (2 * π * Complex.I))

theorem heisenbergCommutator_eq_exp (h : H.IsHermitian) : heisenbergCommutator H a b = Complex.exp (π * herm H b a - π * herm H a b) := by
  have := Complex.sub_conj (herm H a b); push_cast at this
  rw [heisenbergCommutator, herm_swap h a b, Complex.star_def]; congr 1; linear_combination π * this

theorem heisenbergCommutator_add_left : heisenbergCommutator H (a + b) z = heisenbergCommutator H a z * heisenbergCommutator H b z := by
  simp only [heisenbergCommutator, ← Complex.exp_add, herm_add_left, Complex.add_im]; push_cast; ring_nf

theorem heisenbergCommutator_add_right : heisenbergCommutator H z (a + b) = heisenbergCommutator H z a * heisenbergCommutator H z b := by
  simp only [heisenbergCommutator, ← Complex.exp_add, herm_add_right, Complex.add_im]; push_cast; ring_nf

theorem heisenbergCommutator_ne_zero : heisenbergCommutator H a b ≠ 0 := Complex.exp_ne_zero _

theorem norm_heisenbergCommutator : ‖heisenbergCommutator H a b‖ = 1 := by simp [heisenbergCommutator, Complex.norm_exp]

theorem heisenbergCommutator_eq_one_iff : heisenbergCommutator H a b = 1 ↔ ∃ m : ℤ, (herm H a b).im = m := by
  simp only [heisenbergCommutator, Complex.exp_eq_one_iff, mul_left_inj' Complex.two_pi_I_ne_zero, neg_eq_iff_eq_neg]
  exact ⟨fun ⟨m, e⟩ => ⟨-m, by exact_mod_cast e⟩, fun ⟨m, e⟩ => ⟨-m, by simp [e]⟩⟩

theorem shift_comm (h : H.IsHermitian) : shift H a (shift H b f) = heisenbergCommutator H a b • shift H b (shift H a f) := by
  ext z
  simp only [shift_apply, heisenbergCommutator_eq_exp h, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, herm_add_left,
    add_right_comm z a b]
  congr 2; ring

theorem shift_mem (h : H.IsHermitian) (ha : ∀ b ∈ L, ∃ m : ℤ, (herm H a b).im = m) (hθ : θ ∈ theta L H) :
    shift H a θ ∈ theta L H :=
  ⟨analytic_shift hθ.1, fun b hb => by
    have := shift_comm (a := a) (b := b) (f := θ) h
    rw [heisenbergCommutator_eq_one_iff.2 (ha b hb), one_smul, hθ.2 b hb] at this
    exact this.symm⟩

theorem cover (h : IsLat L) : ∃ R : ℝ, ∀ z, ∃ a ∈ L, ‖z + a‖ ≤ R := by
  have := h.discrete; have : IsZLattice ℝ L := ⟨h.span⟩
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  exact ⟨_, fun z => ⟨-(ZSpan.floor b z).1,
    neg_mem (((Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ).le (ZSpan.floor b z).2), ZSpan.norm_fract_le b z⟩⟩

theorem exists_max (h : IsLat L) {g : (J → ℂ) → ℝ} (hg : Continuous g) (hp : ∀ z, ∀ a ∈ L, g (z + a) = g z) :
    ∃ x, ∀ z, g z ≤ g x := by
  have := h.discrete; have : IsZLattice ℝ L := ⟨h.span⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (IsZLattice.isCompact_range_of_periodic L g hg hp).exists_isGreatest (range_nonempty _)
  exact ⟨x, fun z => hx ⟨z, rfl⟩⟩

theorem exists_max_norm_normalizedValue (h : IsPol L H) (hθ : θ ∈ theta L H) : ∃ x, ∀ z, ‖normalisedValue H θ z‖ ≤ ‖normalisedValue H θ x‖ := by
  have := (diff hθ).continuous
  refine exists_max h.lat (by unfold normalisedValue; fun_prop) fun z a ha => ?_
  rw [← norm_normalisedValue_shift h.pos.1, hθ.2 a ha]

theorem eq_exp_mul_normalizedValue (H : Matrix J J ℂ) (f : (J → ℂ) → ℂ) (z : J → ℂ) :
    f z = Complex.exp (π * herm H z z / 2) * normalisedValue H f z := by
  simp [normalisedValue, ← mul_assoc, ← Complex.exp_add]

theorem schwarz (H : Matrix J J ℂ) : ∃ ε > 0, ∀ f : (J → ℂ) → ℂ, Differentiable ℂ f → (∀ z, ‖normalisedValue H f z‖ ≤ ‖f 0‖) →
    ∀ z, ‖z‖ < ε → f z = 0 → f 0 = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1
    (isOpen_lt (f := fun z => ‖Complex.exp (π * herm H z z / 2)‖) (by fun_prop) (continuous_const (y := 2))) 0 (by simp)
  refine ⟨r / 4, by positivity, fun f hf hm z hz h0 => ?_⟩
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (c := 0) (z := z) (R₁ := r) (R₂ := 3 * ‖f 0‖) hf.differentiableOn
    (fun w hw => by
      have : ‖f w‖ ≤ 2 * ‖f 0‖ := by
        rw [eq_exp_mul_normalizedValue H f w, norm_mul]; exact mul_le_mul (le_of_lt (hb hw)) (hm w) (norm_nonneg _) zero_le_two
      rw [mem_closedBall_iff_norm]; linarith [norm_sub_le (f w) (f 0)]) (by rw [mem_ball_zero_iff]; linarith)
  rw [h0, dist_zero_left, dist_zero_right, div_mul_eq_mul_div, le_div_iff₀ hr] at this
  by_contra hn
  have := norm_pos_iff.2 hn
  nlinarith

theorem finite (h : IsPol L H) : FiniteDimensional ℂ (theta L H) := by
  obtain ⟨ε, hε, hs⟩ := schwarz H
  obtain ⟨R, hR⟩ := cover h.lat
  obtain ⟨t, -, ht, hc⟩ := (isCompact_closedBall (0 : J → ℂ) R).finite_cover_balls hε
  have := ht.to_subtype
  refine .of_injective ((LinearMap.funLeft ℂ ℂ ((↑) : t → J → ℂ)).comp (theta L H).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨θ, hθ⟩ e => ?_)
  obtain ⟨x, hx⟩ := exists_max_norm_normalizedValue h hθ
  obtain ⟨a, ha, hxa⟩ := hR x
  obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 (hc (mem_closedBall_zero_iff.2 hxa))
  have e1 : ‖shift H (x + a) θ 0‖ = ‖normalisedValue H θ x‖ := by rw [← normalizedValue_eq_shift_zero, ← norm_normalisedValue_shift h.pos.1, hθ.2 a ha]
  have := hs _ (diff_shift hθ (x + a)) (fun z => by rw [norm_normalisedValue_shift h.pos.1, e1]; exact hx _) (y - (x + a))
    (mem_ball_iff_norm'.1 hd) (by rw [shift_eq_zero, sub_add_cancel]; exact congrFun e ⟨y, hy⟩)
  ext z
  exact (normalizedValue_eq_zero_iff (H := H)).1 (norm_le_zero_iff.1 ((hx z).trans (by rw [← e1, this, norm_zero])))

theorem dense_pow (h : IsLat L) {q : ℕ} (hq : 1 < q) : Dense {x : J → ℂ | ∃ e : ℕ, q ^ e • x ∈ L} := by
  obtain ⟨R, hR⟩ := cover h
  refine fun z => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (R / ε) (Nat.one_lt_cast.2 hq)
  obtain ⟨a, ha, hb⟩ := hR ((q : ℝ) ^ e • z)
  have h0 : (0 : ℝ) < q ^ e := by positivity
  refine ⟨((q : ℝ) ^ e)⁻¹ • -a, ⟨e, ?_⟩, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_inv_smul₀ h0.ne']; exact neg_mem ha
  · rw [← inv_smul_smul₀ h0.ne' z, dist_smul₀, dist_eq_norm, sub_neg_eq_add, norm_inv, Real.norm_of_nonneg h0.le,
      inv_mul_lt_iff₀ h0]
    exact hb.trans_lt ((div_lt_iff₀ hε).1 he)

theorem dual_points {W D : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (l : D → Dual ℂ W)
    (hl : ∀ v, (∀ x, l x v = 0) → v = 0) :
    ∃ (x : Fin (finrank ℂ W) → D) (b : Basis (Fin (finrank ℂ W)) ℂ W), ∀ v i, b.repr v i = l (x i) v := by
  have hs : Submodule.span ℂ (range l) = ⊤ := Submodule.span_eq_top_of_ne_zero fun v hv => by
    obtain ⟨x, hx⟩ := not_forall.1 (mt (hl v) hv); exact ⟨_, ⟨x, rfl⟩, hx⟩
  let c₀ := Basis.ofSpan hs.ge
  let c := c₀.reindex (c₀.indexEquiv (finBasis ℂ W).dualBasis)
  have : ∀ i, c i ∈ range l := fun i => Basis.ofSpan_subset hs.ge ⟨_, (Basis.reindex_apply _ _ _).symm⟩
  choose x hx using this
  exact ⟨x, c.dualBasis.map (evalEquiv ℂ W).symm, fun v i => by simp [hx]⟩

theorem tensor (h : IsPol L H) {D : Set (J → ℂ)} (hD : Dense D) :
    ∃ (x : Fin (finrank ℂ (theta L H)) → J → ℂ) (b : _ → (J → ℂ) → ℂ), (∀ i, x i ∈ D ∧ b i ∈ theta L H) ∧
      (∀ i j, normalisedValue H (b i) (x j) = if i = j then 1 else 0) ∧ ∀ θ ∈ theta L H, θ = ∑ i, normalisedValue H θ (x i) • b i := by
  have := finite h
  obtain ⟨x, b, hb⟩ := dual_points (W := theta L H)
    (fun x : D => ⟨⟨fun θ => normalisedValue H θ.1 x.1, fun _ _ => normalizedValue_add_apply⟩, fun c _ => normalisedValue_smul c⟩)
    fun θ e => Subtype.ext ((diff θ.2).continuous.ext_on hD continuous_const fun x hx => normalizedValue_eq_zero_iff.1 (e ⟨x, hx⟩))
  refine ⟨fun i => x i, fun i => b i, fun i => ⟨(x i).2, (b i).2⟩,
    fun i j => (hb (b i) j).symm.trans (b.repr_self_apply i j), fun θ hθ => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨θ, hθ⟩)
  simp only [hb, Submodule.coe_sum] at this
  exact this.symm

end ArtinSoluble.Z.K.Th
