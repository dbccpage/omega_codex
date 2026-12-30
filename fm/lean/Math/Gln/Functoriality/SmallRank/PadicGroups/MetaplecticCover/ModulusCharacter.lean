import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G1
open AdelicSymplecticBasics
section count
variable {V E : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [MeasurableSpace V]
  [BorelSpace V] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
theorem count (μ : Measure V) [μ.IsMulLeftInvariant] (ν : Measure E) [ν.IsAddLeftInvariant]
    (H : Subgroup V) (hH : IsOpen (H : Set V)) (L : AddSubgroup E) (hL : IsOpen (L : Set E))
    (e : E → V) (S0 S : Set E) (h1 : ∀ X ∈ S0, ∀ Y ∈ S0, (e X)⁻¹ * e Y ∈ H ↔ -X + Y ∈ L)
    (h2 : ∀ X ∈ S0, ∀ h ∈ H, ∃ Y ∈ S0, e Y = e X * h) (hS : S ⊆ S0)
    (h3 : ∀ X ∈ S, ∀ Y, -X + Y ∈ L → Y ∈ S) :
    MeasurableSet (e '' S) ∧ μ (e '' S) * ν L = ν S * μ H := by
  have := QuotientAddGroup.discreteTopology hL
  have : Countable (E ⧸ L) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  let T := {q : E ⧸ L // q.out ∈ S}
  let A : T → Set E := fun q => (fun Y => -q.1.out + Y) ⁻¹' L
  let B : T → Set V := fun q => (fun y => (e q.1.out)⁻¹ * y) ⁻¹' H
  have ho : ∀ X : E, -X + (X : E ⧸ L).out ∈ L := fun X =>
    QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _).symm
  have ho' : ∀ X : E, -(X : E ⧸ L).out + X ∈ L := fun X =>
    QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
  have hq : ∀ q q' : T, -q.1.out + q'.1.out ∈ L → q = q' := fun q q' h => Subtype.ext (by
    have := QuotientAddGroup.eq.2 h
    rwa [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at this)
  have eA : S = ⋃ q, A q := by
    ext X
    simp only [Set.mem_iUnion]
    exact ⟨fun h => ⟨⟨X, h3 X h _ (ho X)⟩, ho' X⟩, fun ⟨q, h⟩ => h3 _ q.2 _ h⟩
  have eB : e '' S = ⋃ q, B q := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨X, h, rfl⟩
      exact ⟨⟨X, h3 X h _ (ho X)⟩, (h1 _ (hS (h3 X h _ (ho X))) _ (hS h)).2 (ho' X)⟩
    · rintro ⟨q, h⟩
      obtain ⟨Y, hY, e'⟩ := h2 _ (hS q.2) _ h
      refine ⟨Y, h3 _ q.2 _ ((h1 _ (hS q.2) _ hY).1 ?_), by simpa using e'⟩
      rw [e', inv_mul_cancel_left]; exact h
  have mA : ∀ q, MeasurableSet (A q) := fun q => (hL.preimage (by fun_prop)).measurableSet
  have mB : ∀ q, MeasurableSet (B q) := fun q => (hH.preimage (by fun_prop)).measurableSet
  have dA : Pairwise (Function.onFun Disjoint A) := fun q q' h => Set.disjoint_left.2 fun X a b =>
    h (hq _ _ (by simpa [add_assoc] using L.add_mem a (L.neg_mem b)))
  have dB : Pairwise (Function.onFun Disjoint B) := fun q q' h => Set.disjoint_left.2 fun X a b =>
    h (hq _ _ ((h1 _ (hS q.2) _ (hS q'.2)).1 (by simpa [mul_assoc] using H.mul_mem a (H.inv_mem b))))
  refine ⟨eB ▸ MeasurableSet.iUnion mB, ?_⟩
  rw [eB, measure_iUnion dB mB, eA, measure_iUnion dA mA]
  simp only [A, B, measure_preimage_mul, measure_preimage_add]
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, mul_comm]
end count
theorem isMod_of_set {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (V : Subgroup G)
    [LocallyCompactSpace V] (t : G) (h : ∀ x ∈ V, t⁻¹ * x * t ∈ V) (h' : ∀ x ∈ V, t * x * t⁻¹ ∈ V)
    (μ : Measure V) [μ.IsHaarMeasure] (B : Set V) (hB : MeasurableSet B) (h0 : μ B ≠ 0) (h1 : μ B ≠ ⊤)
    (c : ℝ≥0) (hc : μ {x | (⟨_, h x.1 x.2⟩ : V) ∈ B} = c * μ B) : IsMod V t c := by
  let φ : V ≃ₜ* V :=
    { toFun := fun x => ⟨_, h x.1 x.2⟩
      invFun := fun x => ⟨_, h' x.1 x.2⟩
      left_inv := fun x => Subtype.ext (by simp [mul_assoc])
      right_inv := fun x => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hm : Measurable φ := φ.continuous.measurable
  obtain ⟨c', -, e⟩ := haar_eq_smul (μ.map φ) μ
  have : (c' : ℝ≥0∞) = c := by
    have := congrArg (· B) e
    simp only [Measure.map_apply hm hB, Measure.smul_apply] at this
    refine (ENNReal.mul_left_inj h0 h1).1 ?_
    rw [← hc]; exact this.symm
  refine ⟨μ, inferInstance, fun s hs => ?_⟩
  have hs' : MeasurableSet {x : V | x.1 ∈ s} := measurable_subtype_coe hs
  have := congrArg (· {x : V | x.1 ∈ s}) e
  simp only [Measure.map_apply hm hs', Measure.smul_apply] at this
  rw [← ‹(c' : ℝ≥0∞) = c›]; exact this
section pat
variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
def Pat (k : Type) [Field k] (R : ι → ι → Prop) : Submodule k (Matrix ι ι k) where
  carrier := {X | ∀ a b, ¬ R a b → X a b = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hx hy a b h => by simp [hx a b h, hy a b h]
  smul_mem' := fun c _ hx a b h => by simp [hx a b h]
variable {R : ι → ι → Prop}
theorem Pat.mul (hR : ∀ a b c, R a b → R b c → R a c) {X Y : Matrix ι ι k} (hX : X ∈ Pat k R)
    (hY : Y ∈ Pat k R) : X * Y ∈ Pat k R := fun a b h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases e : R a c
  · simp [hY c b fun e' => h (hR _ _ _ e e')]
  · simp [hX a c e]
theorem Pat.div (hR : ∀ a b c, R a b → R b c → R a c) {A Y Z W : Matrix ι ι k} (hY : Y ∈ Pat k R)
    (hZ : Z ∈ Pat k R) (hW : (1 + Z) * W = 1) (e : A * (1 + Z) = Y) : A ∈ Pat k R := by
  let f : Pat k R →ₗ[k] Pat k R := ((LinearMap.mulRight k (1 + Z))).restrict fun x hx => by
    simpa [mul_add] using (Pat k R).add_mem hx (Pat.mul hR hx hZ)
  have hc : ∀ X X' : Matrix ι ι k, X * (1 + Z) = X' * (1 + Z) → X = X' := fun X X' h => by
    simpa [mul_assoc, hW] using congrArg (· * W) h
  have hi : Function.Injective f := fun x y h => Subtype.ext (hc _ _ (congrArg Subtype.val h))
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hi ⟨Y, hY⟩
  rw [hc A x (e.trans (congrArg Subtype.val hx).symm)]; exact x.2
theorem Pat.diag {X : Matrix ι ι k} (hX : X ∈ Pat k R) (d d' : ι → k) :
    diagonal d * X * diagonal d' ∈ Pat k R := fun a b h => by simp [hX a b h]
end pat
end SymplecticTransfer.G1
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G1
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
def nb (r : ℝ) (A : Matrix ι ι (Fv F v)) : Prop := ∀ i j, ‖A i j‖ ≤ r
theorem nb.ml {r : ℝ} {A B : Matrix ι ι (Fv F v)} (hr : 0 ≤ r) (hA : IsIntegralMatrix₃ v A) (h : nb r B) :
    nb r (A * B) := fun i j => by simpa using norm_mul_entry_le_nonarchimedean zero_le_one hr hA h i j
theorem nb.mr {r : ℝ} {A B : Matrix ι ι (Fv F v)} (hr : 0 ≤ r) (hA : IsIntegralMatrix₃ v A) (h : nb r B) :
    nb r (B * A) := fun i j => by simpa using norm_mul_entry_le_nonarchimedean hr zero_le_one h hA i j
theorem nb_mul_left_iff_of_integral_unit {r : ℝ} {A A' B : Matrix ι ι (Fv F v)} (hr : 0 ≤ r) (hA : IsIntegralMatrix₃ v A) (hA' : IsIntegralMatrix₃ v A')
    (e : A' * A = 1) : nb r (A * B) ↔ nb r B :=
  ⟨fun h => by simpa [← mul_assoc, e] using h.ml hr hA', nb.ml hr hA⟩
theorem nb_mul_right_iff_of_integral_unit {r : ℝ} {A A' B : Matrix ι ι (Fv F v)} (hr : 0 ≤ r) (hA : IsIntegralMatrix₃ v A) (hA' : IsIntegralMatrix₃ v A')
    (e : A * A' = 1) : nb r (B * A) ↔ nb r B :=
  ⟨fun h => by simpa [mul_assoc, e] using h.mr hr hA', nb.mr hr hA⟩
theorem exists_integral_inv_one_add {Z : Matrix ι ι (Fv F v)} (h : nb (qv v)⁻¹ Z) :
    ∃ W, IsIntegralMatrix₃ v W ∧ IsIntegralMatrix₃ v (1 + Z) ∧ W * (1 + Z) = 1 ∧ (1 + Z) * W = 1 := by
  obtain ⟨k, hk, e⟩ := Cong.exists_gl (m := 1) one_pos (g := 1 + Z) fun i j => by simpa using h i j
  exact ⟨(k⁻¹).val, hk.2.integralMatrix_of_congruent, e ▸ hk.1.integralMatrix_of_congruent, by rw [← e]; simp, by rw [← e]; simp⟩
theorem exists_m0 (v : Pl F) : ∃ m : ℕ, 0 < m ∧ ‖(2⁻¹ : Fv F v)‖ * (qv v)⁻¹ ^ m ≤ (qv v)⁻¹ := by
  have h : 0 < ‖(2⁻¹ : Fv F v)‖ := by simp
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h) (inv_residueCard_lt_one₂ v)
  refine ⟨m + 1, m.succ_pos, ?_⟩
  rw [pow_succ, ← mul_assoc]
  refine mul_le_of_le_one_left (inv_residueCard_pos₂ v).le ?_
  rw [mul_comm, ← le_div_iff₀ h, one_div]; exact hm.le
def oneSubHalfMatrix (Y : Matrix ι ι (Fv F v)) : Matrix ι ι (Fv F v) := 1 + -((2⁻¹ : Fv F v) • Y)
def cQ (Y : Matrix ι ι (Fv F v)) : Matrix ι ι (Fv F v) := 1 + (2⁻¹ : Fv F v) • Y
theorem half (Y : Matrix ι ι (Fv F v)) : (2⁻¹ : Fv F v) • Y + (2⁻¹ : Fv F v) • Y = Y := by
  rw [← add_smul]; norm_num
theorem cQP (X Y : Matrix ι ι (Fv F v)) : cQ Y * oneSubHalfMatrix X - oneSubHalfMatrix Y * cQ X = Y - X := by
  have := half X; have := half Y
  simp only [oneSubHalfMatrix, cQ]
  generalize (2⁻¹ : Fv F v) • X = x at *; generalize (2⁻¹ : Fv F v) • Y = y at *
  subst_vars; noncomm_ring
theorem nb.half {m : ℕ} (hm : ‖(2⁻¹ : Fv F v)‖ * (qv v)⁻¹ ^ m ≤ (qv v)⁻¹) {Y : Matrix ι ι (Fv F v)}
    (h : nb ((qv v)⁻¹ ^ m) Y) : nb (qv v)⁻¹ ((2⁻¹ : Fv F v) • Y) := fun i j => by
  rw [Matrix.smul_apply, norm_smul]
  exact (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)).trans hm
theorem nb.neg {r : ℝ} {Y : Matrix ι ι (Fv F v)} (h : nb r Y) : nb r (-Y) := fun i j => by
  simpa using h i j
theorem cayleyTransform_isometry_near_zero {m : ℕ} (hm : ‖(2⁻¹ : Fv F v)‖ * (qv v)⁻¹ ^ m ≤ (qv v)⁻¹) {X Y g g' : Matrix ι ι (Fv F v)}
    (hX : nb ((qv v)⁻¹ ^ m) X) (hY : nb ((qv v)⁻¹ ^ m) Y) (e : g * oneSubHalfMatrix X = cQ X) (e' : g' * oneSubHalfMatrix Y = cQ Y)
    {r : ℝ} (hr : 0 ≤ r) : nb r (g' - g) ↔ nb r (Y - X) := by
  obtain ⟨W, a1, a2, a3, a4⟩ := exists_integral_inv_one_add (hX.half hm).neg
  obtain ⟨W', b1, b2, b3, b4⟩ := exists_integral_inv_one_add (hY.half hm).neg
  have c : oneSubHalfMatrix Y * g' = cQ Y := by
    have h0 : cQ Y * oneSubHalfMatrix Y = oneSubHalfMatrix Y * cQ Y := sub_eq_zero.1 (by rw [cQP, sub_self])
    have h1 : oneSubHalfMatrix Y * g' * oneSubHalfMatrix Y = cQ Y * oneSubHalfMatrix Y := by rw [mul_assoc, e', h0]
    have := congrArg (· * W') h1
    simpa [mul_assoc, oneSubHalfMatrix, b4] using this
  rw [← cQP X Y, ← e, ← c, ← mul_assoc, show oneSubHalfMatrix Y * g' * oneSubHalfMatrix X - oneSubHalfMatrix Y * g * oneSubHalfMatrix X =
    oneSubHalfMatrix Y * ((g' - g) * oneSubHalfMatrix X) by noncomm_ring]
  exact ((nb_mul_left_iff_of_integral_unit hr b2 b1 b3).trans (nb_mul_right_iff_of_integral_unit hr a2 a1 a4)).symm
theorem cayleyTransform_sub_one_mul {X g : Matrix ι ι (Fv F v)} (e : g * oneSubHalfMatrix X = cQ X) : (g - 1) * oneSubHalfMatrix X = X := by
  rw [sub_mul, e, one_mul, cQ, oneSubHalfMatrix]
  conv_rhs => rw [← half X]
  abel
theorem exists_cayleyTransform_preimage_supported {m : ℕ} (hm : ‖(2⁻¹ : Fv F v)‖ * (qv v)⁻¹ ^ m ≤ (qv v)⁻¹) {g : Matrix ι ι (Fv F v)}
    (hg : nb ((qv v)⁻¹ ^ m) (g - 1)) {R : ι → ι → Prop} (hR : ∀ a b c, R a b → R b c → R a c)
    (hp : g - 1 ∈ Pat _ R) : ∃ Y ∈ Pat _ R, nb ((qv v)⁻¹ ^ m) Y ∧ g * oneSubHalfMatrix Y = cQ Y := by
  obtain ⟨W, a1, a2, a3, a4⟩ := exists_integral_inv_one_add (hg.half hm)
  have e : (g - 1) * W * (1 + (2⁻¹ : Fv F v) • (g - 1)) = g - 1 := by rw [mul_assoc, a3, mul_one]
  refine ⟨(g - 1) * W, Pat.div hR hp ((Pat _ R).smul_mem _ hp) a4 e,
    hg.mr (pow_pos (inv_residueCard_pos₂ v) _).le a1, ?_⟩
  have hu := half (g - 1)
  have e1 : oneSubHalfMatrix ((g - 1) * W) = W := by
    rw [oneSubHalfMatrix, ← smul_mul_assoc]
    nth_rewrite 1 [← a4]
    rw [add_mul, one_mul, add_neg_cancel_right]
  have e2 : cQ ((g - 1) * W) = g * W := by
    rw [cQ, ← smul_mul_assoc]
    nth_rewrite 1 [← a4]
    rw [← add_mul, add_assoc, hu, add_sub_cancel]
  rw [e1, e2]
theorem box_vol {I : Type} [Fintype I] (ρ : I → ℕ) : Measure.pi (fun _ : I => localFieldHaar v)
    {x | ∀ i, ‖x i‖ ≤ (qv v)⁻¹ ^ ρ i} = ENNReal.ofReal (qv v ^ ∑ i, -(ρ i : ℤ)) := by
  rw [← pi_box]; simp
theorem isMod_chart {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (V : Subgroup G)
    [LocallyCompactSpace V] (φ : G →* Matrix ι ι (Fv F v)) (hφ : Function.Injective φ)
    (cφ : Continuous φ) (hK : ∀ m, 0 < m → IsCompact {x : V | Cong v m (φ x.1)})
    (hi : ∀ g, Cong v 1 (φ g) → IsIntegralMatrix₃ v (φ g⁻¹))
    {R : ι → ι → Prop} (hR : ∀ a b c, R a b → R b c → R a c) (hV : ∀ g, g ∈ V ↔ φ g - 1 ∈ Pat _ R)
    {I : Type} [Fintype I] (j : (I → Fv F v) →+ Matrix ι ι (Fv F v)) (jp : ∀ X, j X ∈ Pat _ R)
    (hj : ∀ r X, 0 ≤ r → (nb r (j X) ↔ ∀ i, ‖X i‖ ≤ r))
    (ha : ∀ X W, W * oneSubHalfMatrix (j X) = 1 → oneSubHalfMatrix (j X) * W = 1 → ∃ g, φ g = cQ (j X) * W)
    (hb : ∀ g, ∀ Y ∈ Pat _ R, φ g * oneSubHalfMatrix Y = cQ Y → ∃ X, j X = Y) (t : G) (τ : ι → (Fv F v)ˣ)
    (ht : φ t = diagonal fun a => (τ a).val) (d : I → ℤ)
    (hc : ∀ X, φ t * j X = j (fun i => (unif v ^ d i).val * X i) * φ t) :
    ∃ c, IsMod V t c ∧ (c : ℝ) = qv v ^ (-∑ i, d i) := by
  obtain ⟨m0, hm0, hm⟩ := exists_m0 v
  have q0 := inv_residueCard_pos₂ v
  have qp : ∀ m : ℕ, 0 ≤ (qv v)⁻¹ ^ m := fun m => (pow_pos q0 m).le
  have qa : ∀ {a b : ℕ}, a ≤ b → (qv v)⁻¹ ^ b ≤ (qv v)⁻¹ ^ a := fun h =>
    pow_le_pow_of_le_one q0.le (inv_residueCard_lt_one₂ v).le h
  let box : (I → ℕ) → Set (I → Fv F v) := fun ρ => {x | ∀ i, ‖x i‖ ≤ (qv v)⁻¹ ^ ρ i}
  let S0 := box fun _ => m0
  have s0 : ∀ X ∈ S0, nb ((qv v)⁻¹ ^ m0) (j X) := fun X h => (hj _ _ (qp _)).2 h
  have he : ∀ X, ∃ x : V, X ∈ S0 → φ x * oneSubHalfMatrix (j X) = cQ (j X) := fun X => by
    by_cases h : X ∈ S0
    · obtain ⟨W, a1, a2, a3, a4⟩ := exists_integral_inv_one_add ((s0 X h).half hm).neg
      obtain ⟨g, hg⟩ := ha X W a3 a4
      have e : φ g * oneSubHalfMatrix (j X) = cQ (j X) := by rw [hg, mul_assoc, oneSubHalfMatrix, a3, mul_one]
      exact ⟨⟨g, (hV g).2 (Pat.div hR (jp X) (neg_mem ((Pat _ R).smul_mem _ (jp X))) a4
        (cayleyTransform_sub_one_mul e))⟩, fun _ => e⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose e he using he
  have un : ∀ X ∈ S0, ∀ x : V, φ x * oneSubHalfMatrix (j X) = cQ (j X) → e X = x := fun X h x hx => by
    have := (cayleyTransform_isometry_near_zero hm (s0 X h) (s0 X h) hx (he X h) le_rfl).2 fun a b => by simp
    exact Subtype.ext (hφ (sub_eq_zero.1 (Matrix.ext fun a b => norm_le_zero_iff.1 (this a b))))
  have ec : ∀ X ∈ S0, Cong v m0 (φ (e X)) := fun X h =>
    (cayleyTransform_isometry_near_zero hm (X := 0) (g := 1) (fun a b => by simpa using qp m0) (s0 X h) (by simp [oneSubHalfMatrix, cQ]) (he X h)
      (qp _)).2 (by simpa using s0 X h)
  have iv : ∀ g, φ g⁻¹ * φ g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have iv' : ∀ g, φ g * φ g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  let D : ℕ := ∑ i, (d i).natAbs
  have hD : ∀ i, (d i).natAbs ≤ D := fun i =>
    Finset.single_le_sum (f := fun i => (d i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let M := m0 + D + D
  let H : Subgroup V :=
    { carrier := {x | Cong v M (φ x.1)}
      one_mem' := by simpa using Cong.one M
      mul_mem' := fun a b => by simpa using Cong.mul a b
      inv_mem' := fun {x} a => Cong.inv a (hi _ (Cong.mono a (by omega))) (iv _) }
  have Ho : IsOpen (H : Set V) := (cong_clopen M).isOpen.preimage (cφ.comp continuous_subtype_val)
  let L : AddSubgroup (I → Fv F v) :=
    { carrier := box fun _ => M
      zero_mem' := fun i => by simpa using qp M
      add_mem' := fun a b i => norm_add_le_of_le_local (a i) (b i)
      neg_mem' := fun a i => by simpa using a i }
  have Lo : IsOpen (L : Set (I → Fv F v)) := by
    show IsOpen {x : I → Fv F v | ∀ i, ‖x i‖ ≤ (qv v)⁻¹ ^ M}
    rw [← vec_ball_eq (qp M)]; exact vec_ball_open (pow_pos q0 M)
  let μ : Measure V := haarAny V
  have key : ∀ ρ : I → ℕ, (∀ i, m0 ≤ ρ i) → (∀ i, ρ i ≤ M) → MeasurableSet (e '' box ρ) ∧
      μ (e '' box ρ) * ENNReal.ofReal (qv v ^ ∑ i : I, -(M : ℤ)) =
        ENNReal.ofReal (qv v ^ ∑ i, -(ρ i : ℤ)) * μ H := fun ρ r1 r2 => by
    rw [← box_vol, ← box_vol]
    refine count μ _ H Ho L Lo e S0 (box ρ) (fun X hX Y hY => ?_) (fun X hX h hh => ?_)
      (fun X h i => (h i).trans (qa (r1 i))) fun X h Y h' i => ?_
    · have : φ ((e X)⁻¹ * e Y : V) - 1 = φ (e X).1⁻¹ * (φ (e Y) - φ (e X)) := by
        rw [mul_sub, iv]; simp
      show nb _ (_ - 1) ↔ _
      rw [this, nb_mul_left_iff_of_integral_unit (qp _) (hi _ ((ec X hX).mono hm0)) (ec X hX).integralMatrix_of_congruent (iv' _),
        cayleyTransform_isometry_near_zero hm (s0 X hX) (s0 Y hY) (he X hX) (he Y hY) (qp _), ← map_sub, hj _ _ (qp _),
        neg_add_eq_sub]
      rfl
    · obtain ⟨Y, y1, y2, y3⟩ := exists_cayleyTransform_preimage_supported hm (g := φ (e X * h : V)) (by
        have := Cong.mul (ec X hX) (Cong.mono hh (show m0 ≤ M by omega))
        rw [← map_mul] at this; exact this) hR ((hV _).1 (e X * h).2)
      obtain ⟨Y, rfl⟩ := hb _ _ y1 y3
      have := (hj _ _ (qp _)).1 y2
      exact ⟨Y, this, un Y this _ y3⟩
    · simpa using norm_add_le_of_le_local (h i) ((h' i).trans (qa (r2 i)))
  have ht' : φ t⁻¹ = diagonal fun a => ((τ a)⁻¹).val := by
    have : (diagonal fun a => ((τ a)⁻¹).val) * φ t = 1 := by simp [ht]
    rw [← one_mul (φ t⁻¹), ← this, mul_assoc, iv', mul_one]
  have c1 : ∀ x ∈ V, t⁻¹ * x * t ∈ V := fun x hx => (hV _).2 (by
    have := Pat.diag ((hV x).1 hx) (fun a => ((τ a)⁻¹).val) fun a => (τ a).val
    rwa [← ht, ← ht', mul_sub, sub_mul, mul_one, iv, ← map_mul, ← map_mul] at this)
  have c2 : ∀ x ∈ V, t * x * t⁻¹ ∈ V := fun x hx => (hV _).2 (by
    have := Pat.diag ((hV x).1 hx) (fun a => (τ a).val) fun a => ((τ a)⁻¹).val
    rwa [← ht, ← ht', mul_sub, sub_mul, mul_one, iv', ← map_mul, ← map_mul] at this)
  let ρ : I → ℕ := fun i => ((m0 + D : ℕ) + d i).toNat
  have hρ : ∀ i, (ρ i : ℤ) = (m0 + D : ℕ) + d i := fun i => by have := hD i; simp only [ρ]; omega
  obtain ⟨m1, k1⟩ := key (fun _ => m0 + D) (fun _ => by omega) (fun _ => by omega)
  obtain ⟨-, k2⟩ := key ρ (fun i => by have := hD i; have := hρ i; omega)
    (fun i => by have := hD i; have := hρ i; omega)
  have op : ∀ z : ℤ, ENNReal.ofReal (qv v ^ z) ≠ 0 := fun z => by simpa using zpow_pos (residueCard_pos₃ v) z
  have H0 : μ H ≠ 0 := (Ho.measure_pos μ ⟨1, H.one_mem⟩).ne'
  have H1 : μ H ≠ ⊤ := (hK M (by omega)).measure_lt_top.ne
  have rel : ∀ (x : G) X, φ (t⁻¹ * x * t) * oneSubHalfMatrix (j X) = cQ (j X) ↔
      φ x * oneSubHalfMatrix (j fun i => (unif v ^ d i).val * X i) = cQ (j fun i => (unif v ^ d i).val * X i) := by
    intro x X
    have p1 : φ t * oneSubHalfMatrix (j X) = oneSubHalfMatrix (j fun i => (unif v ^ d i).val * X i) * φ t := by
      simp only [oneSubHalfMatrix, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, hc, mul_one, one_mul]
    have p2 : cQ (j X) = φ t⁻¹ * (cQ (j fun i => (unif v ^ d i).val * X i) * φ t) := by
      simp only [cQ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← hc, one_mul, ← mul_assoc, iv]
    rw [p2, map_mul, map_mul, mul_assoc, p1, mul_assoc, ← mul_assoc (φ x)]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg (fun y => φ t * y * φ t⁻¹) h
    simpa only [← mul_assoc, iv', one_mul, mul_assoc _ (φ t) (φ t⁻¹), mul_one] using this
  have bx : ∀ X : I → Fv F v, X ∈ box (fun _ => m0 + D) ↔
      (fun i => (unif v ^ d i).val * X i) ∈ box ρ := fun X => forall_congr' fun i => by
    rw [norm_mul, norm_unif_zpow, inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, hρ, ← _root_.zpow_neg,
      ← _root_.zpow_neg, neg_add, zpow_add₀ (residueCard_ne_zero₄ v), mul_comm, mul_le_mul_iff_left₀ (zpow_pos (residueCard_pos₃ v) _)]
  have sb : ∀ X ∈ box (fun _ => m0 + D), X ∈ S0 := fun X h i => (h i).trans (qa (Nat.le_add_right _ _))
  have sb' : ∀ X ∈ box ρ, X ∈ S0 := fun X h i =>
    (h i).trans (qa (show m0 ≤ ρ i by have := hD i; have := hρ i; omega))
  refine ⟨(qv v ^ (-∑ i, d i)).toNNReal, isMod_of_set V t c1 c2 μ _ m1 (fun h => ?_) (fun h => ?_) _ ?_,
    Real.coe_toNNReal _ (zpow_pos (residueCard_pos₃ v) _).le⟩
  · rw [h, zero_mul] at k1; exact mul_ne_zero (op _) H0 k1.symm
  · rw [h, ENNReal.top_mul (op _)] at k1; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top H1 k1.symm
  have : {x : V | (⟨_, c1 x.1 x.2⟩ : V) ∈ e '' box fun _ => m0 + D} = e '' box ρ := by
    ext x
    constructor
    · rintro ⟨X, hX, h⟩
      refine ⟨_, (bx X).1 hX, un _ (sb' _ ((bx X).1 hX)) _ ((rel x X).1 ?_)⟩
      have := he X (sb X hX); rwa [h] at this
    · rintro ⟨Y, hY, rfl⟩
      obtain ⟨X, rfl⟩ : ∃ X : I → Fv F v, Y = fun i => (unif v ^ d i).val * X i :=
        ⟨fun i => (unif v ^ d i)⁻¹.val * Y i, funext fun i => by rw [Units.mul_inv_cancel_left]⟩
      exact ⟨X, (bx X).2 hY, un _ (sb _ ((bx X).2 hY)) _ ((rel _ X).2 (he _ (sb' _ hY)))⟩
  rw [this]
  refine (ENNReal.mul_left_inj (op (∑ i : I, -(M : ℤ))) ENNReal.ofReal_ne_top).1 ?_
  rw [k2, mul_assoc, k1, ← mul_assoc]
  congr 1
  show _ = ENNReal.ofReal _ * _
  rw [← ENNReal.ofReal_mul (zpow_pos (residueCard_pos₃ v) _).le, ← zpow_add₀ (residueCard_ne_zero₄ v)]
  simp only [hρ, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_comm]
end SymplecticTransfer.G1
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G1
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem prod_q {α : Type} (s : Finset α) (f : α → ℤ) : ∏ a ∈ s, qv v ^ f a = qv v ^ ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ (residueCard_ne_zero₄ v)]
theorem prod_ite_q {α : Type} [Fintype α] (R : α → α → Prop) [DecidableRel R] (f : α → α → ℤ) :
    (∏ a, ∏ b, if R a b then qv v ^ f a b else 1) = qv v ^ ∑ a, ∑ b, if R a b then f a b else 0 := by
  rw [← prod_q]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← prod_q]
  exact Finset.prod_congr rfl fun b _ => by split_ifs <;> simp
theorem exists_modulus_radical_generalLinear (ι : Type) [Fintype ι] [DecidableEq ι] (μ : ι → ℤ) (t : GL ι (Fv F v))
    (ht : t.val = diagonal (fun a => (unif v ^ μ a).val)) : ∃ c, IsMod (unipotentRadicalGL μ (Fv F v)) t c ∧
      (c : ℝ) = ∏ a, ∏ b, if μ b < μ a then qv v ^ (-(μ a - μ b)) else 1 := by
  let R : ι → ι → Prop := fun a b => μ b < μ a
  let j : ({p : ι × ι // R p.1 p.2} → Fv F v) →+ Matrix ι ι (Fv F v) :=
    { toFun := fun X => of fun a b => if h : R a b then X ⟨(a, b), h⟩ else 0
      map_zero' := by ext a b; simp
      map_add' := fun X Y => by ext a b; by_cases h : R a b <;> simp [h] }
  have jv : ∀ X a b, j X a b = if h : R a b then X ⟨(a, b), h⟩ else 0 := fun _ _ _ => rfl
  have jp : ∀ X, j X ∈ Pat _ R := fun X a b h => by rw [jv, dif_neg h]
  have hV : ∀ g : Matrix ι ι (Fv F v), Rad μ g ↔ g - 1 ∈ Pat _ R := fun g =>
    forall₂_congr fun a b => by simp [R, sub_eq_zero]
  obtain ⟨c, h1, h2⟩ := isMod_chart (unipotentRadicalGL μ (Fv F v)) (Units.coeHom _) Units.val_injective
    Units.continuous_val (fun m hm => by
      have := (isClosed_unipotentRadicalGL μ).isClosedEmbedding_subtypeVal.isCompact_preimage (principalCongruenceSubgroupGL_compact (v := v) m)
      exact (Set.ext fun x => mem_principalCongruenceSubgroupGL_pos hm : _ = {x : unipotentRadicalGL μ (Fv F v) | Cong v m x.1.val}) ▸ this)
    (fun g h => ((mem_principalCongruenceSubgroupGL_pos one_pos).2 h).2.integralMatrix_of_congruent) (R := R) (fun a b c h h' => h'.trans h)
    (fun g => mem_unipotentRadicalGL.trans (hV _)) j jp (fun r X hr => ⟨fun h p => by
      have := h p.1.1 p.1.2; rwa [jv, dif_pos p.2] at this, fun h a b => by
      rw [jv]; split_ifs; exacts [h _, by simpa using hr]⟩)
    (fun X W h _ => ⟨GeneralLinearGroup.mkOfDetNeZero (cQ (j X) * W) (by
      have : (cQ (j X)).det = 1 := Rad.det ((hV _).2 (by
        rw [cQ, add_sub_cancel_left]; exact (Pat _ R).smul_mem _ (jp X)))
      rw [det_mul, this, one_mul]
      exact (isUnit_det_of_right_inverse h).ne_zero), rfl⟩)
    (fun g Y hY _ => ⟨fun p => Y p.1.1 p.1.2, by
      refine Matrix.ext fun a b => ?_; rw [jv]; split_ifs with h; exacts [rfl, (hY a b h).symm]⟩)
    t (fun a => unif v ^ μ a) ht (fun p => μ p.1.1 - μ p.1.2) (fun X => by
      refine Matrix.ext fun a b => ?_
      simp only [Units.coeHom_apply, ht, diagonal_mul, mul_diagonal, jv]
      split_ifs
      · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, sub_add_cancel]
      · simp)
  refine ⟨c, h1, ?_⟩
  rw [h2, prod_ite_q R, ← Fintype.sum_prod_type', ← Finset.sum_filter, ← Finset.sum_neg_distrib,
    Finset.sum_subtype (p := fun p : ι × ι => R p.1 p.2) _ (by simp)]
theorem sum_sym2 {α : Type} [Fintype α] [DecidableEq α] (f : Sym2 α → ℤ) :
    (∑ a, ∑ c, f s(a, c) * if c = a then 2 else 1) = 2 * ∑ e, f e := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise (s := Finset.univ)
    (g := fun p : α × α => s(p.1, p.2)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a c =>
    have : (Finset.univ.filter fun p : α × α => s(p.1, p.2) = s(a, c)) = {(a, c), (c, a)} := by
      ext ⟨x, y⟩; simp
    rw [this]
    by_cases h : a = c
    · subst h; simp [mul_comm]
    · rw [Finset.sum_pair (by simp [h])]
      simp [h, Ne.symm h, Sym2.eq_swap, two_mul]
section lie
variable {A : Type} [CommRing A]
theorem symplecticSign_swap (a : Fin n ⊕ Fin n) : sg A a.swap = -sg A a := by cases a <;> simp [sg]
theorem symplecticSign_mul_self₃ (a : Fin n ⊕ Fin n) : sg A a * sg A a = 1 := by cases a <;> simp [sg]
theorem lie_iff {Y : Mat n A} : Y * J (Fin n) A + J (Fin n) A * Yᵀ = 0 ↔
    ∀ a b, sg A b * Y a b.swap = sg A a * Y b a.swap := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun a b => ?_
  rw [← sub_eq_zero (a := sg A b * _)]
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply, sub_eq_add_neg]
end lie
theorem cayley_transform_mem_Sp {Y W : Mat n (Fv F v)} (h : Y * J (Fin n) _ + J (Fin n) _ * Yᵀ = 0) (a : W * oneSubHalfMatrix Y = 1)
    (a' : oneSubHalfMatrix Y * W = 1) : cQ Y * W ∈ Sp n (Fv F v) := by
  have h0 : cQ Y * oneSubHalfMatrix Y = oneSubHalfMatrix Y * cQ Y := sub_eq_zero.1 (by rw [cQP, sub_self])
  have h1 : cQ Y * W = W * cQ Y := by
    rw [← one_mul (cQ Y * W), ← a, mul_assoc, ← mul_assoc (oneSubHalfMatrix Y), ← h0, mul_assoc, a', mul_one]
  have h2 : cQ Y * J (Fin n) _ * (cQ Y)ᵀ = oneSubHalfMatrix Y * J (Fin n) _ * (oneSubHalfMatrix Y)ᵀ := by
    have : (2⁻¹ : Fv F v) • Y * J (Fin n) _ + J (Fin n) _ * ((2⁻¹ : Fv F v) • Y)ᵀ = 0 := by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, h, smul_zero]
    simp only [cQ, oneSubHalfMatrix, transpose_add, transpose_neg, transpose_one]
    generalize (2⁻¹ : Fv F v) • Y = y at *
    rw [← sub_eq_zero, ← add_zero 0, ← this]; noncomm_ring
  rw [SymplecticGroup.mem_iff, h1, transpose_mul, mul_assoc W, mul_assoc W, ← mul_assoc (_ * _), h2,
    mul_assoc, ← transpose_mul, a, transpose_one, mul_one, ← mul_assoc, a, one_mul]
theorem mul_J_add_J_mul_transpose_eq_zero_of_cayley {Y : Mat n (Fv F v)} (g : Sp n (Fv F v)) (e : g.val * oneSubHalfMatrix Y = cQ Y) :
    Y * J (Fin n) _ + J (Fin n) _ * Yᵀ = 0 := by
  have h : (cQ Y)ᵀ * J (Fin n) _ * cQ Y = (oneSubHalfMatrix Y)ᵀ * J (Fin n) _ * oneSubHalfMatrix Y := by
    rw [← e, transpose_mul]
    conv_rhs => rw [← SymplecticGroup.mem_iff'.1 g.2]
    simp only [mul_assoc]
  have h' : Yᵀ * J (Fin n) _ + J (Fin n) _ * Y = 0 := by
    have := half Y
    simp only [cQ, oneSubHalfMatrix, transpose_add, transpose_neg, transpose_one] at h
    generalize (2⁻¹ : Fv F v) • Y = y at *
    rw [← this, ← sub_eq_zero.2 h, transpose_add]; noncomm_ring
  have := congrArg (fun x => -(J (Fin n) (Fv F v) * x * J (Fin n) _)) h'
  simp only [mul_add, add_mul, mul_assoc, J_squared] at this
  simp only [← mul_assoc, J_squared] at this
  simpa [add_comm] using this
end SymplecticTransfer.G1
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G1
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
section sp
variable (lam l₁ l₂ : Fin n → ℤ)
def R1 (a b : Fin n ⊕ Fin n) : Prop := wtL lam b < wtL lam a ∧ wtL l₁ b ≤ wtL l₁ a ∧ wtL l₂ a = wtL l₂ b
def R2 : Sym2 (Fin n ⊕ Fin n) → Prop := Sym2.lift ⟨fun a c => R1 lam l₁ l₂ a c.swap, fun a c => by
    simp only [R1, doubledWeight_swap, eq_iff_iff]; omega⟩
theorem r2 (a b) : R2 lam l₁ l₂ s(a, b.swap) ↔ R1 lam l₁ l₂ a b := by simp [R2]
open Classical in
instance : Fintype {e // R2 lam l₁ l₂ e} := inferInstance
variable {lam l₁ l₂}
open Classical in
def PatternExtension (X : {e // R2 lam l₁ l₂ e} → Fv F v) (e : Sym2 (Fin n ⊕ Fin n)) : Fv F v :=
  if h : R2 lam l₁ l₂ e then X ⟨e, h⟩ else 0
theorem patternExtension_apply_of_mem (X : {e // R2 lam l₁ l₂ e} → Fv F v) {e} (h : R2 lam l₁ l₂ e) : PatternExtension X e = X ⟨e, h⟩ := dif_pos h
theorem SS_eq_zero_of_not_R2 (X : {e // R2 lam l₁ l₂ e} → Fv F v) {e} (h : ¬ R2 lam l₁ l₂ e) : PatternExtension X e = 0 := dif_neg h
def jj : ({e // R2 lam l₁ l₂ e} → Fv F v) →+ Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv F v) where
  toFun X := of fun a b => sg _ b * PatternExtension X s(a, b.swap)
  map_zero' := Matrix.ext fun a b => by simp [PatternExtension]
  map_add' X Y := Matrix.ext fun a b => by
    by_cases h : R2 lam l₁ l₂ s(a, b.swap) <;> simp [PatternExtension, h, mul_add]
theorem patternMatrix_apply_eq_sign_mul (X : {e // R2 lam l₁ l₂ e} → Fv F v) (a b) : jj X a b = sg _ b * PatternExtension X s(a, b.swap) := rfl
theorem jp (X : {e // R2 lam l₁ l₂ e} → Fv F v) : jj X ∈ Pat _ (R1 lam l₁ l₂) := fun a b h => by
  rw [patternMatrix_apply_eq_sign_mul, SS_eq_zero_of_not_R2 _ (mt (r2 _ _ _ a b).1 h), mul_zero]
theorem jn (X : {e // R2 lam l₁ l₂ e} → Fv F v) (a b) : ‖jj X a b‖ = ‖PatternExtension X s(a, b.swap)‖ := by
  rw [patternMatrix_apply_eq_sign_mul]; cases b <;> simp [sg]
theorem normBound_patternMatrix_iff (r : ℝ) (X : {e // R2 lam l₁ l₂ e} → Fv F v) (hr : 0 ≤ r) : nb r (jj X) ↔ ∀ i, ‖X i‖ ≤ r := by
  refine ⟨fun h ⟨e, he⟩ => ?_, fun h a b => ?_⟩
  · induction e using Sym2.ind with
    | h a c => have := h a c.swap; rwa [jn, Sum.swap_swap, patternExtension_apply_of_mem _ he] at this
  · rw [jn]
    by_cases e : R2 lam l₁ l₂ s(a, b.swap)
    · rw [patternExtension_apply_of_mem _ e]; exact h _
    · rw [SS_eq_zero_of_not_R2 _ e]; simpa using hr
theorem mem_radical_inf_parabolic_inf_levi_iff (g : Sp n (Fv F v)) : g ∈ localUnipotentRadicalSp v lam ⊓ parabolicSp v l₁ ⊓ leviSp v l₂ ↔
    g.val - 1 ∈ Pat _ (R1 lam l₁ l₂) := by
  simp only [Subgroup.mem_inf, mem_uSp, mem_parabolicSp, mem_leviSp]
  show _ ↔ ∀ a b, ¬ R1 lam l₁ l₂ a b → g.val a b - (1 : Matrix _ _ (Fv F v)) a b = 0
  have o : ∀ a b : Fin n ⊕ Fin n, a ≠ b → (1 : Matrix _ _ (Fv F v)) a b = 0 := fun a b => Matrix.one_apply_ne
  simp only [sub_eq_zero, R1, not_and_or, not_lt, not_le]
  refine ⟨fun ⟨⟨x, y⟩, z⟩ a b h => ?_, fun h => ⟨⟨fun a b e => h a b (.inl e), fun a b e => ?_⟩,
    fun a b e => ?_⟩⟩
  · rcases h with h | h | h
    exacts [x a b h, (y a b h).trans (o a b fun e => by simp [e] at h).symm,
      (z a b h).trans (o a b fun e => by simp [e] at h).symm]
  · exact (h a b (.inr (.inl e))).trans (o a b fun e' => by simp [e'] at e)
  · exact (h a b (.inr (.inr e))).trans (o a b fun e' => by simp [e'] at e)
theorem cosetChart_mem_symplecticLie (X : {e // R2 lam l₁ l₂ e} → Fv F v) : jj X * J (Fin n) _ + J (Fin n) _ * (jj X)ᵀ = 0 :=
  lie_iff.2 fun a b => by
    simp only [patternMatrix_apply_eq_sign_mul, symplecticSign_swap, Sum.swap_swap, neg_mul, mul_neg, ← mul_assoc, symplecticSign_mul_self₃]
    rw [Sym2.eq_swap]
theorem exists_lieAlgebra_param_eq {Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv F v)} (hY : Y ∈ Pat _ (R1 lam l₁ l₂))
    (h : Y * J (Fin n) _ + J (Fin n) _ * Yᵀ = 0) : ∃ X : {e // R2 lam l₁ l₂ e} → Fv F v, jj X = Y := by
  refine ⟨fun p => Sym2.lift ⟨fun a c => -(sg _ c * Y a c.swap), fun a c => by
      simp only [lie_iff.1 h a c]⟩ p.1, Matrix.ext fun a b => ?_⟩
  rw [patternMatrix_apply_eq_sign_mul]
  by_cases e : R2 lam l₁ l₂ s(a, b.swap)
  · rw [patternExtension_apply_of_mem _ e]; simp [symplecticSign_swap, ← mul_assoc, symplecticSign_mul_self₃]
  · rw [SS_eq_zero_of_not_R2 _ e, mul_zero, hY a b (mt (r2 _ _ _ a b).2 e)]
def dd (μ : Fin n → ℤ) : Sym2 (Fin n ⊕ Fin n) → ℤ :=
  Sym2.lift ⟨fun a c => wtL μ a + wtL μ c, fun a c => add_comm _ _⟩
theorem jconj (μ : Fin n → ℤ) (X : {e // R2 lam l₁ l₂ e} → Fv F v) : (mS (tμ n v μ)).val * jj X =
    jj (fun i : {e // R2 lam l₁ l₂ e} => (unif v ^ dd μ i.1).val * X i) * (mS (tμ n v μ)).val := by
  refine Matrix.ext fun a b => ?_
  rw [torusElement_val_eq_diagonal_unif_zpow, diagonal_mul, mul_diagonal, patternMatrix_apply_eq_sign_mul, patternMatrix_apply_eq_sign_mul]
  by_cases e : R2 lam l₁ l₂ s(a, b.swap)
  · have : (unif v ^ wtL μ a).val = (unif v ^ dd μ s(a, b.swap)).val * (unif v ^ wtL μ b).val := by
      rw [← Units.val_mul, ← _root_.zpow_add]; simp [dd, doubledWeight_swap]
    rw [patternExtension_apply_of_mem _ e, patternExtension_apply_of_mem _ e, this]; ring
  · rw [SS_eq_zero_of_not_R2 _ e, SS_eq_zero_of_not_R2 _ e]; simp
def spV : Sp n (Fv F v) →* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv F v) where
  toFun g := g.val
  map_one' := rfl
  map_mul' _ _ := rfl
end sp
theorem exists_modulus_unipotent_inf_parabolic (lam l₁ l₂ μ : Fin n → ℤ) :
    ∃ c, IsMod (localUnipotentRadicalSp v lam ⊓ parabolicSp v l₁ ⊓ leviSp v l₂) (mS (tμ n v μ)) c ∧
    (c : ℝ) ^ 2 = ∏ a, ∏ b, if wtL lam b < wtL lam a ∧ wtL l₁ b ≤ wtL l₁ a ∧ wtL l₂ a = wtL l₂ b then
      qv v ^ (-(wtL μ a - wtL μ b) * (if b = a.swap then 2 else 1)) else 1 := by
  have cl : IsClosed ((localUnipotentRadicalSp v lam ⊓ parabolicSp v l₁ ⊓ leviSp v l₂ : Subgroup (Sp n (Fv F v))) : Set (Sp n (Fv F v))) :=
    ((uSp_closed lam).inter (parabolicSp_closed l₁)).inter (leviSp_closed l₂)
  have := locallyCompactSpace_closed_subgroup cl
  obtain ⟨c, h1, h2⟩ := isMod_chart (localUnipotentRadicalSp v lam ⊓ parabolicSp v l₁ ⊓ leviSp v l₂) spV
    Subtype.val_injective continuous_subtype_val
    (fun m hm => cl.isClosedEmbedding_subtypeVal.isCompact_preimage (Kvc_compact (v := v) m))
    (fun g h => (mem_integralSp_iff (g := g⁻¹)).1 ((Kv n v).inv_mem ((mem_integralSp_iff (g := g)).2 h.integralMatrix_of_congruent))) (R := R1 lam l₁ l₂)
    (fun a b c h h' => ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h.2.2.trans h'.2.2⟩) mem_radical_inf_parabolic_inf_levi_iff
    jj jp normBound_patternMatrix_iff (fun X W h h' => ⟨⟨_, cayley_transform_mem_Sp (cosetChart_mem_symplecticLie X) h h'⟩, rfl⟩)
    (fun g Y hY e => exists_lieAlgebra_param_eq hY (mul_J_add_J_mul_transpose_eq_zero_of_cayley g e))
    (mS (tμ n v μ)) (fun a => unif v ^ wtL μ a) (torusElement_val_eq_diagonal_unif_zpow μ) (fun p => dd μ p.1) (jconj μ)
  refine ⟨c, h1, ?_⟩
  rw [h2, prod_ite_q fun a b => wtL lam b < wtL lam a ∧ wtL l₁ b ≤ wtL l₁ a ∧ wtL l₂ a = wtL l₂ b,
    ← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  classical
  have := sum_sym2 fun e => if R2 lam l₁ l₂ e then -dd μ e else 0
  rw [← Finset.sum_filter, Finset.sum_subtype (p := R2 lam l₁ l₂) _ (by simp), Finset.sum_neg_distrib] at this
  rw [mul_comm, Nat.cast_ofNat, ← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Equiv.sumComm (Fin n) (Fin n)).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : b.swap = a ↔ b = a.swap := ⟨fun h => by simp [← h], fun h => by simp [h]⟩
  simp only [Equiv.sumComm_apply, r2, this, dd, Sym2.lift_mk, doubledWeight_swap, ite_mul, zero_mul, sub_eq_add_neg, R1]
theorem stMod (n : ℕ) (v : Pl F) : StMod n v := ⟨exists_modulus_unipotent_inf_parabolic, exists_modulus_radical_generalLinear⟩
end SymplecticTransfer.G1
end
end
