import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.WeightSums
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.ShortVectorCount
import Mathlib.MeasureTheory.Integral.Marginal

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
open Function
open scoped Pointwise

theorem hasSum_prod {ι A : Type} [Fintype ι] [DecidableEq ι] [Countable A] [Nonempty A] (ρ : ι → ℕ) {q : ι → (ι → A) → ℝ} (pos : ∀ i γ, 0 ≤ q i γ)
    (dep : ∀ i j γ a, i ≠ j → ρ i ≤ ρ j → q i (update γ j a) = q i γ) (one : ∀ i γ, HasSum (fun a => q i (update γ i a)) 1) :
    HasSum (fun γ => ∏ i, q i γ) 1 := by
  let : MeasurableSpace A := ⊤
  have (s : Finset ι) : lmarginal (fun _ => .count) s (fun γ => ∏ i ∈ s, .ofReal (q i γ)) = 1 := by
    induction s using Finset.induction_on_max_value ρ with
    | empty => simp; rfl
    | insert j s ne le h =>
      rw [lmarginal_insert' _ .of_discrete ne, ← h]
      refine congrArg _ (funext fun γ => ?_)
      have (a : A) := Finset.prod_congr rfl fun i (m : i ∈ s) => congrArg ENNReal.ofReal (dep i j γ a (by grind) (le i m))
      simp only [Finset.prod_insert ne, this, lintegral_count]
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => pos ..) (one j γ).summable, (one j γ).tsum_eq]; simp
  replace := congrFun (this .univ) (Classical.arbitrary _)
  simp only [lmarginal_univ, lintegral_countable', Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one, mul_one, Pi.one_apply] at this
  have s := ENNReal.hasSum_toReal (this.trans_ne ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (this.trans_ne ENNReal.one_ne_top)), this] at s
  simpa [pos] using s

theorem integral_unused {ι κ A : Type} [Fintype ι] [Fintype κ] [MeasureSpace A] [SigmaFinite (volume : Measure A)] {b : A → ℂ} (one : ∫ x, b x = 1)
    {e : κ → ι} (inj : e.Injective) (F : (κ → A) → ℂ) : ∫ x : ι → A, (∏ i, b (x i)) * F (x ∘ e) = ∫ y : κ → A, (∏ i, b (y i)) * F y := by
  classical
  let σ : κ ⊕ ↑(Set.range e)ᶜ ≃ ι := ((Equiv.ofInjective e inj).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)
  have := integral_prod_mul (μ := volume) (ν := volume) (fun y : κ → A => (∏ i, b (y i)) * F y) fun z : ↑(Set.range e)ᶜ → A => ∏ i, b (z i)
  rw [integral_fintype_prod_volume_eq_pow, one, one_pow, mul_one, ← Measure.volume_eq_prod,
    ← (volume_measurePreserving_sumPiEquivProdPi fun _ : κ ⊕ ↑(Set.range e)ᶜ => A).integral_comp',
    ← (volume_measurePreserving_piCongrLeft (fun _ => A) σ).symm.integral_comp'] at this
  refine .trans (congrArg _ (funext fun x => ?_)) this
  rw [← σ.prod_comp, Fintype.prod_sum_type, mul_right_comm]; rfl

theorem integral_uncurry {ι κ A : Type} [Fintype ι] [Fintype κ] [MeasureSpace A] [SigmaFinite (volume : Measure A)] (F : (ι × κ → A) → ℂ) :
    ∫ x : ι → κ → A, F (uncurry x) = ∫ x, F x := by
  refine MeasurePreserving.integral_comp' (f := (MeasurableEquiv.curry ι κ A).symm) ⟨MeasurableEquiv.measurable _, (Measure.pi_eq fun s _ => ?_).symm⟩ F
  rw [MeasurableEquiv.map_apply, show _ ⁻¹' _ = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) by ext; simp]
  simp [volume_pi_pi, Fintype.prod_prod_type]

variable {E : Type} [Field E] [NumberField E] {n : ℕ} {b : Adele E → ℝ} {a : E} {w w' : GA n E → ℂ}

structure IsPartition (b : Adele E → ℝ) : Prop where
  continuous : Continuous b
  compact : HasCompactSupport b
  nonneg (x) : 0 ≤ b x
  sum (x) : HasSum (fun a => b (algebraMap E _ a + x)) 1

theorem hasSum_integral_mul {ι X : Type} [Countable ι] [MeasurableSpace X] {μ : Measure X} {q : ι → X → ℝ} (m : ∀ i, Measurable (q i)) (pos : ∀ i x, 0 ≤ q i x)
    (s : ∀ x, HasSum (q · x) 1) {F : X → ℂ} (i : Integrable F μ) : HasSum (fun i => ∫ x, q i x * F x ∂μ) (∫ x, F x ∂μ) :=
  hasSum_integral_of_dominated_convergence (fun i x => q i x * ‖F x‖) (fun j => (Complex.measurable_ofReal.comp (m j)).aestronglyMeasurable.mul i.1)
    (fun j => .of_forall fun x => by simp [abs_of_nonneg (pos j x)]) (.of_forall fun x => (s x).summable.mul_right _)
    (by simpa [tsum_mul_right, fun x => (s x).tsum_eq] using i.norm) (.of_forall fun x => by simpa using (Complex.hasSum_ofReal.2 (s x)).mul_right (F x))

open Classical in
theorem IsPartition.integral (h : IsPartition b) (a : E) : ∫ x, b x * adeleClassCharacter a x = if a = 0 then 1 else 0 := by
  have i : Integrable fun x => b x * adeleClassCharacter a x :=
    ((Complex.continuous_ofReal.comp h.1).mul continuous_additiveCharacter₆).integrable_of_hasCompactSupport (h.2.comp_left Complex.ofReal_zero).mul_right
  rw [← integral_unfold i]
  simp only [AddChar.map_add_eq_mul, addChar_algebraMap_eq_one, one_mul]
  have := countable E
  rw [(hasSum_integral_mul (q := fun c x => b (algebraMap E _ c + x)) (fun c => (h.1.comp' (continuous_const_add (algebraMap E _ c))).measurable)
    (fun _ _ => h.nonneg _) h.sum (integrableOn_domain (continuous_additiveCharacter₆ (a := a)))).tsum_eq]
  simpa only [adeleClassCharacter_apply] using integral_psi a

def smoothed (b : Adele E → ℝ) (a : E) (w : GA n E → ℂ) (g : GA n E) : ℂ :=
  ∫ y : Above n → Adele E, (∏ p, b (y p) : ℝ) * (w (upper y * g) * adeleClassCharacter a (-simple y))

theorem IsPartition.compact_smoothed (h : IsPartition b) (c : HasCompactSupport w) : HasCompactSupport (smoothed b a w) :=
  .intro (((isCompact_univ_pi fun _ => h.2).image continuous_upper).inv.mul c) fun g o => integral_eq_zero_of_ae <| .of_forall fun y => by_contra fun ne =>
    o ⟨_, Set.inv_mem_inv.2 ⟨y, fun p _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul ne)) p (Finset.mem_univ p)), rfl⟩,
      _, subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul ne)), inv_mul_cancel_left _ g⟩

theorem IsPartition.sum_smoothed (h : IsPartition b) (i : IsWhittaker a w) : unipotentSum (smoothed b a w) = unipotentSum w := funext fun g => by
  have int : Integrable fun y => w (upper y * g) * adeleClassCharacter a (-simple y) := (Series.continuous_integrand i.1 g).integrable_of_hasCompactSupport
    ((i.2.comp_homeomorph (.mulRight g)).comp_isClosedEmbedding isClosedEmbedding_upper).mul_right
  have := countable E
  have s (y) : HasSum (fun γ : Above n → E => ∏ p, b (umul y (rat γ) p)) 1 := by
    have (i j : Above n) (γ a) (l : i.height ≤ j.height) := triangular_left y (rat (update γ j a)) (rat γ) i fun x p => by simp [show x ≠ j by grind]
    refine hasSum_prod Above.height (fun _ _ => h.nonneg _) (fun i j γ a ne l => congrArg b (by simpa [ne] using this i j γ a l)) fun i γ =>
      (h.sum (umul y (rat γ) i - rat γ i)).congr_fun fun a => by rw [← this i i γ a le_rfl]; simp
  have e := (hasSum_integral_mul (fun γ => (continuous_finsetProd _ fun p _ => h.1.comp' ((continuous_apply p).comp'
    (continuous_unipotentMul continuous_id' (continuous_const (y := rat γ))))).measurable) (fun _ _ => Finset.prod_nonneg fun _ _ => h.nonneg _) s int).tsum_eq
  rw [← (Involutive.toPerm uinv unipotentInv_unipotentInv₂).tsum_eq, ← integral_cell_tsum_left int] at e
  refine .trans (tsum_congr fun γ => ?_) (e.trans ?_)
  · rw [← integral_unipotentMul_right (rat γ)]
    simp only [smoothed, Involutive.coe_toPerm, rat_unipotentInv, unipotentMul_assoc, unipotentMul_unipotentInv, unipotentMul_zero, Series.waveRightInvariant, upper_unipotentMul, global_upper, mul_assoc]
  · have := i.left
    simp only [unipotentSum, global_upper] at this ⊢
    simp only [Series.addChar_neg_simple_rat_mul, upper_unipotentMul, mul_assoc (RamanujanBound.Change.upper _), tsum_mul_right, this, mul_right_comm (adeleClassCharacter a _), ← AddChar.map_add_eq_mul]
    simp

theorem tsum_global_congr (c : HasCompactSupport w) (c' : HasCompactSupport w') (e : unipotentSum w = unipotentSum w') (g) :
    ∑' γ, w (global γ * g) = ∑' γ, w' (global γ * g) := by
  obtain ⟨T, h, -⟩ := (pinned n E 0).exists_isComplement_right 1
  let σ : T × pinned n E 0 ≃ _ := (Equiv.prodComm ..).trans (.ofBijective _ h)
  have hσ (x) : σ x = x.2.1 * x.1.1 := rfl
  have {w : GA n E → ℂ} (c : HasCompactSupport w) : ∑' γ, w (global γ * g) = ∑' t : T, unipotentSum w (global t.1 * g) := by
    refine (σ.tsum_eq _).symm.trans ((σ.summable_iff.2 (summable_global c g)).tsum_prod.trans ?_)
    simp [unipotentSum_eq, per, hσ, mul_assoc]
  rw [this c, this c', e]

theorem isCompact_entries {Z : Set (Adele E)} (c : IsCompact Z) (r : ℝ) : IsCompact {g : GA n E | |detPos g| ≤ r ∧ ∀ i j, g i j ∈ Z} := by
  obtain ⟨a, ne, R, -, m⟩ := exists_cube c
  obtain ⟨k, h⟩ := height_mul_small n E
  obtain ⟨C, cc, low⟩ := mahler E n r (max R (max 2 r.exp) ^ k * height (1 : GA n E))
  obtain ⟨K, ck, v⟩ := exists_vecMul (isCompact_univ_pi fun _ => c) cc.inv
  have fin : {γ : GL (Fin n) E | ∀ i, rat (γ.1 i) ∈ K}.Finite :=
    (Set.Finite.pi' fun _ => finite_rat ck).preimage (f := fun (γ : GL (Fin n) E) i => γ.1 i) fun _ _ _ _ h => Units.ext (Matrix.ext (congrFun₂ h))
  refine ((fin.image global).isCompact.mul cc).of_isClosed_subset ((isClosed_le continuous_detPos.abs continuous_const).and ?_) fun g ⟨d, z⟩ => ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => c.isClosed.preimage (Units.continuous_val.matrix_elem i j)
  obtain ⟨γ, x, mx, e⟩ := low g d <| by
    simpa using (h g a (max R (max 2 r.exp)) ne (by simp) (fun i j => cube_mono (le_max_left ..) (m _ (z i j)))
      (by grw [← le_max_right, ← le_max_right, detNorm_eq_exp, ← Real.exp_neg, ← d, ← le_abs_self]) 1).1
  refine ⟨_, ⟨γ, fun i => ?_, rfl⟩, x, mx, e.symm⟩
  have : (g * x⁻¹).1 i ∈ K := v (g.1 i) (fun j _ => z i j) _ (Set.inv_mem_inv.2 mx)
  rwa [e, mul_inv_cancel_right] at this

end FormsAsCovers.Boundary.Whittaker
