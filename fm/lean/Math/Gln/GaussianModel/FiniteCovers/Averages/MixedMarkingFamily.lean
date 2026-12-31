import Gln.GaussianModel.FiniteCovers.Averages.CalculusOverPlaces
import Gln.GaussianModel.FiniteCovers.Averages.Defs

noncomputable section
namespace FiniteCoverTheory.Averages
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Set
open scoped ENNReal

variable {L : Lin} [World L] {ι Ω : Type} [MeasurableSpace Ω] {s : Finset ι} {ν : Measure Ω} {κ f : ι → Ω → ℝ}

structure Tag (s : Finset ι) where
  val : ι
  mem : val ∈ s

def Tag.equiv : s ≃ Tag s := ⟨fun i => ⟨i.1, i.2⟩, fun i => ⟨i.1, i.2⟩, fun _ => rfl, fun _ => rfl⟩
instance : Fintype (Tag s) := .ofEquiv _ Tag.equiv
instance : MeasurableSpace (Tag s) := ⊤
instance : DiscreteMeasurableSpace (Tag s) := ⟨fun _ => trivial⟩

theorem Tag.sum {M : Type} [AddCommMonoid M] (f : ι → M) : ∑ i : Tag s, f i.val = ∑ i ∈ s, f i :=
  (Tag.equiv.sum_comp _).symm.trans (s.sum_coe_sort f)

theorem Tag.bddReal (h : ∀ i, BddReal (f i)) : BddReal fun x : Tag s × Ω => f x.1.val x.2 := by
  choose B b using fun i => (h i).bounded
  obtain ⟨C, c⟩ := Finite.exists_le fun i : Tag s => B i.val
  exact ⟨measurable_from_prod_countable_right fun i => (h i.val).1, C, fun x => (b ..).trans (c _)⟩

theorem Tag.bddFlags {m : ι → Ω → L.SubspaceFlag} (h : ∀ i, BddFlags (m i)) : BddFlags fun x : Tag s × Ω => m x.1.val x.2 :=
  .of_le (.choice (y := fun (i : Tag s) (x : Tag s × Ω) => m i.val x.2) (fun _ => (h _).1.comp measurable_snd) measurable_fst) (fun _ => le_rfl)
    (Tag.bddReal fun i => (h i).norm)

variable (ν s κ) in
def tagged : Measure (Tag s × Ω) := ∑ i : Tag s, (ν.withDensity fun ω => .ofReal (κ i.val ω)).map (Prod.mk i)

theorem finite_tagged (j : ∀ i, Integrable (κ i) ν) : IsFiniteMeasure (tagged s ν κ) := by
  have _ (i) := isFiniteMeasure_withDensity_ofReal (j i).2
  unfold tagged; infer_instance

variable (k : ∀ i, Measurable (κ i))
include k

theorem ae_tagged {P : Tag s × Ω → Prop} (h : ∀ i : Tag s, ∀ᵐ ω ∂ν, κ i.val ω ≠ 0 → P (i, ω)) : ∀ᵐ x ∂tagged s ν κ, P x := by
  rw [tagged, ← Measure.sum_fintype, Measure.ae_sum_iff]
  exact fun i => (measurableEmbedding_prodMk_left i).ae_map_iff.2 ((ae_withDensity_iff (k _).ennreal_ofReal).2 ((h i).mono fun ω h n => h fun e => by simp [e] at n))

variable (p : ∀ i ω, 0 ≤ κ i ω)
include p

theorem lintegral_tagged_le {B : ℝ} (l : ∀ ω, ∑ i ∈ s, κ i ω ≤ B) {f : Ω → ℝ≥0∞} (h : Measurable f) :
    ∫⁻ x, f x.2 ∂tagged s ν κ ≤ .ofReal B * ∫⁻ ω, f ω ∂ν := by
  simp only [tagged, lintegral_finsetSum_measure, (measurableEmbedding_prodMk_left _).lintegral_map,
    lintegral_withDensity_eq_lintegral_mul _ (k _).ennreal_ofReal h, Pi.mul_apply]
  rw [← lintegral_finsetSum _ (by fun_prop), ← lintegral_const_mul _ h]
  refine lintegral_mono fun ω => ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => p .., Tag.sum (κ · ω)]; grw [l]

theorem integral_tagged (j : ∀ i, Integrable (κ i) ν) (h : ∀ i, BddReal (f i)) :
    ∫ x, f x.1.val x.2 ∂tagged s ν κ = ∑ i ∈ s, ∫ ω, κ i ω * f i ω ∂ν := by
  have _ (i) := isFiniteMeasure_withDensity_ofReal (j i).2
  rw [tagged, integral_finsetSum_measure fun _ _ => (Tag.bddReal h).integrable, ← Tag.sum (s := s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(measurableEmbedding_prodMk_left i).integral_map, integral_withDensity_eq_integral_toReal_smul (k _).ennreal_ofReal (by simp)]
  simp [p]

end FiniteCoverTheory.Averages

namespace FiniteCoverTheory.Averages
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Real Set
open GaussianFoundations.Integers (PrimePlace placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

theorem thick_eq (s : ℝ) (ω : PrimePlace L) : D.thick 1 (s - log ω.1) ω = exp s * (log ω.1 / ω.1) * D.ord ω.1 ω.2 := by
  rw [PrimeDivisors.thick, exp_sub, exp_log (Integers.prime_pos _)]; ring

theorem ae_thick_pos (s : ℝ) : ∀ᵐ ω ∂weights D, RegularPlace ω.2 ∧ 0 < D.thick 1 (s - log ω.1) ω :=
  ae_weights.2 fun p => (ae_liesOver D p).mono fun v o => ⟨o.regular, thick_eq D s _ ▸ mul_pos (mul_pos (exp_pos _) (Integers.weight_pos p)) o.pos⟩

theorem budget_lintegral_div_thick_weights_le (s : ℝ) {δ : L.Place → ℝ} (n : 0 ≤ δ) (i : Integrable δ) :
    ∫⁻ ω, .ofReal (δ ω.2 / D.thick 1 (s - log ω.1) ω) ∂weights D ≤ .ofReal ((∫ v, δ v) / exp s) := by
  have z (p v) : 0 ≤ δ v / D.ord p v / exp s := div_nonneg (div_nonneg (n v) (Places.order_nonneg ..)) (exp_nonneg _)
  rw [lintegral_weights, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  grw [← sum_integral_div_ord_le D i (.of_forall n) S, Finset.sum_div]
  simp only [← integral_div]
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => integral_nonneg (z p)]
  refine Finset.sum_le_sum fun p _ => ?_
  have q := Integers.weight_pos p
  rw [ofReal_integral_eq_lintegral_ofReal ((integrable_div_ord D i p).div_const _) (.of_forall (z p)), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun v => le_of_eq ?_
  rw [← ENNReal.ofReal_mul q.le, thick_eq D s (p, v)]; congr 1
  generalize log p / p = w at q; field_simp

theorem integral_weights_single (p : Nat.Primes) {f : PrimePlace L → ℝ} (h : ∀ ω, ω.1 ≠ p → f ω = 0) :
    ∫ ω, f ω ∂weights D = log p / p * ∫ v, f (p, v) ∂placesOver D p := by
  have e : (weights D).restrict {ω | ω.1 = p} = ENNReal.ofReal (log p / p) • (placesOver D p).map (Prod.mk p) := Measure.ext fun S u => by
    rw [Measure.restrict_apply u, weights_apply, tsum_eq_single p (by simp +contextual)]
    simp [(measurableEmbedding_prodMk_left p).map_apply, preimage]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω | ω.1 = p}) h, e, integral_smul_measure, (measurableEmbedding_prodMk_left p).integral_map,
    ENNReal.toReal_ofReal (Integers.weight_pos p).le, smul_eq_mul]

variable {D} {Z : Flow} {ι : Type} (T : Frobenius D Z) (W : Loads Z ι) (t : ℝ) (z : Z) {m : ι → Z → L.SubspaceFlag} {f : ι → Z → ℝ}

theorem budget_lintegral_div_thick_tagged_le {δ : L.Place → ℝ} (k : Measurable δ) (n : 0 ≤ δ) (i : Integrable δ) :
    ∫⁻ x, .ofReal (δ x.2.2 / D.thick 1 (Z.pos z - t - log x.2.1) x.2) ∂tagged W.index (weights D) (fun i ω => W.κ i (T.θ ω * z⁻¹)) ≤
      .ofReal ((∫ v, δ v) / (exp (Z.pos z - t) / W.price)) := by
  have := lintegral_tagged_le (ν := weights D) (κ := fun i ω => W.κ i (T.θ ω * z⁻¹)) (by fun_prop) (fun _ _ => W.nonneg ..) (fun _ => W.leStrengthBoundPrice _)
    (f := fun ω : PrimePlace L => .ofReal (δ ω.2 / D.thick 1 (Z.pos z - t - log ω.1) ω)) (by fun_prop)
  grw [this, budget_lintegral_div_thick_weights_le D _ n i, ← ENNReal.ofReal_mul W.price_pos.le]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

def mixedMarkingFamily : MarkedPlaceFamily L (Tag W.index × PrimePlace L) where
  μ := tagged W.index (weights D) fun i ω => W.κ i (T.θ ω * z⁻¹)
  finite := finite_tagged fun i => T.integrable_total (W.confined i) z
  place x := x.2.2
  order x := D.thick 1 (Z.pos z - t - log x.2.1) x.2
  scale := exp (Z.pos z - t) / W.price
  pos := div_pos (exp_pos _) W.price_pos
  measurable_place := by fun_prop
  measurable_order := by fun_prop
  regular := ae_tagged (κ := fun i ω => W.κ i (T.θ ω * z⁻¹)) (by fun_prop) fun _ => (ae_thick_pos D _).mono fun _ h _ => h
  integralStrengthLeBudget := budget_lintegral_div_thick_tagged_le T W t z

theorem bddFlags_view (h : ∀ i, BddFlags (m i)) : BddFlags fun x : Tag W.index × PrimePlace L => m x.1.val (T.θ x.2 * z⁻¹) :=
  Tag.bddFlags (m := fun i ω => m i (T.θ ω * z⁻¹)) fun i => (h i).comp (by fun_prop)

theorem bddReal_view (h : ∀ i, BddReal (f i)) : BddReal fun x : Tag W.index × PrimePlace L => f x.1.val (T.θ x.2 * z⁻¹) :=
  Tag.bddReal (f := fun i ω => f i (T.θ ω * z⁻¹)) fun i => (h i).comp (by fun_prop)

theorem integral_eq_sum_integral_weights {f : ι → PrimePlace L → ℝ} (h : ∀ i, BddReal (f i)) :
    ∫ x, f x.1.val x.2 ∂(mixedMarkingFamily T W t z).μ = ∑ i ∈ W.index, ∫ ω, W.κ i (T.θ ω * z⁻¹) * f i ω ∂weights D :=
  integral_tagged (κ := fun i ω => W.κ i (T.θ ω * z⁻¹)) (by fun_prop) (fun _ _ => W.nonneg ..) (fun i => T.integrable_total (W.confined i) z) h

theorem weigh_eq (h : ∀ i, BddReal (f i)) : T.weigh W z f = ∫ x, f x.1.val (T.θ x.2 * z⁻¹) ∂(mixedMarkingFamily T W t z).μ :=
  (integral_eq_sum_integral_weights T W t z (f := fun i ω => f i (T.θ ω * z⁻¹)) fun i => (h i).comp (by fun_prop)).symm

theorem burden_eq : T.burden W z = (mixedMarkingFamily T W t z).μ.real univ := by
  simpa [Frobenius.weigh, Frobenius.burden] using weigh_eq T W t z fun _ => .const 1

theorem gain_eq (h : ∀ i, BddFlags (m i)) : T.gain W m t z = (mixedMarkingFamily T W t z).gain fun x => m x.1.val (T.θ x.2 * z⁻¹) := by
  ext y
  refine congrArg₂ (· - ·) (integral_eq_sum_integral_weights T W t z (f := fun i ω => response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) (m i (T.θ ω * z⁻¹)) y)
    fun i => by have := h i; fun_prop).symm ?_
  simp only [mixedMarkingFamily]; field_simp

theorem mixed_eq (h : ∀ i, BddFlags (m i)) : T.mixed W m t z = (mixedMarkingFamily T W t z).avg fun x => m x.1.val (T.θ x.2 * z⁻¹) := by
  unfold Frobenius.mixed MarkedPlaceFamily.avg; rw [gain_eq T W t z h]

end FiniteCoverTheory.Averages
