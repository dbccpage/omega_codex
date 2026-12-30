import Gln.GaussianModel.AllRanks.ThetaLift.UnipotentRadical
import Mathlib.Probability.IdentDistrib
import Mathlib.GroupTheory.Complement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal
variable {n : ℕ} {E X : Type} [Field E] [NumberField E] [Countable X]

theorem tsum_mean {V : Submodule E (Fin n → E)} {r : GL (Fin n) E → Box n E → GA n E} (a : ∀ γ, IsMean V (r γ))
    (e : ∀ γ δ, global δ ∈ radical V → r (γ * δ) = r γ) {b : GA n E → ℝ≥0∞} (m : Measurable b) :
    ∑' γ, ∫⁻ x, b (global γ * r γ x) ∂box n E = ∫⁻ x, ∑' γ, b (global γ * r 1 x) ∂box n E := by
  let Δ := (radical V).comap global
  obtain ⟨S, c, -⟩ := Δ.exists_isComplement_left 1
  have split (f : GL (Fin n) E → ℝ≥0∞) : ∑' γ, f γ = ∑' (s : S) (δ : Δ), f (s.1 * δ.1) := ((Equiv.ofBijective _ c).tsum_eq f).symm.trans ENNReal.tsum_prod'
  have meas (γ δ) : AEMeasurable (fun x => b (global γ * r δ x)) (box n E) := (m.comp ((a δ).1.measurable.const_mul _)).aemeasurable
  rw [lintegral_tsum fun _ => meas _ _, split, split]
  refine tsum_congr fun s => ?_
  simp only [fun δ : Δ => e s δ δ.2]
  rw [← lintegral_tsum fun _ => meas _ _, ← lintegral_tsum fun _ => meas _ _]
  refine (a s).lintegral_eq (a 1) (w := fun g => ∑' δ : Δ, b (global (s.1 * δ.1) * g)) (.tsum fun _ => m.comp (measurable_const_mul _)) fun γ h g => ?_
  refine .trans (tsum_congr fun δ => ?_) ((Equiv.mulRight (⟨γ, h⟩ : Δ)).tsum_eq _)
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, map_mul, mul_assoc]

theorem tsum_region (g : GA n E) : ∑' γ, (region n E).indicator (1 : GA n E → ℝ≥0∞) (global γ * g) = 1 := by
  obtain ⟨γ, m, u⟩ := existsUnique_region g
  rw [tsum_eq_single γ fun δ h => Set.indicator_of_notMem (mt (u δ) h) _]; exact Set.indicator_of_mem m _

variable {V : X → Submodule E (Fin n → E)} {e : GL (Fin n) E → X ≃ X} (mem : ∀ γ i v, v ∈ V (e γ i) ↔ v ᵥ* γ.1 ∈ V i)
include mem

omit [Countable X] in
theorem tsum_lintegral_mean {P : Submodule E (Fin n → E) → Box n E → GA n E} (mean : ∀ W, IsMean W (P W)) {K : X → GA n E → ℝ≥0∞} (meas : ∀ i, Measurable (K i))
    (left : ∀ γ i g, K (e γ i) (global γ * g) = K i g) : ∑' i, ∫⁻ p, K i ((P (V i) p.2)⁻¹ * p.1) ∂(vol n E).prod (box n E) = ∑' i, ∫⁻ g, K i g ∂vol n E := by
  let b := (region n E).indicator (1 : GA n E → ℝ≥0∞)
  have mb : Measurable b := measurable_one.indicator measurableSet_region
  let B (W g) := ∫⁻ x, b (P W x * g) ∂box n E
  have mp (W) : Measurable fun p : GA n E × Box n E => b (P W p.2 * p.1) := mb.comp (((mean W).1.measurable.comp measurable_snd).mul measurable_fst)
  have mB (W γ) : Measurable fun g => B W (global γ * g) := (mp W).lintegral_prod_right'.comp (measurable_const_mul _)
  have one (i g) : ∑' γ, B (V (e γ i)) (global γ * g) = 1 := by
    have a (γ) := (mean (V (e γ i))).conj (mem γ i)
    have := tsum_mean a (fun γ δ h => funext fun x => by
      have fixes {δ} (h : global δ ∈ radical (V i)) {v} (m : v ∈ V i) : v ᵥ* δ.1 ∈ V i := by
        convert m using 1
        exact funext fun j => (AdeleRing.algebraMap_injective (𝓞 E) E) (congrFun ((rat_vecMul ..).trans (h.1 v m)) j)
      have : V (e (γ * δ) i) = V (e γ i) := Submodule.ext fun v => by
        rw [mem, mem, Units.val_mul, ← vecMul_vecMul]
        refine ⟨fun m => ?_, fixes h⟩
        have := fixes (δ := δ⁻¹) (by rw [map_inv]; exact inv_mem h) m
        rwa [vecMul_vecMul, Units.mul_inv, vecMul_one] at this
      rw [this, map_mul, ← inv_mul_eq_iff_eq_mul.2 ((a γ).comm ((a γ).mem x) h)]; group) (b := fun u => b (u * g)) (mb.comp (measurable_mul_const g))
    simpa only [mul_assoc, mul_inv_cancel_left, b, tsum_region, lintegral_one, measure_univ] using this
  have step (i) : ∫⁻ p, K i ((P (V i) p.2)⁻¹ * p.1) ∂(vol n E).prod (box n E) = ∑' γ, ∫⁻ g, B (V i) (global γ * g) * K i (global γ * g) ∂vol n E := by
    have this (g) : B (V i) g * K i g = ∫⁻ x, b (P (V i) x * g) * K i g ∂box n E := (lintegral_mul_const _ ((mp _).comp measurable_prodMk_left)).symm
    rw [tsum_lintegral_vol fun g => B (V i) g * K i g, lintegral_congr this, lintegral_lintegral_swap ((mp _).mul ((meas i).comp measurable_fst)).aemeasurable,
      lintegral_prod_symm' _ (by exact (meas i).comp (((mean (V i)).1.inv.measurable.comp measurable_snd).mul measurable_fst))]
    refine lintegral_congr fun x => ?_
    rw [vol, ← lintegral_indicator measurableSet_region, ← lintegral_mul_left_eq_self _ (P (V i) x)]
    exact lintegral_congr fun g => by by_cases h : P (V i) x * g ∈ region n E <;> simp [b, h]
  rw [tsum_congr step, ENNReal.tsum_comm, tsum_congr fun γ => ((e γ).tsum_eq _).symm, ENNReal.tsum_comm]
  refine tsum_congr fun i => ?_
  simp only [left]
  rw [← lintegral_tsum fun γ => ((mB _ γ).fun_mul (meas i)).aemeasurable]
  simp only [ENNReal.tsum_mul_right, one, one_mul]

omit mem in
theorem integral_prod_zero {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] {f : A × B → ℂ}
    (h : ∀ a, ∫ b, f (a, b) ∂ν = 0) : ∫ p, f p ∂μ.prod ν = 0 := by
  by_cases i : Integrable f (μ.prod ν)
  exacts [by simp [integral_prod _ i, h], integral_undef i]

theorem IsCusp.orthogonal {φ : GA n E → ℂ} (c : IsCusp φ) {F : X → GA n E → ℂ} (meas : ∀ i, Measurable (F i)) (left : ∀ γ i g, F (e γ i) (global γ * g) = F i g)
    (inv : ∀ i, ∀ u ∈ radical (V i), ∀ g, F i (u * g) = F i g) (zero : ∀ i g, V i = ⊥ ∨ V i = ⊤ → F i g = 0)
    (fin : ∫⁻ g, ‖φ g‖ₑ * ∑' i, ‖F i g‖ₑ ∂vol n E < ⊤) : Pairs φ (fun g => ∑' i, F i g) 0 := by
  refine ⟨integrable_tsum c.1 meas fin, ?_⟩
  choose P mean null using c.exists_mean
  let : MeasurableSpace X := ⊤
  let k (p : X × GA n E) := φ p.2 * F p.1 p.2
  let k' (p : X × GA n E × Box n E) := k (p.1, (P (V p.1) p.2.2)⁻¹ * p.2.1)
  have m : Measurable k := measurable_from_prod_countable_right fun i => c.1.mul (meas i)
  have m' : Measurable k' := measurable_from_prod_countable_right fun i =>
    (c.1.mul (meas i)).comp (((mean (V i)).1.inv.measurable.comp measurable_snd).mul measurable_fst)
  have same : ProbabilityTheory.IdentDistrib k' k (Measure.count.prod ((vol n E).prod (box n E))) (Measure.count.prod (vol n E)) :=
    ⟨m'.aemeasurable, m.aemeasurable, Measure.ext_of_lintegral _ fun w h => by
      rw [lintegral_map h m, lintegral_map h m', lintegral_prod _ (h.fun_comp m').aemeasurable, lintegral_prod _ (h.fun_comp m).aemeasurable, lintegral_count, lintegral_count]
      exact tsum_lintegral_mean mem mean (K := fun i g => w (k (i, g))) (fun i => h.comp (c.1.mul (meas i))) (by simp [k, c.left, left])⟩
  have i : Integrable k (Measure.count.prod (vol n E)) := ⟨m.aestronglyMeasurable, (lintegral_prod_symm' _ m.enorm).trans_lt (by
    simpa only [lintegral_count, k, enorm_mul, ENNReal.tsum_mul_left] using fin)⟩
  refine .trans ?_ (same.integral_eq.symm.trans (integral_prod_zero fun i => integral_prod_zero fun g => ?_))
  · rw [integral_prod_symm _ i]
    exact integral_congr_ae (i.prod_left_ae.mono fun g h => by simp [integral_countable h, k, tsum_mul_left])
  · simp only [k', k, inv i _ (inv_mem ((mean _).mem _)), integral_mul_const]
    by_cases! h : V i = ⊥ ∨ V i = ⊤
    exacts [by rw [zero i g h, mul_zero], by rw [null _ h.1 h.2, zero_mul]]

end Grand.Edge
