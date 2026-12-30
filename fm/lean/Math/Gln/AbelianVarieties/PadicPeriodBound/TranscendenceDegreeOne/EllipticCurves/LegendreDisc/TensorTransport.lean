import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.SharpConditions
import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Basic
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex Matrix MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
theorem taylorSeries_const₃ {n : ℕ} (c : ℂ) : tc (fun _ : Fin n → ℂ => c) = C c := by
  ext d
  have := coeff_taylorSeries_const_mul c (fun z : Fin n → ℂ => exp (∑ k, (0 : Fin n → ℂ) k * z k)) d
  rw [coeff_taylorSeries_exp] at this
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero, mul_one] at this
  rw [this, coeff_C]
  split_ifs with h
  · simp [h]
  · obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [zero_pow hk, zero_div]), mul_zero]
theorem taylorSeries_coord {n : ℕ} (i : Fin n) : tc (fun ξ : Fin n → ℂ => ξ i) = X i := by
  have an : AnalyticAt ℂ (fun ξ : Fin n → ℂ => ξ i) 0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt 0
  ext d
  by_cases h : d = 0
  · rw [h, taylorCoeff_zero₄]; simp
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h
  obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single k 1 :=
    ⟨d - Finsupp.single k 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hk))).symm⟩
  have h1 := coeff_taylorSeries_partialDeriv an k e
  have h2 : partialDerivAt k (fun ξ : Fin n → ℂ => ξ i) = fun _ => (Pi.single k 1 : Fin n → ℂ) i := funext fun w => by
    rw [partialDerivAt, (hasFDerivAt_apply i w).fderiv]; rfl
  rw [h2, taylorSeries_const₃, coeff_C] at h1
  refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (e k)) (h1.symm.trans ?_)
  rw [coeff_X]
  by_cases e0 : e = 0
  · simp [e0, Pi.single_apply, Finsupp.single_left_inj, eq_comm]
  · rw [if_neg e0, if_neg, mul_zero]
    intro h
    have := congrArg Finsupp.degree h
    simp [Finsupp.degree_eq_zero_iff, e0] at this

theorem tensorPower_mul₃ {n r : ℕ} {S : Type} [CommRing S] (A B : Matrix (Fin n) (Fin n) S) (v : (Fin r → Fin n) → S) :
    slotwiseTensorAction (fun _ => A * B) v = slotwiseTensorAction (fun _ => A) (slotwiseTensorAction (fun _ => B) v) := by
  funext x
  simp only [slotwiseTensorAction, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul,
    Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm

namespace Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g) {p l : ℕ} [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (z : Fin n → ℂ)
def AnalyticSubring : Subring (Fn n) where
  carrier := {F | AnalyticAt ℂ (F ∘ Φ.sec z) 0}
  mul_mem' := fun a b => AnalyticAt.mul a b
  add_mem' := fun a b => AnalyticAt.add a b
  neg_mem' := fun a => AnalyticAt.neg a
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const
def serHom : Φ.AnalyticSubring z →+* MvPowerSeries (Fin n) ℂ where
  toFun F := Φ.ser z F
  map_one' := taylorSeries_const₃ 1
  map_zero' := (taylorSeries_const₃ 0).trans (map_zero _)
  map_mul' a b := taylorSeries_mul₄ a.2 b.2
  map_add' a b := MvPowerSeries.ext fun d => coeff_taylorSeries_add a.2 b.2 d
def SlowGrowthSubring : Subring (Fn n) :=
  ((exists_subring_hasPolynomialGrowthCoeff ℂ_[p] n).choose.comap ((MvPowerSeries.map io).comp (Φ.serHom z))).map (Φ.AnalyticSubring z).subtype
variable {Φ io z} {x : Fin n → ℂ_[p]}
theorem mem_admissible_iff {F} : F ∈ Φ.SlowGrowthSubring io z ↔ F ∈ Φ.AnalyticSubring z ∧ HasPolynomialGrowthCoeff ((Φ.ser z F).map io) :=
  ⟨fun ⟨a, h, e⟩ => e ▸ ⟨a.2, ((exists_subring_hasPolynomialGrowthCoeff _ _).choose_spec.1 _).1 h⟩, fun h => ⟨⟨F, h.1⟩, ((exists_subring_hasPolynomialGrowthCoeff _ _).choose_spec.1 _).2 h.2, rfl⟩⟩
theorem val_eq (F) : Φ.val io z x F = sm (fun i => x i - io (Φ.y z i)) ((Φ.ser z F).map io) := rfl
theorem ser_const (c : ℂ) : Φ.ser z (fun _ => c) = C c := taylorSeries_const₃ c
theorem val_const (c : ℂ) : Φ.val io z x (fun _ => c) = io c := by rw [val_eq, ser_const, map_C, sm_const₂]
theorem const_mem_admissible (c : ℂ) : (fun _ => c) ∈ Φ.SlowGrowthSubring io z := mem_admissible_iff.2 ⟨analyticAt_const, by
  rw [ser_const, map_C]; exact ((exists_subring_hasPolynomialGrowthCoeff _ _).choose_spec.1 _).1 ((exists_subring_hasPolynomialGrowthCoeff _ _).choose_spec.2.1 _)⟩
def valHom (h : Φ.Near io z x) : Φ.SlowGrowthSubring io z →+* ℂ_[p] where
  toFun F := Φ.val io z x F
  map_one' := (val_const 1).trans (map_one _)
  map_zero' := (val_const 0).trans (map_zero _)
  map_mul' a b := by
    rw [val_eq, val_eq, val_eq, ← sm_mul h (mem_admissible_iff.1 a.2).2 (mem_admissible_iff.1 b.2).2, ← map_mul]
    exact congrArg (fun s => sm _ (MvPowerSeries.map io s)) (taylorSeries_mul₄ (mem_admissible_iff.1 a.2).1 (mem_admissible_iff.1 b.2).1)
  map_add' a b := by
    rw [val_eq, val_eq, val_eq, ← sm_add h (mem_admissible_iff.1 a.2).2 (mem_admissible_iff.1 b.2).2, ← map_add]
    exact congrArg (fun s => sm _ (MvPowerSeries.map io s)) (MvPowerSeries.ext fun d => coeff_taylorSeries_add (mem_admissible_iff.1 a.2).1 (mem_admissible_iff.1 b.2).1 d)
theorem Fam.mem_analyticSubring_of_analyticAt (f : Φ.Fam l) (hz : z ∈ Φ.T) {F : Fn n} (h : AnalyticAt ℂ F z) : F ∈ Φ.AnalyticSubring z :=
  h.comp_of_eq (f.chart.2 z hz).1 (f.chart.2 z hz).2.1
theorem Fam.sec_mem (f : Φ.Fam l) (hz : z ∈ Φ.T) : ∀ᶠ ξ in nhds 0, Φ.sec z ξ ∈ Φ.T :=
  (f.chart.2 z hz).1.continuousAt.eventually_mem (f.dom.1.mem_nhds ((f.chart.2 z hz).2.1.symm ▸ hz))
theorem Fam.ser_congr (f : Φ.Fam l) (hz : z ∈ Φ.T) {F G : Fn n} (h : ∀ τ ∈ Φ.T, F τ = G τ) : Φ.ser z F = Φ.ser z G :=
  taylorSeries_congr₂ ((f.sec_mem hz).mono fun _ => h _)
theorem Fam.ser_y (f : Φ.Fam l) (hz : z ∈ Φ.T) (i) : Φ.ser z (fun τ => Φ.y τ i) = C (Φ.y z i) + X i := by
  rw [← taylorSeries_const₃, ← taylorSeries_coord]
  exact (taylorSeries_congr₂ ((f.chart.2 z hz).2.2.mono fun ξ h => congrFun h i)).trans (MvPowerSeries.ext fun d =>
    coeff_taylorSeries_add analyticAt_const ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt 0) d)
theorem Fam.coord_mem_admissible (f : Φ.Fam l) (hz : z ∈ Φ.T) (i) : (fun τ => Φ.y τ i) ∈ Φ.SlowGrowthSubring io z :=
  mem_admissible_iff.2 ⟨f.mem_analyticSubring_of_analyticAt hz (analyticAt_pi_iff.1 (f.chart.1 z hz) i), by
    obtain ⟨R, a, b, c⟩ := exists_subring_hasPolynomialGrowthCoeff ℂ_[p] n
    rw [f.ser_y hz, map_add, map_C, map_X]; exact (a _).1 (R.add_mem (b _) (c _))⟩
theorem Fam.val_y (f : Φ.Fam l) (hz : z ∈ Φ.T) (h : Φ.Near io z x) (i) : Φ.val io z x (fun τ => Φ.y τ i) = x i := by
  obtain ⟨R, a, b, c⟩ := exists_subring_hasPolynomialGrowthCoeff ℂ_[p] n
  rw [val_eq, f.ser_y hz, map_add, map_C, map_X, sm_add h ((a _).1 (b _)) ((a _).1 (c _)), sm_const₂, seriesSum_X, add_sub_cancel]
theorem Fam.per_unit (f : Φ.Fam l) (hz : z ∈ Φ.T) : IsUnit (Φ.per z).det := by
  obtain ⟨Θ, -, -, hP, hη, -⟩ := f.klein z hz
  refine isUnit_iff_ne_zero.2 fun h => ?_
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  rw [per, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_pi_I_ne_zero)] at hv
  have a : Θ.P *ᵥ v = 0 := funext fun a => hP ▸ (congrArg (· ⬝ᵥ v)
    (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P z) (right := Φ.η z) a)).symm.trans (congrFun hv (a.castAdd g))
  have b : Θ.η *ᵥ v = 0 := funext fun a => hη ▸ (congrArg (· ⬝ᵥ v)
    (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P z) (right := Φ.η z) a)).symm.trans (congrFun hv (a.natAdd g))
  refine v0 (Matrix.mulVec_injective_of_isUnit (Θ.unit.map (Int.castRingHom ℂ).mapMatrix) (funext fun i => ?_))
  have := Θ.leg (Pi.single i 1) v
  rw [a, b, zero_dotProduct, dotProduct_zero, sub_zero, eq_comm, mul_eq_zero_iff_left two_pi_I_ne_zero] at this
  simpa [IntMatrixBilinearForm, Pi.single_apply, mulVec, dotProduct] using this
theorem Fam.period_mul_inv_mem_analyticSubring (f : Φ.Fam l) (hz : z ∈ Φ.T) (i j) : (fun y => (Φ.per y * (Φ.per z)⁻¹) i j) ∈ Φ.AnalyticSubring z :=
  f.mem_analyticSubring_of_analyticAt hz (by simp only [Matrix.mul_apply]; exact Finset.analyticAt_fun_sum _ fun s _ => (f.an.2.1 i s z hz).mul analyticAt_const)
theorem Fam.period_frame_mem_admissible (f : Φ.Fam l) (hz : z ∈ Φ.T) {C : ℕ} (h : Φ.Slow io C z) (i j) : (fun y => (Φ.per y * (Φ.per z)⁻¹) i j) ∈ Φ.SlowGrowthSubring io z :=
  mem_admissible_iff.2 ⟨f.period_mul_inv_mem_analyticSubring hz i j, 1, C, fun d => (h d i j).trans_eq (one_mul _).symm⟩
theorem Fam.value_deRham_eq_tensorPower (f : Φ.Fam l) (hz : z ∈ Φ.T) {C : ℕ} (h : Φ.Slow io C z) (hx : Φ.Near io z x) {k : ℕ} (e : TensorCoordinates₂ g k ℤ) (s) :
    Φ.deRhamFormOfTensor e s ∈ Φ.SlowGrowthSubring io z ∧ Φ.val io z x (Φ.deRhamFormOfTensor e s) =
      slotwiseTensorAction (fun _ => Matrix.of fun i j => Φ.val io z x fun y => (Φ.per y * (Φ.per z)⁻¹) i j) (fun t => io (Φ.deRhamFormOfTensor e t z)) s := by
  let F : Φ.SlowGrowthSubring io z := ∑ b : Fin (2 * k) → Fin (g + g), (∏ t, ⟨_, f.period_frame_mem_admissible hz h (s t) (b t)⟩) * ⟨_, const_mem_admissible (Φ.deRhamFormOfTensor e b z)⟩
  have : Φ.deRhamFormOfTensor e s = F := funext fun y => by
    have := tensorPower_mul₃ (Φ.per y * (Φ.per z)⁻¹) (Φ.per z) (fun t => (e t : ℂ))
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ (f.per_unit hz)] at this
    rw [deRhamFormOfTensor, this, slotwiseTensorAction, Finset.mul_sum]
    simp only [F, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_finsetProd, Finset.sum_apply, Pi.mul_apply,
      Finset.prod_apply, deRhamFormOfTensor, mul_left_comm]
  rw [this]
  refine ⟨F.2, (map_sum (valHom hx) _ _).trans (Finset.sum_congr rfl fun b _ => ?_)⟩
  rw [map_mul, map_prod]
  exact congrArg _ (val_const _)
end Raw

end MumfordTateTateForms.LG
