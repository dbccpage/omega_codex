import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.Defs

open Complex Matrix Filter NumberField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem const_mem_baseChange_towerRing (X : Tow Φ K N) {x : ℂ} (hx : x ∈ K) : cst Φ x ∈ TowerCoordinateSubring X :=
  Subring.subset_closure (Or.inr ⟨⟨x, hx⟩, rfl⟩)

theorem exists_ne_zero_isIntegral_nat_mul (h : Std Φ K l) (r : K) : ∃ c : ℕ, c ≠ 0 ∧ IsIntegral ℤ ((c : ℂ) * r) := by
  haveI := h.fin
  have h1 : IsAlgebraic ℚ (algebraMap K ℂ r) := ((IsIntegral.of_finite ℚ r).algebraMap (B := ℂ)).isAlgebraic
  have h2 : IsAlgebraic ℤ (algebraMap K ℂ r) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h1
  obtain ⟨y, hy, hi⟩ := h2.exists_integral_multiple
  rw [zsmul_eq_mul, IntermediateField.algebraMap_apply] at hi
  refine ⟨y.natAbs, Int.natAbs_ne_zero.mpr hy, ?_⟩
  rcases Int.natAbs_eq y with e | e
  · rw [e] at hi; simpa using hi
  · rw [e] at hi; simpa using hi.neg

theorem sk_clear (h : Std Φ K l) (X : Tow Φ K N) {f} (m : f ∈ TowerCoordinateSubring X) : ∃ c : ℕ, c ≠ 0 ∧ (c : BaseFunction Φ) * f ∈ X.S := by
  induction m using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨r, rfl⟩
    · exact ⟨1, one_ne_zero, by simpa using hx⟩
    · obtain ⟨c, hc, hi⟩ := exists_ne_zero_isIntegral_nat_mul h r
      refine ⟨c, hc, ?_⟩
      have hp : (fun _ : Φ.T => (c : ℂ) * r) ∈ Pol Φ K :=
        Subring.subset_closure (Or.inl ⟨_, mem_localizedIntegers_one_iff.mpr ⟨mul_mem (natCast_mem K c) r.2, hi⟩, rfl⟩)
      have e : (c : BaseFunction Φ) * (fun _ : Φ.T => (r : ℂ)) = fun _ : Φ.T => (c : ℂ) * r := by
        funext τ; simp
      show (c : BaseFunction Φ) * (fun _ : Φ.T => (r : ℂ)) ∈ X.S
      rw [e]; exact X.le (Subring.subset_closure (Or.inl hp))
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | one => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hx⟩ := hx
    obtain ⟨d, hd, hy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have := add_mem (X.S.mul_mem (natCast_mem X.S d) hx) (X.S.mul_mem (natCast_mem X.S c) hy)
    convert this using 1
    push_cast; ring
  | neg x _ hx =>
    obtain ⟨c, hc, hx⟩ := hx
    exact ⟨c, hc, by simpa using X.S.neg_mem hx⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hx⟩ := hx
    obtain ⟨d, hd, hy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    convert X.S.mul_mem hx hy using 1
    push_cast; ring

theorem baseChange_towerRing_le_analytic (h : Std Φ K l) (X : Tow Φ K N) : TowerCoordinateSubring X ≤ AnalyticFunctionRing h.fam :=
  Subring.closure_le.mpr (Set.union_subset (X.an' h.fam) (by rintro _ ⟨r, rfl⟩; exact const_mem_analyticSubring h.fam (r : ℂ)))

theorem sk_dom (h : Std Φ K l) (X : Tow Φ K N) : IsDomain (TowerCoordinateSubring X) := isDomain_of_le_analyticSubring h.fam (baseChange_towerRing_le_analytic h X)

theorem coordinateEval_mem_baseChange_towerRing (X : Tow Φ K N) (P) : yK Φ K P ∈ TowerCoordinateSubring X := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : yK Φ K (MvPolynomial.C a) = cst Φ (a : ℂ) := by simp [yK]
    rw [e]; exact const_mem_baseChange_towerRing X a.2
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    have e : yK Φ K (MvPolynomial.X i) = yy Φ i := by simp [yK]
    rw [map_mul, e]; exact mul_mem hp (Subring.subset_closure (Or.inl (X.y i).2))

theorem coordinateDeriv_mem_baseChange_towerRing (h : Std Φ K l) (X : Tow Φ K N) (β) {f} (m : f ∈ TowerCoordinateSubring X) : dy Φ β f ∈ TowerCoordinateSubring X := by
  obtain ⟨c, hc, hf⟩ := sk_clear h X m
  have h1 : dy Φ β (cst Φ c * f) ∈ TowerCoordinateSubring X :=
    Subring.subset_closure (Or.inl (X.baseDerivative_mem β _ (by rwa [map_natCast])))
  rw [coordDeriv_const_mul h.fam] at h1
  have h2 := mul_mem (const_mem_baseChange_towerRing X (inv_mem (natCast_mem K c))) h1
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hc), map_one, one_mul] at h2

def taylorCoefficientFunction (X : Tow Φ K N) (f : TowerCoordinateSubring X) (β : Fin n →₀ ℕ) : BaseFunction Φ :=
  fun τ => MvPowerSeries.coeff β (Φ.ser τ (ext Φ f.1))

theorem taylorCoefficientFunction_mem (h : Std Φ K l) (X : Tow Φ K N) (f : TowerCoordinateSubring X) (β) : taylorCoefficientFunction X f β ∈ TowerCoordinateSubring X := by
  have e : taylorCoefficientFunction X f β = cst Φ ((∏ i, (β i).factorial : ℕ) : ℂ)⁻¹ * dy Φ β f.1 := by
    funext τ
    have hne : ((∏ i, (β i).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (β i).factorial_ne_zero)
    show MvPowerSeries.coeff β (Φ.ser τ (ext Φ f.1)) = ((∏ i, (β i).factorial : ℕ) : ℂ)⁻¹ *
      (((∏ i, (β i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff β (Φ.ser τ (ext Φ f.1)))
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [e]
  exact mul_mem (const_mem_baseChange_towerRing X (inv_mem (natCast_mem K _))) (coordinateDeriv_mem_baseChange_towerRing h X β f.2)

def taylorTowerJetSeries (h : Std Φ K l) (X : Tow Φ K N) (f : TowerCoordinateSubring X) : MvPowerSeries (Fin n) (TowerCoordinateSubring X) :=
  fun β => ⟨taylorCoefficientFunction X f β, taylorCoefficientFunction_mem h X f β⟩

def towerPointEval (X : Tow Φ K N) (τ : Φ.T) : TowerCoordinateSubring X →+* ℂ := (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ).comp (TowerCoordinateSubring X).subtype

def seriesPointwiseEvalHom (X : Tow Φ K N) : MvPowerSeries (Fin n) (TowerCoordinateSubring X) →+* (Φ.T → MvPowerSeries (Fin n) ℂ) :=
  Pi.ringHom fun τ => MvPowerSeries.map (towerPointEval X τ)

def pointwiseTaylorHom (h : Std Φ K l) (X : Tow Φ K N) : TowerCoordinateSubring X →+* (Φ.T → MvPowerSeries (Fin n) ℂ) :=
  Pi.ringHom fun τ => (serHom h.fam τ).comp (Subring.inclusion (baseChange_towerRing_le_analytic h X))

theorem seriesPointwiseEvalHom_injective (X : Tow Φ K N) : Function.Injective (seriesPointwiseEvalHom X) := by
  intro F G e
  ext β τ
  have := congrArg (MvPowerSeries.coeff β) (congrFun e τ)
  change MvPowerSeries.coeff β (MvPowerSeries.map (towerPointEval X τ) F) =
    MvPowerSeries.coeff β (MvPowerSeries.map (towerPointEval X τ) G) at this
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
  exact this

theorem luctay_key (h : Std Φ K l) (X : Tow Φ K N) (f : TowerCoordinateSubring X) : seriesPointwiseEvalHom X (taylorTowerJetSeries h X f) = pointwiseTaylorHom h X f := by
  funext τ
  ext β
  change MvPowerSeries.coeff β (MvPowerSeries.map (towerPointEval X τ) (taylorTowerJetSeries h X f)) = _
  rw [MvPowerSeries.coeff_map]
  rfl

def taylorTowerJetSeriesHom (h : Std Φ K l) (X : Tow Φ K N) : TowerCoordinateSubring X →+* MvPowerSeries (Fin n) (TowerCoordinateSubring X) where
  toFun := taylorTowerJetSeries h X
  map_one' := seriesPointwiseEvalHom_injective X (by rw [luctay_key, map_one, map_one])
  map_mul' f f' := seriesPointwiseEvalHom_injective X (by rw [luctay_key, map_mul, map_mul, luctay_key, luctay_key])
  map_zero' := seriesPointwiseEvalHom_injective X (by rw [luctay_key, map_zero, map_zero])
  map_add' f f' := seriesPointwiseEvalHom_injective X (by rw [luctay_key, map_add, map_add, luctay_key, luctay_key])

theorem taylorTowerJetSeriesHom_apply (h : Std Φ K l) (X : Tow Φ K N) (f) : taylorTowerJetSeriesHom h X f = taylorTowerJetSeries h X f := rfl

theorem sk_tay (h : Std Φ K l) (X : Tow Φ K N) : Tay ((yK Φ K).codRestrict (TowerCoordinateSubring X) (coordinateEval_mem_baseChange_towerRing X)) := by
  refine ⟨taylorTowerJetSeriesHom h X, fun f => ?_, fun r => seriesPointwiseEvalHom_injective X ?_, fun v => seriesPointwiseEvalHom_injective X ?_⟩
  · apply Subtype.ext
    funext τ
    show MvPowerSeries.coeff 0 (Φ.ser τ (ext Φ f.1)) = f.1 τ
    have := congrFun (coordDeriv_index_zero h.fam f.1) τ
    simpa [dy] using this
  · rw [taylorTowerJetSeriesHom_apply, luctay_key]
    funext τ
    change _ = MvPowerSeries.map (towerPointEval X τ) (MvPowerSeries.C _)
    rw [MvPowerSeries.map_C]
    show Φ.ser τ (ext Φ (yK Φ K (MvPolynomial.C r))) = MvPowerSeries.C (yK Φ K (MvPolynomial.C r) τ)
    have e : yK Φ K (MvPolynomial.C r) = cst Φ (r : ℂ) := by simp [yK]
    rw [e, ser_cst h.fam]
    rfl
  · rw [taylorTowerJetSeriesHom_apply, luctay_key]
    funext τ
    change _ = MvPowerSeries.map (towerPointEval X τ) (MvPowerSeries.C _ + MvPowerSeries.X v)
    rw [map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
    show Φ.ser τ (ext Φ (yK Φ K (MvPolynomial.X v))) = MvPowerSeries.C (yK Φ K (MvPolynomial.X v) τ) + MvPowerSeries.X v
    have e : yK Φ K (MvPolynomial.X v) = yy Φ v := by simp [yK]
    rw [e, chartSeries_coordinate h.fam]
    rfl

end MumfordTateTateForms.LU
