import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.LowExponents
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.CoordinateIndependence
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.SimpleRootEquation

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]

def padicClosureField (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (K : IntermediateField ℚ ℂ) : Subfield ℂ_[p] :=
  (K.toSubfield.map io).topologicalClosure

theorem mem_padicClosureField {io : ℂ →+* ℂ_[p]} {x : ℂ_[p]} : x ∈ padicClosureField p io K ↔ x ∈ closure (io '' K) := Iff.rfl

theorem map_mem_padicClosureField (io : ℂ →+* ℂ_[p]) {c : ℂ} (hc : c ∈ K) : io c ∈ padicClosureField p io K :=
  Subfield.le_topologicalClosure _ (Subfield.mem_map.2 ⟨c, hc, rfl⟩)

theorem val_mem_padicClosureField (io : ℂ →+* ℂ_[p]) {z : Fin n → ℂ} {x : Fin n → ℂ_[p]} {F : Fn n}
    (hc : ∀ β, MvPowerSeries.coeff β (Φ.ser z F) ∈ K) (hx : ∀ i, x i ∈ padicClosureField p io K) (hy : ∀ i, Φ.y z i ∈ K) :
    Φ.val io z x F ∈ padicClosureField p io K := by
  refine tsum_mem_of_isClosed_of_add_mem (Subfield.isClosed_topologicalClosure _) (zero_mem _) (fun a ha b hb => add_mem ha hb) fun β => ?_
  exact mul_mem (map_mem_padicClosureField io (hc β)) (prod_mem fun i _ => pow_mem (sub_mem (hx i) (map_mem_padicClosureField io (hy i))) _)

theorem val_ext_sum_mul (h : Φ.Fam l) (io : ℂ →+* ℂ_[p]) {z : Fin n → ℂ} (hz : z ∈ Φ.T) {x : Fin n → ℂ_[p]}
    (hx : Φ.Near io z x) {J : Type} [Fintype J] (q f : J → BaseFunction Φ) (hq : ∀ t, q t ∈ AnalyticFunctionRing h) (hf : ∀ t, f t ∈ AnalyticFunctionRing h)
    (gq : ∀ t, HasPolynomialGrowthCoeff (MvPowerSeries.map io (Φ.ser z (ext Φ (q t)))))
    (gf : ∀ t, HasPolynomialGrowthCoeff (MvPowerSeries.map io (Φ.ser z (ext Φ (f t))))) :
    Φ.val io z x (ext Φ (∑ t, q t * f t)) = ∑ t, Φ.val io z x (ext Φ (q t)) * Φ.val io z x (ext Φ (f t)) := by
  have e : Φ.ser z (ext Φ (∑ t, q t * f t)) = ∑ t, Φ.ser z (ext Φ (q t)) * Φ.ser z (ext Φ (f t)) := by
    have h1 : (∑ t, q t * f t) = ((∑ t, (⟨q t, hq t⟩ : AnalyticFunctionRing h) * ⟨f t, hf t⟩ : AnalyticFunctionRing h) : BaseFunction Φ) := by
      simp [AddSubmonoidClass.coe_finset_sum]
    have h2 := map_sum (serHom h ⟨z, hz⟩) (fun t => (⟨q t, hq t⟩ : AnalyticFunctionRing h) * ⟨f t, hf t⟩) Finset.univ
    rw [h1]
    exact h2.trans (Finset.sum_congr rfl fun t _ => map_mul _ _ _)
  rw [val_eq, e, map_sum]
  simp only [map_mul]
  exact (hasPolynomialGrowthCoeff_sum_mul_and_eval (fun i => hx i) Finset.univ _ _ gq gf).2

theorem coeff_series_iteratedDerivative (h : Φ.Fam l) {f : BaseFunction Φ} (hf : f ∈ AnalyticFunctionRing h) (β γ : Fin n →₀ ℕ) {z : Fin n → ℂ} (hz : z ∈ Φ.T) :
    MvPowerSeries.coeff γ (Φ.ser z (ext Φ (dy Φ β f))) =
      (((∏ i, (β i).factorial) * ∏ i, ((γ + β) i).choose (β i) : ℕ) : ℂ) * MvPowerSeries.coeff (γ + β) (Φ.ser z (ext Φ f)) := by
  have e1 : ((∏ i, (γ i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff γ (Φ.ser z (ext Φ (dy Φ β f))) =
      ((∏ i, ((γ + β) i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff (γ + β) (Φ.ser z (ext Φ f)) :=
    congrFun (coordinateDeriv_coordinateDeriv h γ β hf) ⟨z, hz⟩
  have e2 : (∏ i, ((γ + β) i).factorial : ℕ) =
      (∏ i, (γ i).factorial) * ((∏ i, (β i).factorial) * ∏ i, ((γ + β) i).choose (β i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := Nat.choose_mul_factorial_mul_factorial (n := (γ + β) i) (k := β i) (by simp)
    rw [Finsupp.add_apply, Nat.add_sub_cancel] at this
    rw [Finsupp.add_apply, ← this]; ring
  have h0 : ((∏ i, (γ i).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _
  rw [e2, Nat.cast_mul] at e1
  exact mul_left_cancel₀ h0 (e1.trans (mul_assoc _ _ _))

theorem val_iteratedDerivative_eq_tsum (h : Φ.Fam l) (io : ℂ →+* ℂ_[p]) {z : Fin n → ℂ} (hz : z ∈ Φ.T) (x : Fin n → ℂ_[p]) {F : Fn n}
    (hF : (fun τ : Φ.T => F τ) ∈ AnalyticFunctionRing h) (β : Fin n →₀ ℕ) :
    Φ.val io z x (ext Φ (dy Φ β fun τ => F τ)) = ((∏ i, (β i).factorial : ℕ) : ℂ_[p]) *
      ∑' γ : Fin n →₀ ℕ, (∏ i, ((γ + β) i).choose (β i) : ℕ) * io (MvPowerSeries.coeff (γ + β) (Φ.ser z F)) *
        ∏ i, (x i - io (Φ.y z i)) ^ γ i := by
  rw [← tsum_mul_left]
  unfold Raw.val
  refine tsum_congr fun γ => ?_
  rw [coeff_series_iteratedDerivative h hF β γ hz, ser_res h F hz, map_mul, map_natCast]
  push_cast; ring

theorem flatSection_mem_analytic (h : Φ.Fam l) {k : ℕ} (v : TensorCoordinates₂ g k ℂ) (s : Fin (2 * k) → Fin (g + g)) :
    (fun τ : Φ.T => fl Φ v s τ) ∈ AnalyticFunctionRing h := by
  have hP : ∀ i j, (fun τ : Φ.T => Φ.per τ i j) ∈ AnalyticFunctionRing h := fun i j => isAnalytic_restrict h (h.an.2.1 i j)
  have e : (fun τ : Φ.T => fl Φ v s τ) = ∑ b, (∏ j, fun τ : Φ.T => Φ.per τ (s j) (b j)) * cst Φ (v b) := by
    funext τ; simp [fl, slotwiseTensorAction, Finset.sum_apply, Finset.prod_apply, cst]
  rw [e]; exact sum_mem fun b _ => mul_mem (prod_mem fun j _ => hP _ _) (const_mem_analyticSubring h _)

end MumfordTateTateForms.LU.S
