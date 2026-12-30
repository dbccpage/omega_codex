import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.ModelBaseRing
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.Completions

open Complex Topology
open Matrix hiding map
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
variable {K₀ : IntermediateField ℚ ℂ} {n g l q : ℕ} [Fact q.Prime] {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ}
  {O : Set ℂ} {A : Subring (Tot Φ Φ.T → ℂ)} {X : Dat A n g Φ.ι}

section
open MvPowerSeries
theorem taylorSeries_derivative_eq_pderiv (h : Φ.Fam l) (z : Φ.T) (ν) (f : AnalyticFunctionRing h) : Φ.ser z (ext Φ (dy Φ (Finsupp.single ν 1) f.1)) = pderiv (R := ℂ) ν (serHom h z f) := by
  refine (taylorSeries_congr₂ (coordDeriv_comp_section_eventuallyEq h _ f.1 z.2)).trans ?_
  rw [Finsupp.toMultiset_single, one_nsmul, Multiset.toList_singleton]
  exact taylorSeries_partialDeriv_eq_pderiv (analyticAt_extendZero_comp_section h f.2 z.2) ν
theorem ser_zero (h : Φ.Fam l) {z} (hz : z ∈ Φ.T) (F : Fn n) : coeff 0 (Φ.ser z F) = F z := by
  rw [chartSeries_eq_taylorSeries, taylorCoeff_zero₄, (h.chart.2 z hz).2.1]
def TaylorSeriesMatrix (Φ : Raw K₀ n g) (j : ℂ →+* ℂ_[q]) (z : Fin n → ℂ) : Mx g (PS n q) := of fun i k => map j (Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i k)
theorem taylorMatrix_map_constantCoeff (h : Φ.Fam l) (j : ℂ →+* ℂ_[q]) {z} (hz : z ∈ Φ.T) : (TaylorSeriesMatrix Φ j z).map constantCoeff = 1 := by
  ext i k
  show coeff 0 (map j _) = _
  rw [coeff_map, ser_zero h hz, Matrix.mul_nonsing_inv _ (Ne.isUnit (per_det h hz)), Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem taylor (hS : Std Φ Z c) (h : Φ.Fam l) (m : Model Φ Φ.T O id A X) (R : X.Rules) {j : ℂ →+* ℂ_[q]} (hO : ∀ c ∈ O, ‖j c‖ ≤ 1) {z} (hz : z ∈ Φ.T)
    (gd : Φ.Good j z) : ∃ τ : X.L →+* BoundedPowerSeries ℂ_[q] n, (∀ x, ‖τ x‖ ≤ 1) ∧ (∀ x (F : Fn n), (fn X x = fun w => F w.1.1) → (τ x).1 = map j (Φ.ser z F)) ∧
      (∀ x (w : Tot Φ Φ.T), w.1.1 = z → coeff 0 (τ x).1 = j (fn X x w)) ∧ (∀ x c, (fn X x = fun _ => c) → τ x = algebraMap _ _ (j c)) ∧
      (∀ ν, τ (yL R ν) = algebraMap _ _ (j (Φ.y z ν)) + BoundedSeriesVariable ν) ∧
      ∀ ν i k, pderiv (R := ℂ_[q]) ν (TaylorSeriesMatrix Φ j z i k) = ∑ s, (τ (cL R ν i s)).1 * TaylorSeriesMatrix Φ j z s k := by
  choose sc hsc using fun τ : Φ.T => tot_onto hS h τ.2
  let up : AnalyticFunctionRing h →+* (Tot Φ Φ.T → ℂ) := Pi.ringHom fun w => (Pi.evalRingHom _ (⟨w.1.1, w.2.1⟩ : Φ.T)).comp (AnalyticFunctionRing h).subtype
  have pa := ringHom_mvPolynomial_mem_subring (PolynomialToFunctionHom₂ Φ) (AnalyticFunctionRing h) (fun c => by convert const_mem_analyticSubring h c; funext τ; rw [polynomialToFunctionHom_apply₂, MvPolynomial.aeval_C]; rfl)
    (fun i => by convert coordinate_mem_analyticFunctionRing h i; funext τ; rw [polynomialToFunctionHom_apply₂, MvPolynomial.aeval_X]; rfl) Φ.d
  obtain ⟨dn, hdn⟩ := lift_hom up (fun a b e => Subtype.ext (funext fun τ => congrFun e ⟨(τ.1, sc τ), τ.2, hsc τ⟩)) (fn X) (L_ind m up.range
    (fun c _ => ⟨⟨_, const_mem_analyticSubring h c⟩, rfl⟩) (fun c _ => ⟨⟨_, const_mem_analyticSubring h c⟩, rfl⟩) (fun i => ⟨⟨_, coordinate_mem_analyticFunctionRing h i⟩, rfl⟩) ⟨⟨_, isAnalytic_restrict h h.an.1⟩, rfl⟩
    ⟨⟨_, inv_mem_analyticFunctionRing h pa fun τ => by rw [polynomialToFunctionHom_apply₂]; exact h.dom.2.2 _ τ.2⟩, funext fun w => congrArg (·⁻¹) (polynomialToFunctionHom_apply₂ Φ.d ⟨w.1.1, w.2.1⟩)⟩)
  have dv : ∀ x (τ : Φ.T), (dn x).1 τ = fn X x ⟨(τ.1, sc τ), τ.2, hsc τ⟩ := fun x τ => congrFun (hdn x) ⟨(τ.1, sc τ), τ.2, hsc τ⟩
  let t := ((map j).comp (serHom h ⟨z, hz⟩)).comp dn
  have t1 : ∀ x (F : Fn n), (fn X x = fun w => F w.1.1) → t x = map j (Φ.ser z F) := fun x F e => by
    rw [← ser_res h F hz, ← show (dn x).1 = fun τ : Φ.T => F τ from funext fun τ => by rw [dv, e]]; rfl
  have t2 : ∀ x (w : Tot Φ Φ.T), w.1.1 = z → coeff 0 (t x) = j (fn X x w) := fun x w e => by
    subst e
    show coeff 0 (map j (Φ.ser _ _)) = _
    rw [coeff_map, ser_zero h hz, extendZero_apply_of_mem _ _ hz, ← hdn]; rfl
  have t3 : ∀ x c, (fn X x = fun _ => c) → t x = C (j c) := fun x c e => by
    rw [t1 x (fun _ => c) e, chartSeries_eq_taylorSeries, taylorSeries_const_eq_C, map_C]
  have t4 : ∀ x i, (fn X x = fun w => Φ.y w.1.1 i) → t x = C (j (Φ.y z i)) + MvPowerSeries.X i := fun x i e => by
    rw [t1 x (fun τ => Φ.y τ i) e, ← ser_res h _ hz]
    exact (congrArg (map j) (chartSeries_coordinate h i ⟨z, hz⟩)).trans (by simp)
  have h0 : ∀ x, ‖constantCoeff (t x)‖ ≤ 1 := fun x => by
    rw [← coeff_zero_eq_constantCoeff_apply, t2 x ⟨(z, sc ⟨z, hz⟩), hz, hsc _⟩ rfl]; exact val_le m h hO _ hz gd x
  have ti := L_root m h le_rfl ((IntS q n).comap t) (fun x c e => by
      have := h0 x
      rw [Subring.mem_comap, t3 x c e]; exact C_mem_integralSeries (by simpa [t3 x c e] using this))
    (fun x i e => by rw [Subring.mem_comap, t4 x i e]; exact add_mem (C_mem_integralSeries (gd.2.1 i)) (X_mem_integralSeries₂ i)) fun θ Q hQ e u => by
      refine hensel_int _ (Q.map t) (fun i => by rw [Polynomial.coeff_map]; exact hQ i) (by simp [e]) (h0 _) ?_
      rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
      exact unit_norm (constantCoeff.comp t) h0 u
  refine ⟨t.codRestrict (BoundedPowerSeries ℂ_[q] n) fun x => ⟨1, ti x⟩, fun x => norm_le (ti x), t1, t2, fun x c e => Subtype.ext (t3 x c e),
    fun ν => Subtype.ext (t4 _ ν (funext fun w => (m.val w).2.2.1 ν)), fun ν i k => ?_⟩
  let p : Mx g (AnalyticFunctionRing h) := of fun i k => ⟨_, isAnalytic_restrict h (h.an.2.1 i k)⟩
  have p1 : ∀ i k, Φ.ser z (fun y => (Φ.per y * (Φ.per z)⁻¹) i k) = ∑ s, serHom h ⟨z, hz⟩ (p i s) * C ((Φ.per z)⁻¹ s k) := fun i k => by
    have e : ∀ a, C a = serHom h ⟨z, hz⟩ ⟨_, const_mem_analyticSubring h a⟩ := fun a => (ser_cst h a ⟨z, hz⟩).symm
    simp only [e, ← map_mul, ← map_sum]
    rw [← ser_res h _ hz]
    refine congrArg (fun f => Φ.ser z (ext Φ f)) (funext fun τ => ?_)
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]; rfl
  have p2 : ∀ i k, pderiv (R := ℂ) ν (serHom h ⟨z, hz⟩ (p i k)) = ∑ s, serHom h ⟨z, hz⟩ (dn (cL R ν i s)) * serHom h ⟨z, hz⟩ (p s k) := fun i k => by
    simp only [← map_mul, ← map_sum, ← taylorSeries_derivative_eq_pderiv]
    refine congrArg (fun f => Φ.ser z (ext Φ f)) (funext fun τ => (coordDeriv_single_restrict h ν (fun y => Φ.per y i k) τ).trans ?_)
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    exact (((m.val ⟨(τ.1, sc τ), τ.2, hsc τ⟩).2.2.2.2 ν).2 i k).trans (Finset.sum_congr rfl fun s _ => congrArg (· * _) (dv (cL R ν i s) τ).symm)
  have p3 : ∀ f, pderiv (R := ℂ_[q]) ν (map j f) = map j (pderiv (R := ℂ) ν f) := fun f => by
    ext d; simp [coeff_pderiv]
  have p4 : ∀ a : ℂ, pderiv (R := ℂ) ν (C a) = 0 := fun a => (pderiv (R := ℂ) ν).map_algebraMap a
  show pderiv (R := ℂ_[q]) ν (map j _) = ∑ s, map j (serHom h ⟨z, hz⟩ (dn (cL R ν i s))) * map j _
  simp only [p3, ← map_mul, ← map_sum]
  congr 1
  simp only [p1, map_sum, Derivation.leibniz, p2, p4, smul_eq_mul, mul_zero, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end

def inc {z} (hz : z ∈ Φ.T) (w : Tot Φ {z}) : Tot Φ Φ.T := ⟨w.1, by rw [w.2.1]; exact hz, w.2.2⟩
theorem restr {z} (hz : z ∈ Φ.T) {O' : Set ℂ} (hO : O ⊆ O') {A' : Subring (Tot Φ {z} → ℂ)} {X' : Dat A' 0 g Φ.ι} (m : Model Φ Φ.T O id A X)
    (m' : Model Φ {z} O' Fin.elim0 A' X') : ∃ r : A →+* A', (∀ i j, r (X.u i j) = X'.u i j) ∧ (∀ i j, r (X.ph i j) = X'.ph i j) ∧
      (∀ s x, r (X.d s x) = X'.d s (r x)) ∧ ∀ x : X.L, ∃ x' : X'.L, r x = x' ∧ ∀ w, fn X' x' w = fn X x (inc hz w) := by
  let R : (Tot Φ Φ.T → ℂ) →+* (Tot Φ {z} → ℂ) := Pi.ringHom fun w => Pi.evalRingHom _ (inc hz w)
  have a1 := L_ind m ((fn X').range.comap R) (fun c k => ex_c m' (hO k)) (fun c k => ex_b m' k) (ex_y m') (ex_a m') (ex_d m')
  have a2 : ∀ i j, (X'.u i j).1 = R (X.u i j).1 := fun i j => funext fun w => ((m'.val w).1 i j).trans ((m.val (inc hz w)).1 i j).symm
  have a3 : ∀ i j, (X'.ph i j).1 = R (X.ph i j).1 := fun i j => funext fun w => ((m'.val w).2.1 i j).trans ((m.val (inc hz w)).2.1 i j).symm
  have a4 : ⊤ ≤ A'.subtype.range.comap (R.comp A.subtype) := by
    rw [← m.gen.2, (m.gen.1 _).2, (m.gen.1 _).1]
    refine Subring.closure_le.2 (Set.union_subset (Subring.closure_le.2 (Set.union_subset (fun x hx => ?_) ?_)) ?_)
    · obtain ⟨x', e⟩ := a1 ⟨x, hx⟩
      exact ⟨x', e⟩
    · rintro _ ⟨i, -, j, rfl⟩; exact ⟨_, a2 i j⟩
    · rintro _ ⟨i, -, j, rfl⟩; exact ⟨_, a3 i j⟩
  obtain ⟨r, hr⟩ := lift_hom A'.subtype Subtype.val_injective (R.comp A.subtype) fun x => a4 (Subring.mem_top x)
  refine ⟨r, fun i j => Subtype.ext ((hr _).trans (a2 i j).symm), fun i j => Subtype.ext ((hr _).trans (a3 i j).symm),
    fun s x => Subtype.ext ((hr _).trans (funext fun w => ?_)), fun x => (a1 x).imp fun x' e => ⟨Subtype.ext ((hr _).trans e.symm), congrFun e⟩⟩
  refine ((m.val (inc hz w)).2.2.2.1 s x).trans (Eq.trans ?_ ((m'.val w).2.2.2.1 s (r x)).symm)
  suffices tt : ∀ v, tot Φ x.1 (w.1.1, v) = tot Φ (r x).1 (w.1.1, v) from congrArg (deriv · 0) (funext fun t => tt _)
  intro v
  by_cases e : ∀ i, Φ.Ψ i v w.1.1 0 ≠ 0
  · let w' : Tot Φ {z} := ⟨(w.1.1, v), w.2.1, e⟩
    exact (Subtype.val_injective.extend_apply x.1 0 (inc hz w')).trans ((congrFun (hr x) w').symm.trans
      (Subtype.val_injective.extend_apply (r x).1 0 w').symm)
  · exact (Function.extend_apply' _ _ _ fun ⟨a, k⟩ => e fun i => by have := a.2.2 i; rwa [k] at this).trans
      (Function.extend_apply' _ _ _ fun ⟨a, k⟩ => e fun i => by have := a.2.2 i; rwa [k] at this).symm

end MumfordTateTateForms.LG.LevelRing.S
