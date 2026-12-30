import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.DerivationGraph
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 2000] tR
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {θ d : MulAut Q →₀ ℂ_[p]} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]}
  {h : ℕ} {z : Fin h ⊕ Fin h → U} {β : ℂ_[p]} {E c c' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧}
variable (x a U) in
def t4P : Prop := IsZeroExtendedHom U x ∧ (∃ N, ∀ y, (a y).natDegree ≤ N) ∧ ∀ n, IsZeroExtendedHom U fun y => (a y).coeff n
variable (x a t z) in
def t4R (L : (Q → ℂ_[p]) → Q → ℂ_[p]) (M : U → Fin h ⊕ Fin h → PolynomialPowerSeries ℂ_[p]⟦X⟧) : Prop := ∀ y, (∀ e i n, cf i (n + 1) 0 (M y e) = 0) ∧ (∀ c ∈ ContinuousTwistedCocycles t, L (Function.extend (↑) c 0) y = ∑ e, cf 0 0 0 (M y e) * c (z e)) ∧
  (∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∀ i n j, L (xt i n j c) y = cf i n j (∑ e, M y e * c (z e))) ∧ ∀ c ∈ PlaneCocycles (PlaneCharacter x 0 t), ∀ i n, L (xt i n 0 c) y = cf i n 0 (∑ e, M y e * c (z e))
variable (p G z) in
def cocyclePointHypotheses : Prop := AdK p G ∧ IsOpen (U : Set Q) ∧ (∀ k ∈ G, ∀ y ∈ U, k y ∈ U) ∧ (∀ t : U →* ℂ_[p], (∀ e, t (z e) = 1) → t ∈ FiniteOrderCharacters₂ p U → t = 1) ∧ (∀ (t : U →* ℂ_[p]) c, c ∈ ContinuousTwistedCocycles t → c ∘ z = 0 → c = 0) ∧ ∀ x a, t4P U x a → ∀ t ∈ FiniteOrderCharacters₂ p U,
  (∀ w, SurfaceGroupOuterActions.mu (PlaneCharacter x a t ∘ z - 1) w = 0 ↔ ∃ c ∈ PlaneCocycles (PlaneCharacter x a t), c ∘ z = w) ∧ (∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) ∧ PlaneCharacter x a t - 1 ∈ PlaneCocycles (PlaneCharacter x a t) ∧ ∀ k ∈ G, ∃ M, t4R x a t z (lg k) M
theorem t4_k : VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ U : Subgroup Q, (∀ k ∈ G, ∀ y ∈ U, k y ∈ U) → ∀ h (z : _ → U) (χ : _ →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter z χ → cocyclePointHypotheses p G z := by
  intro p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U s h z χ u
  refine ⟨ad_k nodalCurveReduction_holds₇ p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7, u.1, s, fun t e c => MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv h2 u) (t.eqLocus 1) (isClosed_eq (IsLocallyConstant.continuous c) continuous_const) e),
    fun t c m o => congrArg Subtype.val ((injective_iff_map_eq_zero _).1 (le_inj (ub_of_uv h2 u) t) ⟨c, m⟩ o), fun x a ⟨hx, ⟨N, hN⟩, ha⟩ t ht => ?_⟩
  obtain ⟨⟨ev, e1, e2, -⟩, e3, e4, -⟩ := ev_main nodalCurveReduction_holds₇ p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7 U x a N hx ha hN h z χ u t ht _ rfl
  refine ⟨e3, fun c m => (e4 c m).2, mem_planeCocycles_iff.2 ⟨(((continuous_iff_continuous_cf.2 e2).comp (ub_of_uv h2 u).2.2.2.1).congr e1).sub continuous_const, fun y w => by simp only [Pi.sub_apply, Pi.one_apply, Ex_mul t hx ha]; ring⟩, fun k m => ?_⟩
  exact Classical.skolem.1 (t4_ev nodalCurveReduction_holds₇ p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7 U x a N hx ha hN h z χ u t ht k m)
variable (K : cocyclePointHypotheses p G z) (n : t4P U x a) (ht : t ∈ FiniteOrderCharacters₂ p U)
include K n ht
omit [IsTopologicalGroup Q] in
theorem t4_hat (m : ∀ k ∈ θ.support, k ∈ G) : ∃ M, t4R x a t z (lw θ) M := by
  choose! M hM using (K.2.2.2.2.2 x a n t ht).2.2.2
  have e (c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧) y i n j : cf i n j (∑ e, (∑ k ∈ θ.support, θ k • M k y e) * c (z e)) = ∑ k ∈ θ.support, θ k * cf i n j (∑ e, M k y e * c (z e)) := by
    simp only [Finset.sum_mul, smul_mul_assoc, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, Finset.mul_sum]; exact Finset.sum_comm
  refine ⟨fun y e => ∑ k ∈ θ.support, θ k • M k y e, fun y => ⟨fun e i n => ?_, fun c o => ?_, fun c o i n j => ?_, fun c o i n => ?_⟩⟩
  · rw [polynomialPowerSeries_coeff_sum]; exact Finset.sum_eq_zero fun k o => by rw [polynomialPowerSeries_coeff_smul, (hM k (m k o) y).1, mul_zero]
  · simp only [polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact (Finset.sum_apply ..).trans (Finset.sum_congr rfl fun k j => by rw [← Finset.mul_sum, ← (hM k (m k j) y).2.1 c o]; rfl)
  · exact (Finset.sum_apply ..).trans ((Finset.sum_congr rfl fun k j => by rw [← (hM k (m k j) y).2.2.1 c o]; rfl).trans (e ..).symm)
  · exact (Finset.sum_apply ..).trans ((Finset.sum_congr rfl fun k j => by rw [← (hM k (m k j) y).2.2.2 c o]; rfl).trans (e ..).symm)
theorem t4_ax (m : ∀ k ∈ θ.support, k ∈ G) {M} (r : t4R x a t z (lw θ) M) (o : c ∈ PlaneCocycles (PlaneCharacter x a t)) : IsCoefficientwiseImage (lw θ) c fun y => ∑ e, M y e * c (z e) :=
  (lo_lw_of_support_subset K.1 K.2.1 m).ax ((K.2.2.2.2.2 x a n t ht).2.1 c o) fun i n j y => ((r y).2.2.1 c o i n j).symm
theorem t4_st (m : ∀ k ∈ θ.support, k ∈ G) {M} (r : t4R x a t z (lw θ) M) (W : PolynomialPowerSeries ℂ_[p]⟦X⟧ →ₗ[ℂ_[p]] PolynomialPowerSeries ℂ_[p]⟦X⟧) (dm : ∀ f g, W (f * g) = W f * g + f * W g) (e : ∀ i n j (y : U), lw θ (xt i n j (PlaneCharacter x a t - 1)) y = cf i n j (W (PlaneCharacter x a t y)))
    (q : ∀ c c' : U → _, IsCoefficientwiseImage (lw θ) c c' → ∀ i n j, IsPolynomialAlongLayer (xt i n j (W ∘ c))) : (W ∘ (PlaneCharacter x a t - 1) - fun y => ∑ e, M y e * (PlaneCharacter x a t - 1) (z e)) = 0 ∧ ∀ c ∈ PlaneCocycles (PlaneCharacter x a t), (W ∘ c - fun y => ∑ e, M y e * c (z e)) ∈ PlaneCocycles (PlaneCharacter x a t) := by
  have w1 : W 1 = 0 := by simpa using dm 1 1
  have e1 := (K.2.2.2.2.2 x a n t ht).2.2.1
  have e2 y : ∑ e, M y e * (PlaneCharacter x a t - 1) (z e) = W (PlaneCharacter x a t y) := polynomialPowerSeries_coeff_ext fun i n j => ((r y).2.2.1 _ e1 i n j).symm.trans (e ..)
  refine ⟨funext fun y => by simp only [Pi.sub_apply, Function.comp, Pi.one_apply, map_sub, w1, sub_zero, ← e2 y, sub_self, Pi.zero_apply], fun c o => ?_⟩
  have A := t4_ax K n ht m r o
  refine mem_planeCocycles_iff.2 ⟨.sub (continuous_iff_continuous_cf.2 fun i n j => ((q _ _ A i n j).1.comp continuous_subtype_val).congr fun y => extendByZero_apply_coe₂ ..) (continuous_iff_continuous_cf.2 fun i n j => ((lo_lw_of_support_subset K.1 K.2.1 m _ (A i n j).1).1.1.comp continuous_subtype_val).congr fun y => (A.ac i n j y).symm), fun y w => ?_⟩
  have := t4_co K.1 m K.2.2.1 o A (t4_ax K n ht m r e1) y w
  simp only [e2] at this
  simp only [Pi.sub_apply, Function.comp, this, (mem_planeCocycles_iff.1 o).2, map_add, dm, Pi.one_apply]
  ring
theorem exists_data_at_point_of_plane (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G) (b : β = 0 ∨ β = 1) (x1 : lw θ x = -x) (x2 : lw d x = 0) (a1 : ∀ n, lw θ (fun y => (a y).coeff n) = fun y => (β • a y + (a y).derivative).coeff n)
    (a2 : ∀ n, lw d (fun y => (a y).coeff n) = fun y => (Polynomial.C ((1 - β) * x y)).coeff n) {N : ℕ} (w : WeightOneNearLine θ d U x N) (tx : ∀ y : U, x y = 0 → t y = 1) :
    ∃ A B, t4R x a t z (lw θ) A ∧ t4R x a t z (lw d) B ∧ GeneratorValueData.IsCocycleOperatorPair ⟨PlaneCharacter x a t ∘ z - 1, of (A ∘ z), of (B ∘ z)⟩ β N := by
  have m1 := fun k o => m k (Finset.mem_union_left _ o)
  have m2 := fun k o => m k (Finset.mem_union_right _ o)
  have l1 := lo_lw_of_support_subset K.1 K.2.1 m1
  have l2 := lo_lw_of_support_subset K.1 K.2.1 m2
  obtain ⟨A, hA⟩ := t4_hat K n ht m1
  obtain ⟨B, hB⟩ := t4_hat K n ht m2
  obtain ⟨s1, s2⟩ := t4_st K n ht m1 hA (a0 (-1) β) a0_mul₂ (fun i k j y => by
    have (j : ℕ) : j * a y ^ (j - 1) * (β • a y + (a y).derivative) = (j * β) • a y ^ j + (a y ^ j).derivative := by
      rw [Polynomial.derivative_pow]; cases j <;> simp [Polynomial.smul_eq_C_mul]; ring
    rw [t4_ex K.1 m1 K.2.1 ht n.1 n.2.2 a1, a0_eq_D0, cf_D0_eq_weight_mul_add, cf_Ex_eq, cf_Ex_eq, this, x1, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_derivative]
    cases i <;> simp <;> ring) fun _ _ q i n j => (q.d0 l1 i n j).1
  obtain ⟨s3, s4⟩ := t4_st K n ht m2 hB ((1 - β) • aw) (fun f g => by simp [aw_mul]) (fun i k j y => by
    rw [t4_ex K.1 m2 K.2.1 ht n.1 n.2.2 a2, LinearMap.smul_apply, aw_eq_X_mul_dw, polynomialPowerSeries_coeff_smul, x2]
    cases j with
    | zero => simp
    | succ j =>
      have := (Nat.cast_ne_zero (R := ℂ_[p])).2 j.factorial_ne_zero
      have := (Nat.cast_ne_zero (R := ℂ_[p])).2 i.factorial_ne_zero
      have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) j
      have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) i
      rw [cf_succ_X_mul, cf_dw_eq_succ_mul, cf_Ex_eq, Polynomial.coeff_mul_C, Nat.add_sub_cancel, ← nsmul_eq_mul (j + 1), Polynomial.coeff_smul, nsmul_eq_mul, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; simp only [Pi.zero_apply]; field_simp; ring) fun c _ q i n j => by
        rw [show ((1 - β) • aw : _ →ₗ[ℂ_[p]] _) ∘ c = (1 - β) • (aw ∘ c) from rfl, map_smul]; exact (adP K.1).smul_mem _ (q.w l2 i n j).1
  obtain ⟨e1, e2, e3, -⟩ := K.2.2.2.2.2 x a n t ht
  generalize hE : PlaneCharacter x a t = E at *
  let P : GeneratorValueData ℂ_[p] h := ⟨E ∘ z - 1, of (A ∘ z), of (B ∘ z)⟩
  let Θ (c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := a0 (-1) β ∘ c - fun y => ∑ e, A y e * c (z e)
  let Δ (c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := ((1 - β) • aw : _ →ₗ[ℂ_[p]] _) ∘ c - fun y => ∑ e, B y e * c (z e)
  have p1 c : P.th β (c ∘ z) = Θ c ∘ z := rfl
  have p2 c : P.de β (c ∘ z) = Δ c ∘ z := rfl
  obtain ⟨k, w⟩ := w
  refine ⟨A, B, hA, hB, fun a b i m => ⟨(hA _).1 _ _ _, (hB _).1 _ _ _, by simp [← hE, cf_Ex_eq, show cf i (m + 1) 0 (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 0 by simp [cf, Polynomial.coeff_one], Polynomial.coeff_one]⟩,
    (p1 (E - 1)).trans (congrArg (· ∘ z) s1), (p2 (E - 1)).trans (congrArg (· ∘ z) s3), k, fun v o' => ?_⟩
  obtain ⟨c, o, rfl⟩ := (e1 v).1 o'
  replace s2 : ∀ c ∈ PlaneCocycles E, Θ c ∈ PlaneCocycles E := s2
  replace s4 : ∀ c ∈ PlaneCocycles E, Δ c ∈ PlaneCocycles E := s4
  refine ⟨(e1 _).2 ⟨_, s2 c o, rfl⟩, (e1 _).2 ⟨_, s4 c o, rfl⟩, ?_⟩
  rintro u v _ rfl
  have T c (o : c ∈ PlaneCocycles E) : IsCoefficientwiseImage (lw θ) c (a0 (-1) β ∘ c - Θ c) := by simpa only [Θ, sub_sub_cancel] using t4_ax K n ht m1 hA (hE ▸ o)
  have I (j : ℕ) : ∀ c, (fun T => P.th β ∘ T - T ∘ P.th β - T)^[j] (P.de β) (c ∘ z) = (fun T => Θ ∘ T - T ∘ Θ - T)^[j] Δ c ∘ z ∧ (c ∈ PlaneCocycles E → (fun T => Θ ∘ T - T ∘ Θ - T)^[j] Δ c ∈ PlaneCocycles E ∧
      IsCoefficientwiseImage (ad θ d 0 1 j) c ((if j = 0 then algebraMap ℂ_[p] (PolynomialPowerSeries ℂ_[p]⟦X⟧) (1 - β) • (aw ∘ c) else 0) - (-1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) ^ j • (fun T => Θ ∘ T - T ∘ Θ - T)^[j] Δ c)) := by
    induction j with
    | zero => exact fun c => ⟨rfl, fun o => ⟨s4 c o, by
      rw [if_pos rfl, pow_zero, one_smul, algebraMap_smul]
      exact (sub_sub_cancel ((1 - β) • (aw ∘ c)) _).symm ▸ t4_ax K n ht m2 hB (hE ▸ o)⟩⟩
    | succ j I =>
      intro c
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      generalize (fun T => Θ ∘ T - T ∘ Θ - T)^[j] Δ = D at I ⊢
      refine ⟨by simp only [Pi.sub_apply, Function.comp_apply, (I _).1, p1]; rfl, fun o => ⟨sub_mem (sub_mem (s2 _ ((I c).2 o).1) ((I _).2 (s2 c o)).1) ((I c).2 o).1, fun i n e => ?_⟩⟩
      have L := (lo_lw_and_lo_ad (α := 0) (β := 1) K.1 K.2.1 m j).2
      have h1 := ((show IsCoefficientwiseImage (lw θ) (if j = 0 then algebraMap ℂ_[p] (PolynomialPowerSeries ℂ_[p]⟦X⟧) (1 - β) • (aw ∘ c) else 0) (if j = 0 then algebraMap ℂ_[p] (PolynomialPowerSeries ℂ_[p]⟦X⟧) (1 - β) • (aw ∘ _) else 0) by
        split_ifs; exacts [((T c o).w l1).mul l1 _, by simpa using (T c o).mul l1 0]).sub l1 ((T _ ((I c).2 o).1).mul l1 ((-1) ^ j)) i n e).2
      have h2 := ((((I c).2 o).2.d0 (α := -1) (β := β) L).sub L ((I _).2 (s2 c o)).2 i n e).2
      refine ⟨(T c o i n e).1, ?_⟩
      rw [ad, Function.iterate_succ_apply', ← ad]
      simp only [br, Pi.add_apply, Pi.smul_apply]
      rw [← (((I c).2 o).2 i n e).2, ← (T c o i n e).2, ← h1, ← h2, sub_zero, one_smul, ← map_sub, ← map_add]
      congr 1
      ext1 y
      have (f : PolynomialPowerSeries ℂ_[p]⟦X⟧) : a0 (-1) β ((-1) ^ j * f) = (-1) ^ j * a0 (-1) β f := by rcases neg_one_pow_eq_or (PolynomialPowerSeries ℂ_[p]⟦X⟧) j with u | u <;> simp [u]
      by_cases u : j = 0 <;> rcases b with rfl | rfl <;> simp only [u, j.succ_ne_zero, if_true, if_false, zero_add, one_ne_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Function.comp, smul_eq_mul, map_sub, map_zero, map_one, this, a0_aw_comm,
        pow_zero, one_mul, sub_zero, sub_self, zero_mul, zero_sub, neg_neg, one_smul, map_neg, Pi.neg_apply, pow_succ] <;> ring
  obtain ⟨i1, i2⟩ := I (k + 1) c
  obtain ⟨i2, i3⟩ := i2 o
  rw [i1]
  generalize (fun T => Θ ∘ T - T ∘ Θ - T)^[k + 1] Δ c = D at i2 i3
  have := w t ht tx a n.2.1 n.2.2 c (hE ▸ o) _ i3.ac (z u * z v * (z u)⁻¹ * (z v)⁻¹) (Subgroup.commutator_mem_commutator (Subgroup.mem_top (z u)) (Subgroup.mem_top (z v)))
  rw [if_neg k.succ_ne_zero, zero_sub, Pi.neg_apply, dvd_neg, Pi.smul_apply, smul_eq_mul, (isUnit_one.neg.pow _).dvd_mul_left] at this
  have c1 := (mem_planeCocycles_iff.1 i2).2
  have em := hE ▸ Ex_mul t n.1 n.2.2
  have c2 := c1 (z u * z v * (z u)⁻¹ * (z v)⁻¹) (z v * z u)
  have c3 := em (z u * z v * (z u)⁻¹ * (z v)⁻¹) (z v * z u)
  rw [show (z u * z v * (z u)⁻¹ * (z v)⁻¹) * (z v * z u) = z u * z v by simp [mul_assoc]] at c2 c3
  rw [em, em (z v), mul_comm (E (z v))] at c3
  have c4 : E (z u * z v * (z u)⁻¹ * (z v)⁻¹) = 1 := (IsUnit.mul_right_cancel (.mul (.of_mul_eq_one _ ((em _ (z u)⁻¹).symm.trans (by rw [mul_inv_cancel, ← hE, Ex_one t n.1 n.2.2]))) (.of_mul_eq_one _ ((em _ (z v)⁻¹).symm.trans (by rw [mul_inv_cancel, ← hE, Ex_one t n.1 n.2.2])))) (c3.symm.trans (one_mul _).symm))
  rw [c4, c1, c1 (z v)] at c2
  exact (show D (z u) * (E (z v) - 1) - D (z v) * (E (z u) - 1) = -D (z u * z v * (z u)⁻¹ * (z v)⁻¹) by linear_combination -c2).symm ▸ this.neg_right
end ProPGrothendieck.SO.F
