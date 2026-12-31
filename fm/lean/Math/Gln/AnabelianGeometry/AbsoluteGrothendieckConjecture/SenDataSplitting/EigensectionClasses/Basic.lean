import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SplittingStatement

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}

theorem eigensection_derivative_es (y : CC) : derivative (R := CC) (es y) = C y * es y := by
  ext n
  simp only [es, coeff_derivative, coeff_rescale, coeff_exp, coeff_C_mul, Nat.factorial_succ, one_div,
    map_inv₀, map_natCast, Nat.cast_mul]
  have h1 : ((n : CC) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : ((n.factorial : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  field_simp
  ring

theorem eigensection_es_ne_zero (y : CC) : es y ≠ 0 := (expSeriesUnit y).ne_zero

theorem eigensection_constantCoeff_es (y : CC) : constantCoeff (es y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [es, coeff_rescale]

theorem conv_of_fin (r : ℝ) (g : PowerSeries CC) (N : ℕ) (hg : ∀ n, N ≤ n → coeff n g = 0) : Conv r g := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [hg n hn]

structure holomorphicClosureProperties (β : (Fin h → ℤ_[p]) → CC) : Prop where
  zero : β 0 = 0
  add : ∀ a b, β (a + b) = β a + β b
  neg : ∀ a, β (-a) = -β a
  ops : ∀ r, 0 < r → ∀ f g, IsHolomorphicOverRadius β r f → IsHolomorphicOverRadius β r g → IsHolomorphicOverRadius β r (f + g) ∧ IsHolomorphicOverRadius β r (f * g) ∧
      IsHolomorphicOverRadius β r (derivative (R := CC) f)

theorem pointMap_padicInt_linear {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) :
    β 0 = 0 ∧ (∀ a b, β (a + b) = β a + β b) ∧ (∀ a, β (-a) = -β a) ∧
      ∀ (t : ℤ_[p]) a, β (t • a) = io (GaussFieldAbelConverse.zc p t) * β a := by
  refine ⟨by rw [hβ]; simp, fun a b => ?_, fun a => ?_, fun t a => ?_⟩
  · rw [hβ (a + b), hβ a, hβ b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
  · rw [hβ (-a), hβ a, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp
  · rw [hβ (t • a), hβ a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

variable {β : (Fin h → ℤ_[p]) → CC}

theorem holR_poly (h0 : β 0 = 0) (r : ℝ) (g : PowerSeries CC) (hg : Conv r g) : IsHolomorphicOverRadius β r g :=
  ⟨{0}, fun _ => g, by simp [h0, expSeries_zero₅], fun _ _ => hg⟩

theorem holR_C₂ (h0 : β 0 = 0) (r : ℝ) (c : CC) : IsHolomorphicOverRadius β r (C c) :=
  holR_poly h0 r _ (conv_of_fin r _ 1 fun n hn => by rw [coeff_C, if_neg (by omega)])

theorem holR_X (h0 : β 0 = 0) (r : ℝ) : IsHolomorphicOverRadius β r (X : PowerSeries CC) :=
  holR_poly h0 r _ (conv_of_fin r _ 2 fun n hn => by rw [coeff_X, if_neg (by omega)])

theorem eigensection_holR_es (r : ℝ) (a : Fin h → ℤ_[p]) : IsHolomorphicOverRadius β r (es (β a)) :=
  ⟨{a}, fun _ => 1, by simp, fun _ _ => conv_of_fin r _ 1 fun n hn => by rw [coeff_one, if_neg (by omega)]⟩

def holomorphicOnRadiusSubring (hc : holomorphicClosureProperties β) (r : ℝ) (hr : 0 < r) : Subring (PowerSeries CC) where
  carrier := {f | IsHolomorphicOverRadius β r f}
  mul_mem' := fun ha hb => (hc.ops r hr _ _ ha hb).2.1
  add_mem' := fun ha hb => (hc.ops r hr _ _ ha hb).1
  one_mem' := by simpa using holR_C₂ hc.zero r 1
  zero_mem' := by simpa using holR_C₂ hc.zero r 0
  neg_mem' := fun {a} ha => by
    simpa using (hc.ops r hr _ _ (holR_C₂ hc.zero r (-1)) ha).2.1

def holomorphicSubring (hc : holomorphicClosureProperties β) : Subring (PowerSeries CC) where
  carrier := {f | Hol β f}
  mul_mem' := fun ha hb r hr => (holomorphicOnRadiusSubring hc r hr).mul_mem (ha r hr) (hb r hr)
  add_mem' := fun ha hb r hr => (holomorphicOnRadiusSubring hc r hr).add_mem (ha r hr) (hb r hr)
  one_mem' := fun r hr => (holomorphicOnRadiusSubring hc r hr).one_mem
  zero_mem' := fun r hr => (holomorphicOnRadiusSubring hc r hr).zero_mem
  neg_mem' := fun ha r hr => (holomorphicOnRadiusSubring hc r hr).neg_mem (ha r hr)

theorem hol_C₂ (h0 : β 0 = 0) (c : CC) : Hol β (C c) := fun r _ => holR_C₂ h0 r c
theorem hol_X (h0 : β 0 = 0) : Hol β (X : PowerSeries CC) := fun r _ => holR_X h0 r
theorem eigensection_hol_es (a : Fin h → ℤ_[p]) : Hol β (es (β a)) := fun r _ => eigensection_holR_es r a
theorem hol_deriv (hc : holomorphicClosureProperties β) {f : PowerSeries CC} (hf : Hol β f) : Hol β (derivative (R := CC) f) :=
  fun r hr => (hc.ops r hr f f (hf r hr) (hf r hr)).2.2

theorem thetaOperator_add (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (v w : Fin R → PowerSeries CC) :
    ThetaConnection T (v + w) = ThetaConnection T v + ThetaConnection T w := by
  funext i
  simp only [ThetaConnection, Pi.add_apply, map_add, Matrix.mulVec_add]
  ring

theorem thetaOperator_smul₂ (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (f : PowerSeries CC)
    (w : Fin R → PowerSeries CC) (i : Fin R) :
    ThetaConnection T (f • w) i = X * derivative (R := CC) f * w i + f * ThetaConnection T w i := by
  simp only [ThetaConnection, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Matrix.mulVec_smul]
  ring

theorem thetaOperator_zero (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) : ThetaConnection T 0 = 0 := by
  funext i
  simp [ThetaConnection]

theorem thetaOperator_sum {ι : Type} (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (s : Finset ι)
    (w : ι → Fin R → PowerSeries CC) : ThetaConnection T (∑ j ∈ s, w j) = ∑ j ∈ s, ThetaConnection T (w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using thetaOperator_zero T
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, thetaOperator_add, ih]

def eigensectionSubmodule₃ (hc : holomorphicClosureProperties β) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (y : CC) :
    Submodule CC (Fin R → PowerSeries CC) where
  carrier := {v | IsEig β T y v}
  add_mem' := fun {a b} ha hb => ⟨fun i => (holomorphicSubring hc).add_mem (ha.1 i) (hb.1 i), fun i => by
    rw [thetaOperator_add, Pi.add_apply, ha.2, hb.2, Pi.add_apply, mul_add]⟩
  zero_mem' := ⟨fun _ => (holomorphicSubring hc).zero_mem, fun i => by simp [thetaOperator_zero]⟩
  smul_mem' := fun c v hv => by
    have e : c • v = (C c : PowerSeries CC) • v := by
      funext i
      simp [smul_eq_C_mul]
    rw [Set.mem_setOf_eq, e]
    exact ⟨fun i => (holomorphicSubring hc).mul_mem (hol_C₂ hc.zero c) (hv.1 i), fun i => by
      rw [thetaOperator_smul₂, hv.2]
      simp only [derivative_C, Pi.smul_apply, smul_eq_mul]
      ring⟩

theorem mem_Eig (hc : holomorphicClosureProperties β) (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (y : CC)
    (v : Fin R → PowerSeries CC) : v ∈ Eig β T y ↔ IsEig β T y v := by
  have : Eig β T y = eigensectionSubmodule₃ hc T y := Submodule.span_eq (eigensectionSubmodule₃ hc T y)
  rw [this]
  rfl

theorem isEig_es_smul (hc : holomorphicClosureProperties β) {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : CC}
    {w : Fin R → PowerSeries CC} (hw : IsEig β T x w) (a : Fin h → ℤ_[p]) :
    IsEig β T (x + β a) (es (β a) • w) :=
  ⟨fun i => (holomorphicSubring hc).mul_mem (eigensection_hol_es a) (hw.1 i), fun i => by
    rw [thetaOperator_smul₂, hw.2, eigensection_derivative_es]
    simp only [Pi.smul_apply, smul_eq_mul, map_add]
    ring⟩

theorem isEig_sub_mulVec_eq {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : CC} {w : Fin R → PowerSeries CC}
    (hw : IsEig β T x w) :
    w - T.mulVec w = (X : PowerSeries CC) • fun r => derivative (R := CC) (w r) - C x * w r := by
  funext i
  have h1 := hw.2 i
  simp only [ThetaConnection] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -h1

theorem exponentEqv_refl (hc : holomorphicClosureProperties β) (x : CC) : Eqv β x x := ⟨0, by rw [hc.zero, add_zero]⟩
theorem exponentEqv_symm (hc : holomorphicClosureProperties β) {x y : CC} (hxy : Eqv β x y) : Eqv β y x := by
  obtain ⟨a, rfl⟩ := hxy
  exact ⟨-a, by rw [hc.neg]; ring⟩
theorem exponentEqv_trans (hc : holomorphicClosureProperties β) {x y z : CC} (h1 : Eqv β x y) (h2 : Eqv β y z) : Eqv β x z := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  exact ⟨a + b, by rw [hc.add]; ring⟩

end
end AbsoluteGrothendieck.W71.Ch
