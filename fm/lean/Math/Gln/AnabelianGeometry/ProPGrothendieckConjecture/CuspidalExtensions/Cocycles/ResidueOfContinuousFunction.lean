import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles PowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem l2_one : binomialSeries ℤ_[p] (1 : ℤ_[p]) = 1 + X := by
  simpa using binomialSeries_nat (R := ℤ_[p]) (A := ℤ_[p]) 1
theorem l2_der (r : ℤ_[p]) : (1 + X) * PowerSeries.derivative (R := ℤ_[p]) (binomialSeries ℤ_[p] r) = C r * binomialSeries ℤ_[p] r := by
  have h : PowerSeries.derivative (R := ℤ_[p]) (binomialSeries ℤ_[p] r) = C r * binomialSeries ℤ_[p] (r - 1) := by
    ext n
    have := Ring.choose_smul_choose r (n := n + 1) (k := 1) (by omega)
    simp only [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_one] at this
    rw [coeff_derivative, coeff_C_mul, binomialSeries_coeff, binomialSeries_coeff, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← this]
    push_cast; ring
  have h2 : binomialSeries ℤ_[p] r = (1 + X) * binomialSeries ℤ_[p] (r - 1) := by
    rw [← l2_one, ← binomialSeries_add]; congr 1; ring
  rw [h, h2]; ring
theorem l2_dvd (r s : ℤ_[p]) : X ∣ binomialSeries ℤ_[p] r - binomialSeries ℤ_[p] s := by
  rw [X_dvd_iff]; simp
theorem l2_low (r s : ℤ_[p]) (f : ℤ_[p]⟦X⟧) (n j : ℕ) (h : ∀ i < n, coeff i f = 0) (hj : j ≤ n) :
    coeff j (binomialSeries ℤ_[p] r * f) = coeff j (binomialSeries ℤ_[p] s * f) := by
  have := mul_dvd_mul (l2_dvd r s) (X_pow_dvd_iff.2 h)
  rw [← pow_succ', X_pow_dvd_iff] at this
  have := this j (by omega)
  rwa [sub_mul, map_sub, sub_eq_zero] at this
section
variable {Y : Type} [TopologicalSpace Y]
def l2f (f : Y → ℤ_[p]) (hf : Continuous f) (k : ℕ) : LocallyConstant Y (ZMod (p ^ k)) :=
  ⟨fun x => PadicInt.toZModPow k (f x), (isLocallyConstant_toZModPow₉ k).comp_continuous hf⟩
theorem residueOfContinuousFunction_apply (f : Y → ℤ_[p]) (hf : Continuous f) (k : ℕ) (x : Y) : l2f f hf k x = PadicInt.toZModPow k (f x) := rfl
theorem l2_lift (m : TestFunctionFunctional p Y) (hm : IsPadicMeasure₂ m) (f : Y → ℤ_[p]) (hf : Continuous f) : ∃ x : ℤ_[p], ∀ k, PadicInt.toZModPow k x = m k (l2f f hf k) := by
  refine exists_padicInt_of_compatible_residues₂ _ fun k k' hk => ?_
  refine (hm.2 k' k (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))).toAddMonoidHom _ _ fun t => ?_).symm
  change _ = ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) _
  rw [residueOfContinuousFunction_apply, residueOfContinuousFunction_apply, ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ hk]
def measureLevelLinearMap (m : TestFunctionFunctional p Y) (hm : IsPadicMeasure₂ m) (k : ℕ) : LocallyConstant Y (ZMod (p ^ k)) →ₗ[ZMod (p ^ k)] ZMod (p ^ k) where
  toFun := m k
  map_add' := hm.1 k
  map_smul' r φ := hm.2 k k (AddMonoidHom.mulLeft r) φ _ fun _ => rfl
end
variable {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
theorem l2_lead (S : ProPSurfaceGroup p g 0 Q) (ε : Q → ℤ_[p]) (δ : Q → ℤ_[p]⟦X⟧) (m : ℕ) (hc : ∀ j, Continuous fun x => coeff j (δ x))
    (hδ : ∀ x y, ∀ j ≤ m, coeff j (δ (x * y)) = coeff j (δ x + binomialSeries ℤ_[p] (ε x) * δ y))
    (ha : ∀ i, ∀ j < m, coeff j (δ (S.a i)) = 0) (hb : ∀ i, ∀ j < m, coeff j (δ (S.b i)) = 0) :
    ∃ l : Q →ₜ* Multiplicative ℤ_[p], ∀ x, l x = ofAdd (coeff m (δ x)) := by
  have key : ∀ j ≤ m, (∀ x, ∀ i < j, coeff i (δ x) = 0) → ∃ l : Q →ₜ* Multiplicative ℤ_[p], ∀ x, l x = ofAdd (coeff j (δ x)) := by
    intro j hj h
    refine ⟨⟨MonoidHom.mk' (fun x => ofAdd (coeff j (δ x))) fun x y => ?_, continuous_ofAdd.comp (hc j)⟩, fun _ => rfl⟩
    rw [hδ x y j hj, map_add, l2_low _ 0 _ j j (h y) le_rfl, binomialSeries_zero, one_mul, ofAdd_add]
  have all : ∀ j ≤ m, ∀ x, ∀ i < j, coeff i (δ x) = 0 := by
    intro j
    induction j with
    | zero => intro _ _ i hi; omega
    | succ j ih =>
      intro hj x i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ih (by omega) x i hi
      obtain ⟨l, hl⟩ := key i (by omega) (ih (by omega))
      have := continuous_hom_ext_of_topological_generators S.dense l.toMonoidHom 1 l.continuous_toFun continuous_const (by
        rintro _ ((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
        · exact (hl _).trans (by rw [ha r i hj]; rfl)
        · exact (hl _).trans (by rw [hb r i hj]; rfl)
        · exact r.elim0)
      exact (hl x).symm.trans (DFunLike.congr_fun this x)
  exact key m le_rfl (all m le_rfl)
theorem l2_val (hDF : SurfaceDualityFormula) (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (e : Q →ₜ* Multiplicative ℤ_[p]) (hq : SameAbelianizationClass p q (S.a 0)) (ea : ∀ i, e (S.a i) = 1)
    (eb : ∀ i ≠ 0, e (S.b i) = 1) (eb0 : e (S.b 0) = ofAdd 1) (c : Q → TestFunctionFunctional p Q) (hc : IsCosetMeasureCocycle q c)
    (c1 : ∀ x k r, c x k (LocallyConstant.const _ r) = PadicInt.toZModPow k (toAdd (e x)) * r)
    (κ : Q → ℤ_[p]⟦X⟧) (kc : ∀ j, Continuous fun x => coeff j (κ x))
    (km : ∀ x y, κ (x * y) = κ x + binomialSeries ℤ_[p] (toAdd (e x)) * κ y) (ka : κ (S.a 0) = 0)
    (j : ℕ) (h : ∀ i < j + 1, coeff i (κ q) = 0) (k : ℕ) :
    c (S.a 0) k (l2f _ (kc j) k) = - PadicInt.toZModPow k (coeff (j + 1) (κ q)) := by
  have eq : e q = 1 := (hq e).trans (ea 0)
  have k1 : κ 1 = 0 := by simpa using km 1 1
  let Z : Q → Q → ℤ_[p] := fun y s => coeff (j + 1) (κ (y⁻¹ * s)) - coeff (j + 1) (κ s)
  have Zc' : Continuous fun y : Q × Q => Z y.1 y.2 := ((kc _).comp (by fun_prop)).sub ((kc _).comp continuous_snd)
  have Z1 : ∀ y w, Continuous fun s => Z y (w * s) := fun y w => Zc'.comp (f := fun s => (y, w * s)) (by fun_prop)
  have Z0 : ∀ y s, e y = 1 → Z y s = coeff (j + 1) (κ y⁻¹) := by
    intro y s hy
    simp [Z, km, hy]
  have H := hDF p g Q S q c k (fun y s => PadicInt.toZModPow k (Z y s))
    (fun i => - l2f _ (Z1 (dA S.a S.b i) (wa S.a S.b i)) k)
    (fun i => l2f _ (Z1 (dB S.a S.b i) (S.b i * (wa S.a S.b i)⁻¹ * dA S.a S.b i)⁻¹) k) hq hc
    ⟨(isLocallyConstant_toZModPow₉ k).comp_continuous Zc', fun x t => by
      refine congrArg (PadicInt.toZModPow k) ?_
      simp only [Z]
      rw [← mul_assoc, km _ q, km _ q, map_add, map_add, l2_low _ (toAdd (e t)) _ _ _ h le_rfl]; ring,
     fun x y t => by simp only [Z]; rw [← map_add, mul_inv_rev, mul_assoc]; congr 1; ring⟩
    (fun i t => ⟨by simp [residueOfContinuousFunction_apply], by rw [residueOfContinuousFunction_apply, inv_mul_cancel_left]⟩)
  have eB : ∀ i, e (dB S.a S.b i) = 1 := fun i => by simp [dB, ea]
  have hB : ∀ i, c (S.b i) k (l2f _ (Z1 (dB S.a S.b i) (S.b i * (wa S.a S.b i)⁻¹ * dA S.a S.b i)⁻¹) k) = 0 := by
    intro i
    have : l2f _ (Z1 (dB S.a S.b i) (S.b i * (wa S.a S.b i)⁻¹ * dA S.a S.b i)⁻¹) k =
        LocallyConstant.const _ (PadicInt.toZModPow k (coeff (j + 1) (κ (dB S.a S.b i)⁻¹))) := by
      ext s; rw [residueOfContinuousFunction_apply, Z0 _ _ (eB i)]; rfl
    rw [this, c1]
    by_cases hi : i = 0
    · subst hi
      have h1 : (dB S.a S.b 0)⁻¹ = (S.a 0 * S.b 0) * (S.a 0 * (S.a 0 * S.b 0)⁻¹) := by
        simp only [dB, Fin.val_zero, handlePrefix_zero]; group
      have h2 := km (S.a 0 * S.b 0) (S.a 0 * S.b 0)⁻¹
      rw [mul_inv_cancel, k1] at h2
      rw [h1, km, km (S.a 0) (_⁻¹), ka, ea, toAdd_one, binomialSeries_zero, zero_add, one_mul, ← h2]; simp
    · simp [eb i hi]
  rw [Finset.sum_eq_single 0, hB, add_zero, c1, eb0, Z0 _ _ eq] at H
  · have h1 : - l2f _ (Z1 (dA S.a S.b 0) (wa S.a S.b (0 : Fin (g + 2)))) k =
        - (LocallyConstant.const _ (PadicInt.toZModPow k (coeff (j + 1) (κ (dA S.a S.b 0)⁻¹))) + l2f _ (kc j) k) := by
      congr 1
      ext s
      have : e (dA S.a S.b 0)⁻¹ = ofAdd 1 := by simp [dA, ea, eb0, handlePrefix_zero]
      rw [LocallyConstant.add_apply, residueOfContinuousFunction_apply, residueOfContinuousFunction_apply, LocallyConstant.coe_const, Function.const_apply, ← map_add]
      simp only [Z, Fin.val_zero, handlePrefix_zero, one_mul]
      rw [km, this, toAdd_ofAdd, l2_one, add_mul, one_mul, map_add, map_add, coeff_succ_X_mul]
      congr 1; ring
    have h2 := km q q⁻¹
    rw [mul_inv_cancel, k1, eq, toAdd_one, binomialSeries_zero, one_mul] at h2
    rw [h1, eq_neg_of_add_eq_zero_right h2.symm] at H
    change measureLevelLinearMap _ (hc.1 _) k _ = _ at H
    rw [map_neg, map_add] at H
    change - (c _ k _ + c _ k _) = _ at H
    rw [c1, ea] at H
    simpa [neg_eq_iff_eq_neg] using H
  · intro i _ hi
    have : - l2f _ (Z1 (dA S.a S.b i) (wa S.a S.b i)) k =
        LocallyConstant.const _ (- PadicInt.toZModPow k (coeff (j + 1) (κ (dA S.a S.b i)⁻¹))) := by
      ext s; rw [LocallyConstant.neg_apply, residueOfContinuousFunction_apply, Z0 _ _ (by simp [dA, ea, eb i hi])]; rfl
    rw [hB, this, c1, ea]; simp
  · simp
theorem thL2 : SurfaceGroupBasicProperties → SurfaceDualityFormula → PowerSeriesCocycleLemma → L2 := by
  intro _ hDF hKP p _ g Q _ _ _ S q e hq ea eb eb0 c hc c1 cq
  have eq : e q = 1 := (hq e).trans (ea 0)
  have main : ∀ n, ∀ κ : Q → ℤ_[p]⟦X⟧, (∀ j, Continuous fun x => coeff j (κ x)) →
      (∀ x y, κ (x * y) = κ x + binomialSeries ℤ_[p] (toAdd (e x)) * κ y) → κ (S.a 0) = 0 → coeff n (κ q) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro κ kc km ka
    rcases n with _ | m
    · obtain ⟨l, hl⟩ := l2_lead S (fun x => toAdd (e x)) κ 0 kc (fun x y j _ => by rw [km]) (by simp) (by simp)
      have := hq l
      rw [hl, hl, ka, map_zero] at this
      exact ofAdd.injective this
    have h : ∀ i < m + 1, coeff i (κ q) = 0 := fun i hi => ih i hi κ kc km ka
    choose V hV using fun y j => l2_lift (c y) (hc.1 y) _ (kc j)
    have inv : ∀ j ≤ m, ∀ k t, l2f _ (kc j) k (t * q) = l2f _ (kc j) k t := by
      intro j hj k t
      rw [residueOfContinuousFunction_apply, residueOfContinuousFunction_apply, km, map_add, l2_low _ 0 _ _ j h (by omega), binomialSeries_zero, one_mul, h j (by omega), add_zero]
    have Vm : ∀ x y, ∀ j ≤ m, V (x * y) j = V x j + coeff j (κ x) * toAdd (e y) + coeff j (binomialSeries ℤ_[p] (toAdd (e x)) * mk (V y)) := by
      intro x y j hj
      refine PadicInt.ext_of_toZModPow.1 fun k => ?_
      rw [hV, hc.2.2 x y k _ (LocallyConstant.const _ (PadicInt.toZModPow k (coeff j (κ x))) + ∑ r ∈ Finset.HasAntidiagonal.antidiagonal j,
        PadicInt.toZModPow k (coeff r.1 (binomialSeries ℤ_[p] (toAdd (e x)))) • l2f _ (kc r.2) k) (inv j hj k), map_add, map_add, hV, add_assoc]
      · congr 1
        change measureLevelLinearMap _ (hc.1 _) k _ = _
        rw [map_add, map_sum, coeff_mul, map_sum, map_mul, mul_comm, ← c1]
        refine congrArg₂ _ rfl (Finset.sum_congr rfl fun r _ => ?_)
        rw [map_smul, map_mul, coeff_mk, hV]; rfl
      · intro t
        rw [residueOfContinuousFunction_apply, km, map_add, map_add, coeff_mul, map_sum, LocallyConstant.add_apply]
        congr 1
        change LocallyConstant.evalRingHom t _ = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [map_mul]; rfl
    let γ : Q → ℤ_[p]⟦X⟧ := fun x => mk (V x) - (C (toAdd (e x)) * κ x - (1 + X) * PowerSeries.derivative (R := ℤ_[p]) (κ x))
    have γc : ∀ j, Continuous fun x => coeff j (γ x) := by
      intro j
      have h1 : Continuous fun x => V x j := continuous_of_isLocallyConstant_toZModPow₂ _ fun k => by simpa only [hV] using hc.2.1 k _
      have h2 : Continuous fun x => toAdd (e x) := continuous_toAdd.comp e.continuous_toFun
      simp only [γ, map_sub, coeff_mk, coeff_C_mul, coeff_mul j (1 + X : ℤ_[p]⟦X⟧), coeff_derivative]
      exact h1.sub ((h2.mul (kc j)).sub (continuous_finsetSum _ fun r _ => continuous_const.mul ((kc _).mul continuous_const)))
    have γm : ∀ x y, ∀ j ≤ m, coeff j (γ (x * y)) = coeff j (γ x + binomialSeries ℤ_[p] (toAdd (e x)) * γ y) := by
      intro x y j hj
      have h1 : γ x + binomialSeries ℤ_[p] (toAdd (e x)) * γ y = γ (x * y) - mk (V (x * y)) +
          (mk (V x) + C (toAdd (e y)) * κ x + binomialSeries ℤ_[p] (toAdd (e x)) * mk (V y)) := by
        simp only [γ, km, map_mul e, toAdd_mul, map_add, Derivation.leibniz, smul_eq_mul]
        linear_combination (- κ y) * l2_der (toAdd (e x))
      rw [h1]
      simp only [map_add, map_sub, coeff_mk, coeff_C_mul, Vm x y j hj]
      ring
    have γa : ∀ j ≤ m, coeff j (γ (S.a 0)) = - coeff (j + 1) (κ q) := by
      intro j hj
      refine PadicInt.ext_of_toZModPow.1 fun k => ?_
      rw [map_neg, ← l2_val hDF S q e hq ea eb eb0 c hc c1 κ kc km ka j (fun i hi => h i (by omega)) k, ← hV]
      simp [γ, ka]
    have γq : coeff m (γ q) = coeff (m + 1) (κ q) * (m + 1) := by
      have h1 : V q m = 0 := by
        refine PadicInt.ext_of_toZModPow.1 fun k => ?_
        rw [hV, map_zero, cq k _ (inv m le_rfl k)]
        intro t
        rw [residueOfContinuousFunction_apply, residueOfContinuousFunction_apply, km, eq, toAdd_one, binomialSeries_zero, one_mul, map_add, h m (by omega), zero_add]
      have h2 := l2_low 1 0 (PowerSeries.derivative (R := ℤ_[p]) (κ q)) m m (fun i hi => by rw [coeff_derivative, h _ (by omega), zero_mul]) le_rfl
      rw [l2_one, binomialSeries_zero, one_mul, coeff_derivative] at h2
      simp [γ, h1, eq, h2]
    obtain ⟨κ', kc', km', ka', kb'⟩ := hKP p g Q S e (fun i => if i = 0 then 0 else γ (S.a i)) (fun i => γ (S.b i)) ea eb (by simp)
    have k0 : κ' (S.a 0) = 0 := by simpa using ka' 0
    obtain ⟨l, hl⟩ := l2_lead S (fun x => toAdd (e x)) (fun x => γ x - κ' x) m
      (fun j => by simp only [map_sub]; exact (γc j).sub (kc' j))
      (fun x y j hj => by rw [map_sub, γm x y j hj, km', ← map_sub]; congr 1; ring)
      (fun i j hj => by
        by_cases hi : i = 0
        · rw [hi, k0, sub_zero, γa j hj.le, h _ (by omega), neg_zero]
        · simp [ka', hi])
      (fun i j _ => by simp [kb'])
    have h3 := hq l
    rw [hl, hl] at h3
    have h4 := ofAdd.injective h3
    rw [k0, sub_zero, γa m le_rfl, map_sub, γq, ih m (by omega) κ' kc' km' k0] at h4
    have h5 : coeff (m + 1) (κ q) * ((m + 2 : ℕ) : ℤ_[p]) = 0 := by push_cast; linear_combination h4
    exact (mul_eq_zero.1 h5).resolve_right (Nat.cast_ne_zero.2 (by omega))
  intro κ kc km ka
  ext n
  rw [main n κ kc km ka, map_zero]
end ProPGrothendieck.CuspidalExtension
