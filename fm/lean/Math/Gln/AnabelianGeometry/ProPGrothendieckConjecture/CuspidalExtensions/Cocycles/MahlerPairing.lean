import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Cocycles.ResidueOfContinuousFunction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles PowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem d2_mahler (k : ℕ) (φ : ℤ_[p] → ZMod (p ^ k)) (hφ : IsLocallyConstant φ) :
    ∃ (s : Finset ℕ) (a : ℕ → ZMod (p ^ k)), ∀ t, φ t = ∑ n ∈ s, a n * PadicInt.toZModPow k (Ring.choose t n) := by
  let f : C(ℤ_[p], ℤ_[p]) := ⟨fun t => ((φ t).val : ℤ_[p]), (hφ.comp fun r => (r.val : ℤ_[p])).continuous⟩
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  obtain ⟨s, hs⟩ := ((PadicInt.hasSum_mahler f).eventually (Metric.ball_mem_nhds f hp)).exists
  refine ⟨s, fun n => PadicInt.toZModPow k ((fwdDiff 1)^[n] f 0), fun t => ?_⟩
  have h1 := ((ContinuousMap.dist_apply_le_dist t).trans (Metric.mem_ball.1 hs).le)
  rw [dist_eq_norm, ← toZModPow_eq_iff_norm_sub_le₃] at h1
  have h2 : PadicInt.toZModPow k (f t) = φ t := by
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    change PadicInt.toZModPow k ((φ t).val : ℤ_[p]) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [← h2, ← h1, ContinuousMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [PadicInt.mahlerTerm_apply, mahler_apply, smul_eq_mul, map_mul, mul_comm]
variable {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
theorem d2_cont {Y : Type} [TopologicalSpace Y] (ε : Y → ℤ_[p]) (hε : Continuous ε) (κ : Y → ℤ_[p]⟦X⟧) (kc : ∀ j, Continuous fun x => coeff j (κ x)) (j : ℕ) :
    Continuous fun x => coeff j (binomialSeries ℤ_[p] (ε x) * κ x) := by
  simp only [coeff_mul, binomialSeries_coeff, smul_eq_mul, mul_one]
  exact continuous_finsetSum _ fun r _ => ((PadicInt.continuous_choose _).comp hε).mul (kc _)
def binomialCoeffTestFunction (e : Q →ₜ* Multiplicative ℤ_[p]) (j k : ℕ) (f : ℤ_[p]⟦X⟧) : LocallyConstant Q (ZMod (p ^ k)) :=
  l2f (fun s => coeff j (binomialSeries ℤ_[p] (- toAdd (e s)) * f))
    (d2_cont _ (continuous_toAdd.comp e.continuous_toFun).neg _ (fun _ => continuous_const) j) k
theorem binomialCoeffTestFunction_apply (e : Q →ₜ* Multiplicative ℤ_[p]) (j k : ℕ) (f : ℤ_[p]⟦X⟧) (s : Q) :
    binomialCoeffTestFunction e j k f s = PadicInt.toZModPow k (coeff j (binomialSeries ℤ_[p] (- toAdd (e s)) * f)) := rfl
theorem binomialCoeffTestFunction_zero (e : Q →ₜ* Multiplicative ℤ_[p]) (j k : ℕ) : binomialCoeffTestFunction e j k 0 = 0 := by
  ext s; simp [binomialCoeffTestFunction_apply]
theorem d2_pair (hDF : SurfaceDualityFormula) (S : ProPSurfaceGroup p (g + 2) 0 Q) (q : Q) (e : Q →ₜ* Multiplicative ℤ_[p]) (hq : SameAbelianizationClass p q (S.a 0)) (ea : ∀ i, e (S.a i) = 1)
    (eb : ∀ i ≠ 0, e (S.b i) = 1) (c : Q → TestFunctionFunctional p Q) (hc : IsCosetMeasureCocycle q c)
    (κ : Q → ℤ_[p]⟦X⟧) (kc : ∀ j, Continuous fun x => coeff j (κ x))
    (km : ∀ x y, κ (x * y) = κ x + binomialSeries ℤ_[p] (toAdd (e x)) * κ y) (ka : κ (S.a 0) = 0) (kq : κ q = 0) (j k : ℕ) :
    ∑ i, (c (S.a i) k (binomialCoeffTestFunction e j k (binomialSeries ℤ_[p] (- toAdd (e (S.b i))) * κ (S.b i))) + c (S.b i) k (binomialCoeffTestFunction e j k (- κ (S.a i)))) = 0 := by
  have eq : e q = 1 := (hq e).trans (ea 0)
  have k1 : κ 1 = 0 := by simpa using km 1 1
  have ki : ∀ x, κ x⁻¹ = - (binomialSeries ℤ_[p] (- toAdd (e x)) * κ x) := fun x => by
    have := km x⁻¹ x
    rw [inv_mul_cancel, k1, map_inv, toAdd_inv] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have kab : ∀ i (r : ℤ), binomialSeries ℤ_[p] (r * toAdd (e (S.b i))) * κ (S.a i) = κ (S.a i) := fun i r => by
    by_cases hi : i = 0
    · rw [hi, ka, mul_zero]
    · simp [eb i hi]
  have inv : ∀ r : ℤ_[p], binomialSeries ℤ_[p] r * binomialSeries ℤ_[p] (-r) = 1 := fun r => by
    rw [← binomialSeries_add, add_neg_cancel, binomialSeries_zero]
  have hw : ∀ i ≤ g + 2, e (wa S.a S.b i) = 1 ∧ κ (wa S.a S.b i) = 0 := by
    intro i
    induction i with
    | zero => intro _; simp [handlePrefix_zero, k1]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have := wa_succ_eq_mul_commutator S.a S.b ⟨i, hi⟩
      simp only at this
      rw [this]
      refine ⟨by simp [h1, ea], ?_⟩
      have h3 := kab ⟨i, hi⟩ 1
      simp only [km, ki, h1, h2, ea, map_mul, map_inv, toAdd_one, toAdd_mul, toAdd_inv, neg_zero, binomialSeries_zero, zero_add, add_zero, one_mul, Int.cast_one] at h3 ⊢
      linear_combination (-1) * h3 - κ (S.b ⟨i, hi⟩) * inv (toAdd (e (S.b ⟨i, hi⟩)))
  have H := hDF p g Q S q c k (fun y s => binomialCoeffTestFunction e j k (κ y) s)
    (fun i => binomialCoeffTestFunction e j k (binomialSeries ℤ_[p] (- toAdd (e (S.b i))) * κ (S.b i))) (fun i => binomialCoeffTestFunction e j k (- κ (S.a i))) hq hc
    ⟨(isLocallyConstant_toZModPow₉ k).comp_continuous (d2_cont (fun y : Q × Q => - toAdd (e y.2)) ((continuous_toAdd.comp e.continuous_toFun).neg.comp continuous_snd)
        (fun y => κ y.1) (fun j => (kc j).comp continuous_fst) j),
      fun x t => by simp [binomialCoeffTestFunction_apply, eq],
      fun x y t => by
        simp only [binomialCoeffTestFunction_apply]
        rw [← map_add, ← map_add, km, mul_add, ← mul_assoc, ← binomialSeries_add]
        simp⟩
    (fun i t => by
      obtain ⟨h1, h2⟩ := hw i i.2.le
      have h3 := kab i 1
      have h4 := kab i (-1)
      have hA : dA S.a S.b i = wa S.a S.b i * (S.a i * (S.b i)⁻¹ * (S.a i)⁻¹) * (wa S.a S.b i)⁻¹ := by rw [dA]; group
      have kA : κ (dA S.a S.b i) = - (binomialSeries ℤ_[p] (- toAdd (e (S.b i))) * κ (S.b i)) := by
        simp only [hA, km, ki, h1, h2, ea, map_mul, map_inv, toAdd_one, toAdd_mul, toAdd_inv, neg_zero, binomialSeries_zero, zero_add, add_zero, one_mul, mul_zero,
          Int.cast_one, Int.cast_neg, neg_mul] at h4 ⊢
        linear_combination (-1) * h4
      have kB : κ (dB S.a S.b i) = - κ (S.a i) := by
        simp only [dB, km, ki, h1, h2, ea, map_mul, map_inv, toAdd_one, toAdd_mul, toAdd_inv, neg_zero, binomialSeries_zero, zero_add, add_zero, one_mul, mul_zero,
          Int.cast_one] at h3 ⊢
        linear_combination (-1) * h3 - (κ (S.a i) + κ (S.b i)) * inv (toAdd (e (S.b i)))
      constructor
      · simp [binomialCoeffTestFunction_apply, kA, h1]
      · simp [binomialCoeffTestFunction_apply, kB, hA, h1, ea])
  rw [H]
  simp only [kq, binomialCoeffTestFunction_zero]
  exact neg_eq_zero.2 (map_zero (measureLevelLinearMap _ (hc.1 _) k))
theorem thD2 : SurfaceGroupBasicProperties → SurfaceDualityFormula → PowerSeriesCocycleLemma → E2 → L2 → D2 := by
  intro hKT hDF hKP hE2 hL2 p _ g Q _ _ _ S q e hq ea eb eb0
  obtain ⟨c, hc, c1⟩ := hE2 p g Q S q e hq ea eb eb0
  refine ⟨c, hc, c1, fun cq => ?_⟩
  have eq : e q = 1 := (hq e).trans (ea 0)
  have c0 : ∀ x k, c x k 0 = 0 := fun x k => map_zero (measureLevelLinearMap _ (hc.1 x) k)
  obtain ⟨β, hβ, -⟩ := (hKT.2.2.1 p).2.2 Q S.pro (S.b 0)
  have eβ : ∀ t, e (β t) = t := DFunLike.congr_fun (continuous_hom_padicInt_ext_one (e.toMonoidHom.comp β.toMonoidHom) (MonoidHom.id _)
    (e.continuous_toFun.comp β.continuous_toFun) continuous_id (by simpa [hβ] using eb0))
  have span : ∀ x k, (∀ j, c x k (binomialCoeffTestFunction e j k 1) = 0) → ∀ φ : LocallyConstant Q (ZMod (p ^ k)), (∀ s t, e s = e t → φ s = φ t) → c x k φ = 0 := by
    intro x k h φ hφ
    obtain ⟨s, a, ha⟩ := d2_mahler k (fun t => φ (β (ofAdd (-t)))) (φ.isLocallyConstant.comp_continuous (by fun_prop))
    have : φ = ∑ n ∈ s, a n • binomialCoeffTestFunction e n k 1 := by
      ext t
      change _ = LocallyConstant.evalRingHom t _
      rw [map_sum, hφ t (β (ofAdd (- - toAdd (e t)))) (by simp [eβ]), ha]
      refine Finset.sum_congr rfl fun n _ => ?_
      change _ = a n * binomialCoeffTestFunction e n k 1 t
      simp [binomialCoeffTestFunction_apply]
    change measureLevelLinearMap _ (hc.1 x) k φ = 0
    rw [this, map_sum]
    exact Finset.sum_eq_zero fun n _ => by rw [map_smul]; exact (congrArg _ (h n)).trans (smul_zero _)
  have ga : ∀ i k j, c (S.a i) k (binomialCoeffTestFunction e j k 1) = 0 := by
    intro i k j
    obtain ⟨κ, kc, km, ka, kb⟩ := hKP p g Q S e 0 (Pi.single i (binomialSeries ℤ_[p] (toAdd (e (S.b i))))) ea eb rfl
    have := d2_pair hDF S q e hq ea eb c hc κ kc km (ka 0) (hL2 p g Q S q e hq ea eb eb0 c hc c1 cq κ kc km (ka 0)) j k
    rw [Finset.sum_eq_single i (fun r _ hr => by simp [ka, kb, hr, binomialCoeffTestFunction_zero, c0]) (by simp)] at this
    simpa [ka, kb, binomialCoeffTestFunction_zero, c0, ← binomialSeries_add] using this
  have gb : ∀ i ≠ 0, ∀ k j, c (S.b i) k (binomialCoeffTestFunction e j k 1) = 0 := by
    intro i hi k j
    have h0 : (Pi.single i (-1) : Fin (g + 2) → ℤ_[p]⟦X⟧) 0 = 0 := by simp [hi.symm]
    obtain ⟨κ, kc, km, ka, kb⟩ := hKP p g Q S e (Pi.single i (-1)) 0 ea eb h0
    have := d2_pair hDF S q e hq ea eb c hc κ kc km ((ka 0).trans h0) (hL2 p g Q S q e hq ea eb eb0 c hc c1 cq κ kc km ((ka 0).trans h0)) j k
    rw [Finset.sum_eq_single i (fun r _ hr => by simp [ka, kb, hr, binomialCoeffTestFunction_zero, c0]) (by simp)] at this
    simpa [ka, kb, binomialCoeffTestFunction_zero, c0] using this
  have mul : ∀ x k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ s t, e s = e t → φ s = φ t) → ∃ ψ : LocallyConstant Q (ZMod (p ^ k)),
      (∀ s t, e s = e t → ψ s = ψ t) ∧ ∀ x' y, e x' = e x → c (x' * y) k φ = c x' k φ + c y k ψ := by
    intro x k φ hφ
    refine ⟨⟨fun t => φ (x * t), φ.isLocallyConstant.comp_continuous (by fun_prop)⟩, fun s t h => hφ _ _ (by simp [h]), fun x' y h => ?_⟩
    exact hc.2.2 x' y k φ _ (fun t => hφ _ _ (by simp [eq])) fun t => hφ _ _ (by simp [h])
  have one : ∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ s t, e s = e t → φ s = φ t) → c 1 k φ = 0 := by
    intro k φ hφ
    simpa using hc.2.2 1 1 k φ φ (fun t => hφ _ _ (by simp [eq])) (by simp)
  have key : ∀ x ∈ Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1)),
      ∀ k (φ : LocallyConstant Q (ZMod (p ^ k))), (∀ s t, e s = e t → φ s = φ t) → c x k φ = c (β (e x)) k φ := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      intro k φ hφ
      rcases hx with (⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩
      · rw [ea, map_one, one k φ hφ, span _ k (ga r k) φ hφ]
      · by_cases hr : r = 0
        · rw [hr, eb0, hβ]
        · rw [eb r hr, map_one, one k φ hφ, span _ k (gb r hr k) φ hφ]
      · exact r.elim0
    | one => simp
    | mul x y _ _ hx hy =>
      intro k φ hφ
      obtain ⟨ψ, hψ, h⟩ := mul x k φ hφ
      rw [map_mul, map_mul, h x y rfl, h _ _ (eβ _), hx k φ hφ, hy k ψ hψ]
    | inv x _ hx =>
      intro k φ hφ
      obtain ⟨ψ, hψ, h⟩ := mul x⁻¹ k φ hφ
      have h1 := h x⁻¹ x rfl
      have h2 := h (β (e x⁻¹)) (β (e x)) (eβ _)
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one] at h2
      rw [inv_mul_cancel, h2, hx k ψ hψ] at h1
      exact (add_right_cancel h1).symm
  intro x hx k φ hφ
  have := Continuous.ext_on S.dense (hc.2.1 k φ).continuous
    ((hc.2.1 k φ).continuous.comp (β.continuous_toFun.comp e.continuous_toFun)) fun y hy => key y hy k φ hφ
  refine (congrFun this x).trans ?_
  change c (β (e x)) k φ = 0
  rw [hx, map_one, one k φ hφ]
end ProPGrothendieck.CuspidalExtension
