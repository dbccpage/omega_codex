import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AsaiProductHolomorphy
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.SatakeBounds
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.UnitarityCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (one_lt_residueCard₁₁ cpow_pow residueCard_eq_pow_inertiaDeg₂ regroup)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem norm_hasProd_sq_le {ι : Type} (z e : ι → ℂ) (Z L : ℂ) (c : ι → ℝ) (C : ℝ) (hz : HasProd z Z) (he : HasProd e L)
    (hC : ∀ F : Finset ι, ∏ i ∈ F, c i ≤ C) (h : ∀ i, ‖z i‖ ^ 2 ≤ c i * ‖e i‖) : ‖Z‖ ^ 2 ≤ C * ‖L‖ := by
  have t1 : Tendsto (fun F : Finset ι => ‖∏ i ∈ F, z i‖ ^ 2) atTop (𝓝 (‖Z‖ ^ 2)) :=
    ((continuous_norm.tendsto Z).comp hz).pow 2
  have t2 : Tendsto (fun F : Finset ι => C * ‖∏ i ∈ F, e i‖) atTop (𝓝 (C * ‖L‖)) :=
    ((continuous_norm.tendsto L).comp he).const_mul C
  refine le_of_tendsto_of_tendsto' t1 t2 fun F => ?_
  rw [norm_prod, norm_prod, ← Finset.prod_pow]
  calc _ ≤ ∏ i ∈ F, (c i * ‖e i‖) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h i
    _ = (∏ i ∈ F, c i) * ∏ i ∈ F, ‖e i‖ := Finset.prod_mul_distrib
    _ ≤ _ := by gcongr; exact hC F
def HasUniquePlaceAbove (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : Prop := ∃ w, ov h v = {w}
theorem loc_ineq (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) (g : IsSplitOrInertPlace h σ v) {t : ℝ} (ht : 1 < t) :
    ‖(RankinSelbergTheory.eul (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v : ℂ) ^ (-(t : ℂ))))⁻¹‖ ^ 2 ≤
      Real.exp (3 * (if HasUniquePlaceAbove h v then (SymplecticTransfer.qv v : ℝ)⁻¹ else 0)) *
      ‖∏ w ∈ ov h v, (RankinSelbergTheory.eul (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv w : ℂ) ^ (-(t : ℂ))))⁻¹‖ := by
  obtain ⟨x, hx, x0, xq⟩ := qx v ht
  have q1 := one_lt_q v
  have q2 : (2 : ℝ) ≤ SymplecticTransfer.qv v := SymplecticTransfer.two_le_residueCard₃ v
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
  have hx1 : x ≤ (SymplecticTransfer.qv v : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ q0]; exact xq.le
  have x2 : x ≤ 1 / 2 := by nlinarith
  have el : ∀ y : ℝ, RankinSelbergTheory.eul (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) (y : ℂ) = ((1 - y : ℝ) : ℂ) := fun y => by simp [RankinSelbergTheory.eul]
  have p : 0 < 1 - x := by linarith
  rw [show ((SymplecticTransfer.qv v : ℂ) ^ (-(t : ℂ))) = (x : ℂ) from hx, el, norm_inv, Complex.norm_real, Real.norm_of_nonneg p.le]
  rcases g with ⟨w₁, w₂, ne, e, f1, f2, -⟩ | ⟨w, e, f, -⟩
  · have n : ¬ HasUniquePlaceAbove h v := by
      rintro ⟨w, e'⟩
      have a1 : w₁ ∈ ov h v := by rw [e]; simp
      have a2 : w₂ ∈ ov h v := by rw [e]; simp
      rw [e', Finset.mem_singleton] at a1 a2
      exact ne (a1.trans a2.symm)
    have m1 : w₁ ∈ ov h v := by rw [e]; simp
    have m2 : w₂ ∈ ov h v := by rw [e]; simp
    have e1 : SymplecticTransfer.qv w₁ = SymplecticTransfer.qv v := by
      have u := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m1
      rw [residueCard_eq_pow_inertiaDeg₂ h w₁, u, f1, pow_one]
    have e2 : SymplecticTransfer.qv w₂ = SymplecticTransfer.qv v := by
      have u := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m2
      rw [residueCard_eq_pow_inertiaDeg₂ h w₂, u, f2, pow_one]
    rw [if_neg n, e, Finset.prod_pair ne, e1, e2, show ((SymplecticTransfer.qv v : ℂ) ^ (-(t : ℂ))) = (x : ℂ) from hx, el, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg p.le]
    simp only [mul_zero, Real.exp_zero, one_mul]
    exact (pow_two _).le
  · have n : HasUniquePlaceAbove h v := ⟨w, e⟩
    have m1 : w ∈ ov h v := by rw [e]; simp
    have e1 : SymplecticTransfer.qv w = SymplecticTransfer.qv v ^ 2 := by
      have u := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m1
      rw [residueCard_eq_pow_inertiaDeg₂ h w, u, f]
    have e2 : ((SymplecticTransfer.qv w : ℂ)) ^ (-(t : ℂ)) = ((x ^ 2 : ℝ) : ℂ) := by
      rw [e1, cpow_pow _ q0 2 _, hx]; push_cast; rfl
    have p2 : 0 < 1 - x ^ 2 := by nlinarith
    rw [if_pos n, e, Finset.prod_singleton, e2, el, norm_inv, Complex.norm_real, Real.norm_of_nonneg p2.le]
    have a1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have a2 := AutomorphicTensorProduct.inv_le_exp x0.le x2
    have a3 : Real.exp (3 * x) ≤ Real.exp (3 * (SymplecticTransfer.qv v : ℝ)⁻¹) := Real.exp_le_exp.2 (by linarith)
    have a4 : (1 + x) * (1 - x)⁻¹ ≤ Real.exp (3 * x) := by
      have : Real.exp (3 * x) = Real.exp x * Real.exp (2 * x) := by rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul a1 a2 (by positivity) (Real.exp_pos _).le
    have a5 : ((1 - x)⁻¹) ^ 2 = (1 + x) * (1 - x)⁻¹ * (1 - x ^ 2)⁻¹ := by
      field_simp
      ring
    rw [a5]
    exact mul_le_mul_of_nonneg_right (a4.trans a3) (by positivity)
theorem simple_pole_sq_not_le_simple_pole (f₁ f₂ L₁ L₂ : ℂ → ℂ) (df₁ : Differentiable ℂ f₁) (df₂ : Differentiable ℂ f₂)
    (hf₁ : ∀ s : ℂ, 1 < s.re → f₁ s = (s - 1) * L₁ s) (hf₂ : ∀ s : ℂ, 1 < s.re → f₂ s = (s - 1) * L₂ s) (nz : f₁ 1 ≠ 0) (K : ℝ)
    (main : ∀ t : ℝ, 1 < t → ‖L₁ t‖ ^ 2 ≤ K * ‖L₂ t‖) (K0 : 0 ≤ K) : False := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 : ℝ) 2) (f := fun t : ℝ => f₂ (t : ℂ)) (df₂.continuous.comp Complex.continuous_ofReal).continuousOn
  have z := zero_of_bd (fun w => f₁ w ^ 2) 1 (K * B) (by
      simpa using (df₁.continuous.fun_pow 2).continuousAt) fun t h1 h2 => by
    have e1 := hf₁ t (by simpa)
    have e2 := hf₂ t (by simpa)
    have n : ‖(t : ℂ) - 1‖ = t - 1 := by
      rw [show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have b := hB t ⟨h1.le, by linarith⟩
    have b' : (t - 1) * ‖L₂ t‖ ≤ B := by
      rw [e2, norm_mul, n] at b
      exact b
    have c := main t h1
    have t1 : 0 < t - 1 := by linarith
    rw [e1, norm_pow, norm_mul, n, mul_pow]
    calc (t - 1) ^ 2 * ‖L₁ t‖ ^ 2 ≤ (t - 1) ^ 2 * (K * ‖L₂ t‖) := by gcongr
      _ = K * ((t - 1) * ‖L₂ t‖) * (t - 1) := by ring
      _ ≤ K * B * (t - 1) := by gcongr
  exact nz (pow_eq_zero_iff (two_ne_zero) |>.1 (by simpa using z))
theorem zeta_ex (I : In) (k : Fld) [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) : ∃ f L : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (RankinSelbergTheory.eul (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (L s)) ∧
    f 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re → f s = (s - 1) * L s := by
  obtain ⟨f₁, L₁, df₁, -, hL₁, nz₁, hf₁⟩ := (I.part k 1 1 (Hecke.one k).cusp (Hecke.one k).cusp S (fun _ _ => 1) (fun _ _ => 1)
    one_pos one_pos one_unit one_unit (fun v _ => one_hecke I.glob v) (fun v _ => one_hecke I.glob v)).2 0
    ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero, Hecke.one_dual]⟩
  refine ⟨f₁, L₁, df₁, hL₁, nz₁ 1 (by simp), fun s hs => ?_⟩
  have := hf₁ s hs
  simpa using this
theorem inert_div (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (S : Finset (AutomorphicTensorProduct.Pl k)) :
    ¬ Summable fun v : {v // v ∉ S} => if HasUniquePlaceAbove C.le v.1 then (SymplecticTransfer.qv v.1 : ℝ)⁻¹ else 0 := by
  intro hs
  let d : AutomorphicTensorProduct.Pl k → ℝ := fun v => if HasUniquePlaceAbove C.le v then (SymplecticTransfer.qv v : ℝ)⁻¹ else 0
  have d0 : ∀ v, 0 ≤ d v := fun v => by
    have := one_lt_q v
    simp only [d]; split_ifs <;> positivity
  have fin := Filter.eventually_cofinite.1 (eventually_goodPlace_quadratic hPl C)
  let S₀ : Finset (AutomorphicTensorProduct.Pl k) := S ∪ fin.toFinset
  have g : ∀ v ∉ S₀, IsSplitOrInertPlace C.le σ v := fun v hv => by
    by_contra c
    exact hv (Finset.mem_union_right _ (fin.mem_toFinset.2 c))
  have hs₀ : Summable fun v : {v // v ∉ S₀} => d v.1 :=
    hs.comp_injective (i := fun v : {v // v ∉ S₀} => (⟨v.1, fun m => v.2 (Finset.mem_union_left _ m)⟩ : {v // v ∉ S}))
      fun a b e => Subtype.ext (congrArg (fun x : {v // v ∉ S} => x.1) e)
  obtain ⟨f₁, L₁, df₁, hL₁, nz₁, hf₁⟩ := zeta_ex I k S₀
  obtain ⟨f₂, L₂, df₂, hL₂, -, hf₂⟩ := zeta_ex I k' (S₀.biUnion (ov C.le))
  refine simple_pole_sq_not_le_simple_pole f₁ f₂ L₁ L₂ df₁ df₂ hf₁ hf₂ nz₁ (Real.exp (3 * ∑' v : {v // v ∉ S₀}, d v.1)) (fun t ht => ?_) (Real.exp_pos _).le
  have h1 := hL₁ t (by simpa)
  have h2 := regroup C.le S₀ (fun w => (RankinSelbergTheory.eul (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv w : ℂ) ^ (-(t : ℂ))))⁻¹) _ (hL₂ t (by simpa))
  refine norm_hasProd_sq_le _ _ _ _ (fun v : {v // v ∉ S₀} => Real.exp (3 * d v.1)) _ h1 h2 (fun F => ?_) fun v => loc_ineq C.le v.1 (g v.1 v.2) ht
  rw [← Real.exp_sum, ← Finset.mul_sum]
  exact Real.exp_le_exp.2 (by linarith [hs₀.sum_le_tsum F fun v _ => d0 v.1])
end CMBaseChange
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex)
variable {k k' : Fld} [NumberField k] [NumberField k'] {σ : k' ≃+* k'}
theorem term_eq (q : ℝ) (m : ℕ) (z : ℂ) : (q : ℂ) ^ (-(((m : ℂ) + 1) * z)) = ((q : ℂ) ^ (-z)) ^ (m + 1) := by
  have : -(((m : ℂ) + 1) * z) = ((m + 1 : ℕ) : ℂ) * (-z) := by push_cast; ring
  rw [this, Complex.cpow_nat_mul]
theorem exp_of_local {P : Type} (q : P → ℝ) (c : P → ℕ → ℝ) (E : P → ℂ) (hq : ∀ v, 1 ≤ q v) (hc : ∀ v j, 0 ≤ c v j) (x₁ : ℝ)
    (hs : Summable (logEulerSeriesTerm q c x₁)) (z : ℂ) (hz : x₁ ≤ z.re)
    (loc : ∀ v, ∃ ρ : ℂ, HasSum (fun m : ℕ => (c v (m + 1) : ℂ) * ((q v : ℂ) ^ (-z)) ^ (m + 1) / ((m : ℂ) + 1)) ρ ∧ E v = Complex.exp ρ) :
    HasProd E (Complex.exp (∑' x, logEulerSeriesTermComplex q c z x)) := by
  have S : Summable (logEulerSeriesTermComplex q c z) := by
    refine Summable.of_norm ((DirichletSeriesPositivity.ser_mono hq hc hz hs).congr fun x => ?_)
    have q0 : 0 < q x.1 := by linarith [hq x.1]
    have e : ‖((x.2 : ℂ) + 1)‖ = (x.2 : ℝ) + 1 := by
      rw [show ((x.2 : ℂ) + 1) = (((x.2 : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [logEulerSeriesTermComplex, logEulerSeriesTerm, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.norm_real, Real.norm_of_nonneg (hc _ _), e]
    congr 3
    simp
  choose ρ h1 h2 using loc
  have e : ∀ v, HasSum (fun m : ℕ => logEulerSeriesTermComplex q c z (v, m)) (ρ v) := fun v => by
    convert h1 v using 2 with m
    simp only [logEulerSeriesTermComplex]
    rw [term_eq]
  have H := S.hasSum.prod_fiberwise e
  have := (Complex.continuous_exp.tendsto _).comp H
  rw [funext h2]
  refine this.congr fun F => ?_
  simp only [Function.comp, Complex.exp_sum]
def cc (t : Multiset ℂ) (b : Prop) (n : ℕ) : ℝ := if b ∧ Odd n then ‖pw t (2 * n)‖ ^ 2 else ‖pw t n‖ ^ 4
theorem cc_nonneg (t : Multiset ℂ) (b : Prop) (n : ℕ) : 0 ≤ cc t b n := by
  rw [cc]; split_ifs <;> positivity
theorem pw_tens_conj_eq_norm_sq (t : Multiset ℂ) (n : ℕ) : pw (tens t (t.map (starRingEnd ℂ))) n = ((‖pw t n‖ ^ 2 : ℝ) : ℂ) := by
  rw [powerSum_tensor₂, powerSum_map_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem powerSum_map_sq (T : Multiset ℂ) (n : ℕ) : pw (T.map (· ^ 2)) n = pw T (2 * n) := by
  simp [pw, Multiset.map_map, ← pow_mul]
theorem not_isInertPlace_of_two_places_above {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w₁ w₂} (ne : w₁ ≠ w₂) (e : ov h v = {w₁, w₂}) : ¬ HasUniquePlaceAbove h v := by
  rintro ⟨w, e'⟩
  have a1 : w₁ ∈ ov h v := by rw [e]; simp
  have a2 : w₂ ∈ ov h v := by rw [e]; simp
  rw [e', Finset.mem_singleton] at a1 a2
  exact ne (a1.trans a2.symm)
theorem tt_bd (t : Multiset ℂ) {r : ℝ} (ht : ∀ a ∈ t, ‖a‖ ≤ r) {a : ℂ} (ha : a ∈ tens t (t.map (starRingEnd ℂ))) : ‖a‖ ≤ r ^ 2 := by
  obtain ⟨b, hb, h2⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 h2
  obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
  rw [norm_mul, Complex.norm_conj, pow_two]
  exact mul_le_mul (ht b hb) (ht d hd) (norm_nonneg _) ((norm_nonneg _).trans (ht b hb))
theorem loc_log (h : k ≤ k') (Tm : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) (g : IsSplitOrInertPlace h σ v) (t : Multiset ℂ)
    (hT : ∀ w ∈ ov h v, Tm w = (tens t (t.map (starRingEnd ℂ))).map (· ^ fd h w)) {r : ℝ} (ht : ∀ a ∈ t, ‖a‖ ≤ r) (x : ℂ)
    (hx : r ^ 4 * ‖x‖ < 1) : ∃ ρ : ℂ, HasSum (fun m : ℕ => (cc t (HasUniquePlaceAbove h v) (m + 1) : ℂ) * x ^ (m + 1) / ((m : ℂ) + 1)) ρ ∧
      ((aE h Tm v).eval x)⁻¹ = Complex.exp ρ := by
  set T := tens t (t.map (starRingEnd ℂ)) with hTd
  have r0 : ∀ a ∈ T, ‖a‖ ≤ r ^ 2 := fun a ha => tt_bd t ht ha
  rcases g with ⟨w₁, w₂, ne, e, f1, f2, -⟩ | ⟨w, e, f, -⟩
  · have m1 : w₁ ∈ ov h v := by rw [e]; simp
    have m2 : w₂ ∈ ov h v := by rw [e]; simp
    have n := not_isInertPlace_of_two_places_above ne e
    rw [asaiFactor_split h _ v ne e, hT _ m1, hT _ m2, f1, f2]
    simp only [pow_one, Multiset.map_id']
    obtain ⟨ρ, s1, s2⟩ := eulerPolynomial_log (tens T T) x (fun a ha => by
      obtain ⟨b, hb, h2⟩ := Multiset.mem_bind.1 ha
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 h2
      have b1 := r0 b hb
      have b2 := r0 c hc
      have : ‖b * c‖ ≤ r ^ 4 := by
        rw [norm_mul, show r ^ 4 = r ^ 2 * r ^ 2 by ring]
        exact mul_le_mul b1 b2 (norm_nonneg _) ((norm_nonneg _).trans b1)
      rw [norm_mul]
      exact lt_of_le_of_lt (by gcongr) hx)
    refine ⟨ρ, ?_, s2⟩
    convert s1 using 2 with m
    rw [powerSum_tensor₂, hTd, pw_tens_conj_eq_norm_sq, cc, if_neg (fun c => n c.1)]
    push_cast; ring
  · have m1 : w ∈ ov h v := by rw [e]; simp
    rw [asaiFactor_of_unique_place h _ v e, hT _ m1, f]
    obtain ⟨ρ, s1, s2⟩ := asaiPolynomial_log (T.map (· ^ 2)) x (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      have : ‖b ^ 2‖ ≤ r ^ 4 := by
        rw [norm_pow, show r ^ 4 = (r ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (norm_nonneg _) (r0 b hb) 2
      rw [norm_mul]
      exact lt_of_le_of_lt (by gcongr) hx)
    refine ⟨ρ, ?_, s2⟩
    convert s1 using 2 with m
    have i : HasUniquePlaceAbove h v := ⟨w, e⟩
    congr 2
    rw [cA, cc]
    by_cases o : Odd (m + 1)
    · rw [if_pos ⟨i, o⟩, if_neg (Nat.not_even_iff_odd.2 o), powerSum_map_sq, hTd, pw_tens_conj_eq_norm_sq]
    · have ev := Nat.not_odd_iff_even.1 o
      rw [if_neg (fun c => o c.2), if_pos ev, powerSum_map_sq, Nat.two_mul_div_two_of_even ev, hTd, pw_tens_conj_eq_norm_sq]
      push_cast; ring
end CMBaseChange
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {k : Fld} [NumberField k]
set_option maxHeartbeats 1000000 in
theorem exponent_bound_of_eulerProduct_bounded (I : In) (B : Isob k) (S : Finset (AutomorphicTensorProduct.Pl k)) (hS : ∀ v ∉ S, ∀ π ∈ B, ((uu π).loc v).Sph) (s₁ C : ℝ)
    (hC : ∀ s : ℝ, s₁ < s → ∀ L, HasProd (fun v : {v // v ∉ S} =>
      ((eulerPolynomial₂ (tens (satI B v.1) ((satI B v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹) L → ‖L‖ ≤ C)
    (ρ₀ : CF k) (m₀ : ρ₀ ∈ B) : 1 - 2 * yy ρ₀ ≤ s₁ := by
  by_contra hlt
  push Not at hlt
  have hG := I.glob
  have hE := I.exp
  have hP := I.part
  obtain ⟨is, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : B.toEnumFinset => yy i.1.1) ⟨⟨(ρ₀, 0), BaseChangeAndInduction.UnitarityOfLifts.mem_enum B ρ₀ m₀⟩, Finset.mem_univ _⟩
  have hy : ∀ i : B.toEnumFinset, yy is.1.1 ≤ yy i.1.1 := fun i => hmin i (Finset.mem_univ _)
  set s0 : ℝ := 1 - 2 * yy is.1.1 with hs0
  have mB : ∀ i : B.toEnumFinset, i.1.1 ∈ B := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sA : ∀ i : B.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w (hS w hw _ (mB i))).1
  have sD : ∀ j : B.toEnumFinset, RankinSelbergTheory.Sat (uu j.1.1).dual S (sa hG (NormalisedDualForm j.1.1)) := fun j w hw =>
    (sa_spec hG (NormalisedDualForm j.1.1) w (BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG hE _ j.1.1.2 (unitaryNormalisation_unitary _) w (hS w hw _ (mB j))).1).1
  let a : B.toEnumFinset × B.toEnumFinset → ℂ := fun p => ((yy p.1.1.1 + yy p.2.1.1 : ℝ) : ℂ)
  choose F R dF dR nR nF pR H using fun p : B.toEnumFinset × B.toEnumFinset =>
    partial_lFunction_eq_entire_quotient hP (uu p.1.1.1) (uu p.2.1.1).dual S _ _ p.1.1.1.2 p.2.1.1.2 (unitaryNormalisation_unitary _) (unitaryNormalisation_unitary _).dual (sA p.1) (sD p.2) ((s0 : ℂ) + a p)
  let Φ : ℂ → ℂ := fun z => ∏ p, F p (z + a p) / R p (z + a p)
  let N : ℕ := ∑ p : B.toEnumFinset × B.toEnumFinset, od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 : ℂ) + a p)
  have N1 : 1 ≤ N := by
    have e : (s0 : ℂ) + a (is, is) = ((1 : ℝ) : ℂ) := by
      simp only [a, hs0]; push_cast; ring
    have := Finset.single_le_sum (f := fun p : B.toEnumFinset × B.toEnumFinset => od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 : ℂ) + a p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (is, is))
    simp only [e, BaseChangeAndInduction.UnitarityOfLifts.od_uu_dual_one_eq_one] at this
    exact this
  have a1 : ∀ p, 1 ≤ ((s0 : ℂ) + a p).re := fun p => by
    simp only [a, Complex.add_re, Complex.ofReal_re]
    linarith [hy p.1, hy p.2]
  have hs1 : s₁ < s0 := by
    have := hy ⟨(ρ₀, 0), BaseChangeAndInduction.UnitarityOfLifts.mem_enum B ρ₀ m₀⟩
    simp only at this
    rw [hs0]; linarith
  have C0 : ∀ s : ℝ, s0 < s → s < s0 + 1 → ‖Φ s‖ ≤ C * (s - s0) := fun s h1 h2 => by
    have ha : ∀ p, 1 < ((s : ℂ) + a p).re := fun p => by
      have := a1 p
      simp only [Complex.add_re, Complex.ofReal_re] at this ⊢
      linarith
    have L := hasProd_prod (s := Finset.univ) fun p _ => H p _ (ha p)
    have E : (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset × B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1.1) v.1) (sa hG (NormalisedDualForm p.2.1.1) v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-((s : ℂ) + a p))))⁻¹) =
        fun v : {v // v ∉ S} => ((eulerPolynomial₂ (tens (satI B v.1) ((satI B v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹ := by
      funext v
      rw [Finset.prod_inv_distrib, BaseChangeAndInduction.UnitarityOfLifts.eval_eulerFactor_isobaric_conj hG hE B v.1 (hS v.1 v.2) s, Fintype.prod_prod_type]
      congr 1
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      have e : (s : ℂ) + a (i, j) = s + yy i.1.1 + yy j.1.1 := by
        simp only [a]; push_cast; ring
      rw [e]
    have L' : HasProd (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset × B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1.1) v.1) (sa hG (NormalisedDualForm p.2.1.1) v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-((s : ℂ) + a p))))⁻¹) _ := L
    rw [E] at L'
    have bd := hC s (by linarith) _ L'
    have d0 : (0 : ℝ) < s - s0 := by linarith
    have d1 : ((s : ℂ) - s0) ≠ 0 := by exact_mod_cast d0.ne'
    have e : Φ s = (∏ p, F p (s + a p) / (((s : ℂ) + a p - ((s0 : ℂ) + a p)) ^ od (uu p.1.1.1) (uu p.2.1.1).dual ((s0 : ℂ) + a p) * R p (s + a p))) *
        ((s : ℂ) - s0) ^ N := by
      simp only [N, Φ]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have r0 := pR p _ (ha p)
      rw [add_sub_add_right_eq_sub]
      field_simp
    rw [e, norm_mul, norm_pow]
    have n1 : ‖(s : ℂ) - s0‖ = s - s0 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg d0.le]
    rw [n1]
    have C1 : 0 ≤ C := (norm_nonneg _).trans bd
    have p1 : (s - s0) ^ N ≤ s - s0 := by
      calc (s - s0) ^ N ≤ (s - s0) ^ 1 := pow_le_pow_of_le_one d0.le (by linarith) N1
        _ = s - s0 := pow_one _
    exact mul_le_mul bd p1 (by positivity) C1
  have cont : ContinuousAt Φ (s0 : ℂ) := by
    refine tendsto_finsetProd _ fun p _ => ?_
    exact ContinuousAt.div ((dF p).continuous.comp (continuous_id.add continuous_const)).continuousAt
      ((dR p).continuous.comp (continuous_id.add continuous_const)).continuousAt (nR p)
  have z := zero_of_bd Φ s0 C cont C0
  exact (Finset.prod_ne_zero_iff.2 fun p _ => div_ne_zero (nF p (a1 p)) (nR p)) z
end CMBaseChange
end
end
section
open Finset Filter Topology
noncomputable section
namespace CMBaseChange
open DirichletSeriesPositivity
theorem as_S1 {P : Type} (q : P → ℝ) (T : P → ℕ → ℂ) (δ N : ℝ) (hq : Places q) (tb : ∀ v j, ‖T v j‖ ≤ N * (q v ^ δ) ^ j)
    (hRS : ∀ s : ℝ, 1 < s → Summable fun v => ‖T v 1‖ ^ 2 * q v ^ (-s)) :
    ∀ s, max (1 + 2 * δ) (4 * δ + 1 / 2) < s → Summable (logEulerSeriesTerm q (fun v j => ‖T v j‖ ^ 4) s) := by
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq.1 v]
  have p4 : ∀ v, q v ^ (4 * δ) = (q v ^ δ) ^ 4 := fun v => by
    rw [mul_comm, Real.rpow_mul (q0 v).le]; exact_mod_cast Real.rpow_natCast _ 4
  intro s hs
  rw [max_lt_iff] at hs
  refine ser_summable hq (C := N ^ 4) (β := 4 * δ) (fun _ _ => by positivity) (fun v j => ?_) ?_ hs.2
  · rw [p4, ← pow_mul, mul_comm 4 j, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (tb v j) 4
  · refine ((hRS (s - 2 * δ) (by linarith [hs.1])).mul_left (N ^ 2)).of_nonneg_of_le
      (fun v => mul_nonneg (by positivity) (Real.rpow_pos_of_pos (q0 v) _).le) fun v => ?_
    have := q0 v
    have e : q v ^ (-(s - 2 * δ)) = (q v ^ δ) ^ 2 * q v ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul this.le, ← Real.rpow_add this]
      congr 1; push_cast; ring
    have b := pow_le_pow_left₀ (norm_nonneg _) (tb v 1) 2
    rw [e]
    calc _ = ‖T v 1‖ ^ 2 * (‖T v 1‖ ^ 2 * q v ^ (-s)) := by ring
      _ ≤ (N * (q v ^ δ) ^ 1) ^ 2 * (‖T v 1‖ ^ 2 * q v ^ (-s)) := by gcongr
      _ = _ := by ring
theorem as_end {P : Type} (q : P → ℝ) (t : P → Multiset ℂ) (δ : ℝ) (J : P → Prop) [DecidablePred J] (c1 : P → ℝ) (hq : Places q) (hδ : 0 < δ)
    (ht : ∀ v, (t v).card ≤ 5 ∧ Stable (t v) ∧ IsMaxMod (t v) (q v ^ δ))
    (S1 : Summable fun v => ‖trPow (t v) 1‖ ^ 4 * q v ^ (-(1 + 4 * δ))) (S2 : Summable fun v => c1 v * q v ^ (-(1 + 4 * δ)))
    (hc : ∀ v, J v → c1 v = ‖trPow (t v) 2‖ ^ 2) (c0 : ∀ v, 0 ≤ c1 v) : Summable fun v => if J v then (q v)⁻¹ else 0 := by
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq.1 v]
  have p4 : ∀ v, q v ^ (4 * δ) = (q v ^ δ) ^ 4 := fun v => by
    rw [mul_comm, Real.rpow_mul (q0 v).le]; exact_mod_cast Real.rpow_natCast _ 4
  have nn : ∀ v, 0 ≤ 64 * (‖trPow (t v) 1‖ ^ 4 * q v ^ (-(1 + 4 * δ)) + c1 v * q v ^ (-(1 + 4 * δ))) + 21 ^ δ⁻¹ * q v ^ (-(2 : ℝ)) := fun v => by
    have := q0 v
    have := c0 v
    positivity
  refine (((S1.add S2).mul_left 64).add ((hq.2.1 2 one_lt_two).mul_left (21 ^ δ⁻¹))).of_nonneg_of_le
    (fun v => ?_) fun v => ?_
  · have := q0 v
    split_ifs <;> positivity
  by_cases hJ : J v
  swap
  · rw [if_neg hJ]; exact nn v
  rw [if_pos hJ, hc v hJ]
  have := q0 v
  rcases le_total 21 (q v ^ δ) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have a := traceLower5 _ _ (ht v).1 (ht v).2.1 (ht v).2.2 h
    rw [Real.rpow_neg this.le, Real.rpow_add this, Real.rpow_one, p4, ← add_mul]
    have r0 : 0 < q v ^ δ := by positivity
    generalize q v ^ δ = r at *
    have b : (r ^ 2 / 8) ^ 2 ≤ ‖trPow (t v) 1‖ ^ 4 + ‖trPow (t v) 2‖ ^ 2 := by
      rcases le_max_iff.1 a with a | a
      · refine le_add_of_le_of_nonneg ((pow_le_pow_left₀ (by positivity) a 2).trans_eq ?_)
          (by positivity)
        ring
      · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity) a 2)
    calc (q v)⁻¹ = 64 * ((r ^ 2 / 8) ^ 2 * (q v * r ^ 4)⁻¹) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have a : q v ≤ 21 ^ δ⁻¹ := (Real.le_rpow_inv_iff_of_pos this.le (by norm_num) hδ).2 h
    calc (q v)⁻¹ = q v * q v ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg this.le, Real.rpow_two]; field_simp
      _ ≤ _ := by gcongr
end CMBaseChange
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation residueCard_eq_pow_inertiaDeg₂ cpow_pow)
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex trPow)
variable {k k' : Fld} [NumberField k] [NumberField k']
def G1 (π : CF k) (Y : Isob k) (δ : ℝ) (v : AutomorphicTensorProduct.Pl k) : Prop :=
  (π.f.loc v).Sph ∧ (∀ ρ ∈ Y, ((uu ρ).loc v).Sph) ∧
  satI Y v = tens (sat (π.f.loc v)) ((sat (π.f.loc v)).map (starRingEnd ℂ)) ∧
  (∀ α ∈ sat (π.f.loc v), ‖α‖ ≤ SymplecticTransfer.qv v ^ δ) ∧ (∃ α ∈ sat (π.f.loc v), ‖α‖ = SymplecticTransfer.qv v ^ δ) ∧
  (sat (π.f.loc v)).map (starRingEnd ℂ) = (sat (π.f.loc v)).map (·⁻¹)
theorem g1_ae [IsCMField k] (I : In) (F : Fl) (π : CF k) (u : π.f.Unitary) (Y : Isob k) (δ : ℝ) (hT : IsTensorAtGoodPlaces {π} (dualI {π}) Y)
    (hδ : ∀ v, Gd {π} v → Top {π} v δ) : ∀ᶠ v in cofinite, G1 π Y δ v := by
  have hG := I.glob
  have hE := I.exp
  have cc : ∀ v : AutomorphicTensorProduct.Pl k, cv (cv v) = v := fun v => ((F.split k k k (le_refl k) (le_refl k)).2.2.2.2.1 v).1
  have inj : Function.Injective (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := fun a b e => by rw [← cc a, ← cc b, e]
  have a1 := BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG π
  have a2 : ∀ᶠ v in cofinite, (π.f.loc (cv v)).Sph := inj.tendsto_cofinite.eventually a1
  have a3 : ∀ᶠ v in cofinite, ∀ ρ ∈ Y, ((uu ρ).loc v).Sph :=
    ((Filter.eventually_all_finset Y.toFinset).2 fun ρ _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U ρ)).mono fun v hv ρ hρ =>
      hv ρ (Multiset.mem_toFinset.2 hρ)
  filter_upwards [a1, a2, a3] with v s1 s2 s3
  have gX : Gd {π} v := ⟨isobaric_spherical_singleton_iff.2 s1, isobaric_spherical_singleton_iff.2 s2⟩
  have d1 := BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG hE π.f π.2 u v s1
  have d2 := BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG hE π.f π.2 u (cv v) s2
  have e1 : dualI ({π} : Isob k) = {cf π.f.dual π.2} := by simp [dualI]
  have gZ : Gd (dualI {π}) v := by
    rw [e1]; exact ⟨isobaric_spherical_singleton_iff.2 d1.1, isobaric_spherical_singleton_iff.2 d2.1⟩
  have c := BaseChangeAndInduction.UnitarityOfLifts.sat_conj hE π.f π.2 u v s1
  have t := (hT.2 v gX gZ).2
  have top := hδ v gX
  rw [e1, isobaric_satake_singleton, isobaric_satake_singleton] at t
  rw [Top, isobaric_satake_singleton] at top
  refine ⟨s1, s3, ?_, top.1, top.2, c⟩
  rw [t, c]
  exact congrArg _ d1.2
theorem st_places (I : In) (S : Finset (AutomorphicTensorProduct.Pl k)) : DirichletSeriesPositivity.Places fun v : {v // v ∉ S} => (SymplecticTransfer.qv v.1 : ℝ) := by
  refine ⟨fun v => SymplecticTransfer.two_le_residueCard₃ v.1, fun s hs => ?_, not_summable_q I k S⟩
  have J := (I.js k 1 (Hecke.one k).cusp S (fun _ _ => 1) one_pos one_unit (fun v _ => one_hecke I.glob v)).2 s hs
  have J1 := J.comp_injective (i := fun v : {v // v ∉ S} => ((v, 0) : {v // v ∉ S} × ℕ)) (fun a b e => (Prod.mk.inj e).1)
  refine J1.congr fun v => ?_
  simp
section
variable {π : CF k} {Y : Isob k} {δ : ℝ} {S : Finset (AutomorphicTensorProduct.Pl k)}
theorem st_card (I : In) (r5 : π.rk ≤ 5) {v : AutomorphicTensorProduct.Pl k} (s : (π.f.loc v).Sph) : (sat (π.f.loc v)).card ≤ 5 := by
  rw [(sa_spec I.glob π v s).2]; simpa [ms] using r5
theorem norm_tracePow_satake_le (I : In) (r5 : π.rk ≤ 5) {v : AutomorphicTensorProduct.Pl k} (g : G1 π Y δ v) (j : ℕ) : ‖trPow (sat (π.f.loc v)) j‖ ≤ 5 * (SymplecticTransfer.qv v ^ δ) ^ j := by
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith [one_lt_q v]
  refine (DirichletSeriesPositivity.norm_trPow_le _ _ j g.2.2.2.1).trans ?_
  have : ((sat (π.f.loc v)).card : ℝ) ≤ 5 := by exact_mod_cast st_card I r5 g.1
  gcongr
theorem st_S1 (I : In) (u : π.f.Unitary) (r5 : π.rk ≤ 5) (hS : ∀ v ∉ S, G1 π Y δ v) :
    ∀ s, max (1 + 2 * δ) (4 * δ + 1 / 2) < s → Summable (logEulerSeriesTerm (fun v : {v // v ∉ S} => (SymplecticTransfer.qv v.1 : ℝ))
      (fun v j => ‖trPow (sat (π.f.loc v.1)) j‖ ^ 4) s) := by
  have hG := I.glob
  refine as_S1 (fun v : {v // v ∉ S} => (SymplecticTransfer.qv v.1 : ℝ)) (fun v j => trPow (sat (π.f.loc v.1)) j) δ 5 (st_places I S)
    (fun v j => norm_tracePow_satake_le I r5 (hS v.1 v.2) j) fun s hs => ?_
  have sS : RankinSelbergTheory.Sat π.f S (sa hG π) := fun v hv => (sa_spec hG π v (hS v hv).1).1
  have J := (I.js k π.rk π.f S _ π.2 u sS).2 s hs
  have J1 := J.comp_injective (i := fun v : {v // v ∉ S} => ((v, 0) : {v // v ∉ S} × ℕ)) (fun a b e => (Prod.mk.inj e).1)
  refine J1.congr fun v => ?_
  have e : trPow (sat (π.f.loc v.1)) 1 = ∑ i, sa hG π v.1 i := by
    rw [(sa_spec hG π v.1 (hS v.1 v.2).1).2]
    show ((ms _).map (· ^ 1)).sum = _
    simp only [pow_one, Multiset.map_id']
    exact sum_multiset_of_tuple _
  simp [e]
theorem exponent_bound_rank_le_five (I : In) (u : π.f.Unitary) (r5 : π.rk ≤ 5) (hS : ∀ v ∉ S, G1 π Y δ v) {s₁ : ℝ}
    (h1 : max (1 + 2 * δ) (4 * δ + 1 / 2) < s₁) (ρ : CF k) (m : ρ ∈ Y) : 1 - 2 * yy ρ ≤ s₁ := by
  let q : {v // v ∉ S} → ℝ := fun v => (SymplecticTransfer.qv v.1 : ℝ)
  let c : {v // v ∉ S} → ℕ → ℝ := fun v j => ‖trPow (sat (π.f.loc v.1)) j‖ ^ 4
  have hD := st_S1 I u r5 hS s₁ h1
  have qp : ∀ v : AutomorphicTensorProduct.Pl k, (0 : ℝ) < SymplecticTransfer.qv v := fun v => by linarith [one_lt_q v]
  have D0 : ∀ x, 0 ≤ logEulerSeriesTerm q c s₁ x := fun x => by
    have := qp x.1.1
    simp only [logEulerSeriesTerm, q, c]
    positivity
  have h4 : 4 * δ < s₁ := by
    have := (max_lt_iff.1 h1).2
    linarith
  refine exponent_bound_of_eulerProduct_bounded I Y S (fun v hv => (hS v hv).2.1) s₁ (Real.exp (∑' p, logEulerSeriesTerm q c s₁ p)) (fun s hs L hL => ?_) ρ m
  have qc : ∀ v : AutomorphicTensorProduct.Pl k, (SymplecticTransfer.qv v : ℂ) ^ (-(s : ℂ)) = ((SymplecticTransfer.qv v ^ (-s) : ℝ) : ℂ) := fun v => by
    rw [Complex.ofReal_cpow (qp v).le]; push_cast; rfl
  have ex : ∀ v : {v // v ∉ S}, ∃ ρ : ℝ, HasSum (fun m : ℕ => ‖pw (satI Y v.1) (m + 1)‖ ^ 2 * (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) / ((m : ℝ) + 1)) ρ ∧
      ‖((eulerPolynomial₂ (tens (satI Y v.1) ((satI Y v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖ = Real.exp ρ := fun v => by
    rw [qc]
    refine eul_norm _ _ (Real.rpow_pos_of_pos (qp v.1) _).le fun a ha => ?_
    obtain ⟨-, -, e1, e2, -⟩ := hS v.1 v.2
    rw [e1] at ha
    have b := tt_bd _ e2 ha
    have q1 := one_lt_q v.1
    have p4 : (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * SymplecticTransfer.qv v.1 ^ (-s) < 1 := by
      have : (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * SymplecticTransfer.qv v.1 ^ (-s) = SymplecticTransfer.qv v.1 ^ (4 * δ - s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (qp _).le, ← Real.rpow_add (qp _), ← Real.rpow_add (qp _)]
        congr 1; push_cast; ring
      rw [this]
      exact Real.rpow_lt_one_of_one_lt_of_neg q1 (by linarith)
    have p0 := Real.rpow_pos_of_pos (qp v.1) (-s)
    calc _ ≤ (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * (SymplecticTransfer.qv v.1 ^ δ) ^ 2 * SymplecticTransfer.qv v.1 ^ (-s) := by
          rw [pow_two ‖a‖]; gcongr
      _ < 1 := p4
  choose ρ' r1 r2 using ex
  refine prod_le_of (logEulerSeriesTerm q c s₁) hD D0 _ _ ρ' r1 r2 (fun v m => ?_) hL
  obtain ⟨-, -, e1, -⟩ := hS v.1 v.2
  have hy : (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) ≤ SymplecticTransfer.qv v.1 ^ (-(((m : ℝ) + 1) * s₁)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (qp v.1).le]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_q v.1).le ?_
    push_cast
    have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    nlinarith
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [e1, pw_tens_conj_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [logEulerSeriesTerm, q, c]
  refine div_le_div_of_nonneg_right ?_ m0.le
  have e4 : (‖pw (sat (π.f.loc v.1)) (m + 1)‖ ^ 2) ^ 2 = ‖trPow (sat (π.f.loc v.1)) (m + 1)‖ ^ 4 := by
    rw [← pow_mul]; rfl
  rw [e4]
  exact mul_le_mul_of_nonneg_left hy (by positivity)
end
end CMBaseChange
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation residueCard_eq_pow_inertiaDeg₂ cpow_pow)
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex trPow)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def UnitaryBaseChangeMembers (Bρ : CF k → Isob k') (Y : Isob k) : Multiset (ℝ × CF k') := Y.bind fun ρ => (Bρ ρ).map fun ξ => (yy ρ, ξ)
theorem eventually_baseChange_satake_eq_map_pow (I : In) (h : k ≤ k') {Bρ : CF k → Isob k'} (hw : ∀ ρ, WBC h {U ρ} (Bρ ρ)) (Y : Isob k) :
    ∀ᶠ w in cofinite, (∀ ρ ∈ Y, ((uu ρ).loc (und h w)).Sph) → TM (UnitaryBaseChangeMembers Bρ Y) w = (satI Y (und h w)).map (· ^ fd h w) := by
  have hG := I.glob
  have hE := I.exp
  have H : ∀ ρ ∈ Y.toFinset, ∀ᶠ w in cofinite, satI (Bρ ρ) w = (satI {U ρ} (und h w)).map (· ^ fd h w) := fun ρ _ => hw ρ
  filter_upwards [(Filter.eventually_all_finset _).2 H] with w hw' hs
  rw [TM, UnitaryBaseChangeMembers, Multiset.bind_assoc, satI, Multiset.map_bind]
  refine Multiset.bind_congr fun ρ m => ?_
  have e := hw' ρ (Multiset.mem_toFinset.2 m)
  rw [isobaric_satake_singleton] at e
  have e2 : ((Bρ ρ).map fun ξ => (yy ρ, ξ)).bind (fun p => ShiftedSatakeFamily p w) = (satI (Bρ ρ) w).map (cq w (yy ρ) * ·) := by
    rw [Multiset.bind_map, satI, Multiset.map_bind]
    rfl
  rw [e2, e, (satake_eq_map_unitaryNormalisation hG hE ρ (und h w) (hs ρ m)).2, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, mul_pow]
  have q0 : (0 : ℝ) < SymplecticTransfer.qv (und h w) := by linarith [one_lt_q (und h w)]
  rw [cq, residueCard_eq_pow_inertiaDeg₂ h w, cpow_pow _ q0 _ _, mul_comm]
theorem st_c (I : In) (C : CycExt k k' 2 s σ η) {π : CF k} {Y : Isob k} {δ : ℝ} {S : Finset (AutomorphicTensorProduct.Pl k)} (r5 : π.rk ≤ 5)
    (hS : ∀ v ∉ S, G1 π Y δ v) (d0 : 0 < δ) (hg : ∀ v ∉ S, IsSplitOrInertPlace C.le σ v) (Tm : AutomorphicTensorProduct.Pl k' → Multiset ℂ)
    (hT : ∀ v ∉ S, ∀ w ∈ ov C.le v, Tm w = (satI Y v).map (· ^ fd C.le w)) (f : ℂ → ℂ) (x₀ s₁ : ℝ)
    (df : DifferentiableOn ℂ f {z | s₁ < z.re}) (h1 : s₁ < 1 + 4 * δ)
    (hf : ∀ z : ℂ, x₀ < z.re → HasProd (fun v : {v // v ∉ S} => (evq v.1 (aE C.le Tm v.1) z)⁻¹) (f z)) :
    Summable (logEulerSeriesTerm (fun v : {v // v ∉ S} => (SymplecticTransfer.qv v.1 : ℝ)) (fun v j => cc (sat (π.f.loc v.1)) (HasUniquePlaceAbove C.le v.1) j) (1 + 4 * δ)) := by
  let P := {v // v ∉ S}
  let q : P → ℝ := fun v => (SymplecticTransfer.qv v.1 : ℝ)
  let c : P → ℕ → ℝ := fun v j => cc (sat (π.f.loc v.1)) (HasUniquePlaceAbove C.le v.1) j
  have hq : DirichletSeriesPositivity.Places q := st_places I S
  have q1 : ∀ v, 1 ≤ q v := fun v => by linarith [hq.1 v]
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq.1 v]
  have c0 : ∀ v j, 0 ≤ c v j := fun v j => cc_nonneg _ _ _
  have p4 : ∀ v, q v ^ (4 * δ) = (q v ^ δ) ^ 4 := fun v => by
    rw [mul_comm, Real.rpow_mul (q0 v).le]; exact_mod_cast Real.rpow_natCast _ 4
  have tb : ∀ (v : P) j, ‖pw (sat (π.f.loc v.1)) j‖ ≤ 5 * (q v ^ δ) ^ j := fun v j => norm_tracePow_satake_le I r5 (hS v.1 v.2) j
  have cb : ∀ v j, c v j ≤ 625 * (q v ^ (4 * δ)) ^ j := fun v j => by
    have r1 : 1 ≤ q v ^ δ := Real.one_le_rpow (q1 v) d0.le
    have r0 : 0 ≤ (q v ^ δ) ^ j := by positivity
    rw [p4, ← pow_mul, mul_comm 4 j, pow_mul]
    simp only [c, cc]
    split_ifs
    · have := pow_le_pow_left₀ (norm_nonneg _) (tb v (2 * j)) 2
      refine this.trans ?_
      have e : (5 * (q v ^ δ) ^ (2 * j)) ^ 2 = 25 * ((q v ^ δ) ^ j) ^ 4 := by ring
      rw [e]
      have : 0 ≤ ((q v ^ δ) ^ j) ^ 4 := by positivity
      linarith
    · have := pow_le_pow_left₀ (norm_nonneg _) (tb v j) 4
      refine this.trans (le_of_eq ?_)
      ring
  set x₁ := max x₀ (4 * δ + 2) with hx₁
  have l1 : x₀ ≤ x₁ := le_max_left _ _
  have l2 : 4 * δ + 2 ≤ x₁ := le_max_right _ _
  have hsum : Summable (logEulerSeriesTerm q c x₁) := DirichletSeriesPositivity.ser_summable hq c0 cb (by
      refine ((hq.2.1 (x₁ - 4 * δ) (by linarith)).mul_left 625).of_nonneg_of_le
        (fun v => mul_nonneg (c0 _ _) (Real.rpow_pos_of_pos (q0 v) _).le) fun v => ?_
      have := q0 v
      rw [neg_sub, sub_eq_add_neg, Real.rpow_add this, ← mul_assoc]
      gcongr
      simpa using cb v 1) (by linarith)
  have id : ∀ z : ℂ, x₁ < z.re → Complex.exp (∑' x, logEulerSeriesTermComplex q c z x) = f z := fun z hz => by
    refine HasProd.unique (exp_of_local q c (fun v => (evq v.1 (aE C.le Tm v.1) z)⁻¹) q1 c0 x₁ hsum z hz.le fun v => ?_)
      (hf z (by linarith))
    obtain ⟨-, -, e1, e2, -⟩ := hS v.1 v.2
    refine loc_log C.le Tm v.1 (hg v.1 v.2) _ (fun w hw => ?_) e2 _ ?_
    · rw [hT v.1 v.2 w hw, e1]
    · have hq' := one_lt_q v.1
      rw [norm_q]
      have : (SymplecticTransfer.qv v.1 ^ δ) ^ 4 * SymplecticTransfer.qv v.1 ^ (-z.re) = SymplecticTransfer.qv v.1 ^ (4 * δ - z.re) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (q0 v).le, ← Real.rpow_add (q0 v)]
        congr 1; push_cast; ring
      rw [this]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq' (by linarith)
  exact DirichletSeriesPositivity.landauExp P q c f s₁ x₁ q1 c0 hsum df id (1 + 4 * δ) h1
end CMBaseChange
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation eventually_forall_placesOver₂)
open DirichletSeriesPositivity (logEulerSeriesTerm logEulerSeriesTermComplex trPow)
theorem del_pos (I : In) (F : Fl) (T : T1N) (H : AsH) {k : Fld} [NumberField k] [IsCMField k] (hb : Base k) (π : CF k) (u : π.f.Unitary)
    (r5 : π.rk ≤ 5) {δ : ℝ} (d0 : 0 < δ) (hδ : ∀ v, Gd {π} v → Top {π} v δ) : False := by
  have hPl := F.places
  obtain ⟨Y, hT⟩ := T k hb {π} (dualI {π})
  have g1 := g1_ae I F π u Y δ hT hδ
  have gal : GalOver k k := ⟨le_rfl, fun g hg x hx => (Gal k).mul_mem ((Gal k).mul_mem hg hx) ((Gal k).inv_mem hg)⟩
  obtain ⟨k', _, _, s, σ, ξ, C, ok, -, -, -⟩ := F.quad k k ∅ ∅ hb.1 inferInstance gal
  have ex : ∀ ρ : CF k, ∃ B : Isob k', AutomorphicTensorProduct.Unit B ∧ WBC C.le {U ρ} B := fun ρ => by
    obtain ⟨B, uB, wB, -⟩ := I.bc k k' 2 s σ ξ C Nat.prime_two hb.1 ok.1 {U ρ} (unit_one.2 (unitaryNormalisation_unitary ρ))
    exact ⟨B, uB, wB⟩
  choose Bρ uB wB using ex
  obtain ⟨s₁, m1, m2⟩ := exists_between
    (show max (1 + 2 * δ) (4 * δ + 1 / 2) < 1 + 4 * δ from max_lt (by linarith) (by linarith))
  have f1 := Filter.eventually_cofinite.1 g1
  have ub := exponent_bound_rank_le_five (S := f1.toFinset) I u r5 (fun v hv => by
    by_contra c
    exact hv (f1.mem_toFinset.2 c)) m1
  have hM : ∀ p ∈ UnitaryBaseChangeMembers Bρ Y, -p.1 ≤ (s₁ - 1) / 2 ∧ p.2.f.Unitary := fun p hp => by
    obtain ⟨ρ, m, h2⟩ := Multiset.mem_bind.1 hp
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 h2
    exact ⟨by have := ub ρ m; simp only; linarith, uB ρ x hx⟩
  obtain ⟨SC, hSC⟩ := as_cont I hPl H C (UnitaryBaseChangeMembers Bρ Y) hM
  have g2 : ∀ᶠ v in cofinite, G1 π Y δ v ∧ IsSplitOrInertPlace C.le σ v ∧ ∀ w ∈ ov C.le v, (∀ ρ ∈ Y, ((uu ρ).loc (und C.le w)).Sph) →
      TM (UnitaryBaseChangeMembers Bρ Y) w = (satI Y (und C.le w)).map (· ^ fd C.le w) :=
    g1.and ((eventually_goodPlace_quadratic hPl C).and (eventually_forall_placesOver₂ C.le (eventually_baseChange_satake_eq_map_pow I C.le wB Y)))
  have f2 := Filter.eventually_cofinite.1 g2
  let S₀ : Finset (AutomorphicTensorProduct.Pl k) := SC ∪ f2.toFinset
  have hS₀ : ∀ v ∉ S₀, G1 π Y δ v ∧ IsSplitOrInertPlace C.le σ v ∧ ∀ w ∈ ov C.le v, (∀ ρ ∈ Y, ((uu ρ).loc (und C.le w)).Sph) →
      TM (UnitaryBaseChangeMembers Bρ Y) w = (satI Y (und C.le w)).map (· ^ fd C.le w) := fun v hv => by
    by_contra c
    exact hv (Finset.mem_union_right _ (f2.mem_toFinset.2 c))
  have hS : ∀ v ∉ S₀, G1 π Y δ v := fun v hv => (hS₀ v hv).1
  obtain ⟨f, x₀, df, hf⟩ := hSC S₀ Finset.subset_union_left
  have e : 1 + 2 * ((s₁ - 1) / 2) = s₁ := by ring
  rw [e] at df
  have S2 := st_c I C r5 hS d0 (fun v hv => (hS₀ v hv).2.1) (TM (UnitaryBaseChangeMembers Bρ Y)) (fun v hv w hw => by
    have u' := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw
    have := (hS₀ v hv).2.2 w hw (by rw [u']; exact (hS v hv).2.1)
    rwa [u'] at this) f x₀ s₁ df m2 hf
  have S1 := st_S1 I u r5 hS (1 + 4 * δ) (m1.trans m2)
  refine inert_div I hPl C S₀ (as_end (fun v : {v // v ∉ S₀} => (SymplecticTransfer.qv v.1 : ℝ)) (fun v => sat (π.f.loc v.1)) δ (fun v => HasUniquePlaceAbove C.le v.1)
    (fun v => cc (sat (π.f.loc v.1)) (HasUniquePlaceAbove C.le v.1) 1) (st_places I S₀) d0 (fun v => ?_) (DirichletSeriesPositivity.ser_first S1) (DirichletSeriesPositivity.ser_first S2)
    (fun v i => ?_) fun v => cc_nonneg _ _ _)
  · obtain ⟨a1, -, -, a2, a3, a4⟩ := hS v.1 v.2
    refine ⟨st_card I r5 a1, ?_, a3, a2⟩
    show (sat (π.f.loc v.1)).map (fun α => ((starRingEnd ℂ) α)⁻¹) = _
    have := congrArg (Multiset.map (·⁻¹)) a4
    simpa [Multiset.map_map, Function.comp_def] using this
  · rw [cc, if_pos ⟨i, odd_one⟩]
    rfl
theorem temperedAlmostEverywhereRankFive_of_asai (I : In) (F : Fl) (T : T1N) (D : DelC) (H : AsH) : TemperedAlmostEverywhereRankFive := by
  intro k _ _ hb π u r5
  have cc : ∀ v : AutomorphicTensorProduct.Pl k, cv (cv v) = v := fun v => ((F.split k k k (le_refl k) (le_refl k)).2.2.2.2.1 v).1
  have hG := I.glob
  obtain ⟨δ, d0, hδ⟩ := D k hb {π} (by simpa [AutomorphicTensorProduct.Unit] using u) (by simp)
  rcases d0.eq_or_lt with rfl | dpos
  swap
  · exact (del_pos I F T H hb π u r5 dpos hδ).elim
  have f1 : {v : AutomorphicTensorProduct.Pl k | ¬ (π.f.loc v).Sph}.Finite := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π.f
  let B := f1.toFinset
  let S : Finset (AutomorphicTensorProduct.Pl k) := B ∪ B.image cv
  have a1 : ∀ v ∉ S, (π.f.loc v).Sph ∧ (π.f.loc (cv v)).Sph := fun v hv => by
    simp only [S, Finset.mem_union, not_or] at hv
    obtain ⟨h3, h4⟩ := hv
    refine ⟨?_, ?_⟩
    · by_contra c; exact h3 (f1.mem_toFinset.2 c)
    · by_contra c; exact h4 (Finset.mem_image.2 ⟨cv v, f1.mem_toFinset.2 c, cc v⟩)
  have top : ∀ v ∉ S, (∀ α ∈ sat (π.f.loc v), ‖α‖ ≤ SymplecticTransfer.qv v ^ (0 : ℝ)) := fun v hv => by
    have := hδ v ⟨fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).1,
      fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).2⟩
    simpa [Top, satI] using this.1
  have st : ∀ v ∉ S, (sat (π.f.loc v)).map (starRingEnd ℂ) = (sat (π.f.loc v)).map (·⁻¹) := fun v hv =>
    ((I.exp k _ π.f v π.2 u).1 (a1 v hv).1).2
  have sp : ∀ v ∉ S, HeckeM (π.f.loc v) (sa hG π v) ∧ sat (π.f.loc v) = ms (sa hG π v) := fun v hv =>
    sa_spec hG π v (a1 v hv).1
  have fin : ∀ v ∉ S, Tp {π} v := fun v hv => by
    refine ⟨fun ρ m => by rw [Multiset.mem_singleton.1 m]; exact (a1 v hv).1, fun α hα => ?_⟩
    have hα' : α ∈ sat (π.f.loc v) := by simpa [satI] using hα
    have b : ∀ a ∈ sat (π.f.loc v), ‖a‖ ≤ 1 := fun a ha => by simpa using top v hv a ha
    have nz : ∀ a ∈ sat (π.f.loc v), a ≠ 0 := fun a ha => by
      rw [(sp v hv).2] at ha
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
      exact RankinSelbergTheory.hecke_ne (sp v hv).1 i
    have m1 : (starRingEnd ℂ) α ∈ (sat (π.f.loc v)).map (·⁻¹) := st v hv ▸ Multiset.mem_map_of_mem _ hα'
    obtain ⟨β, hβ, eb⟩ := Multiset.mem_map.1 m1
    have e : ‖β‖⁻¹ = ‖α‖ := by
      have h5 := congrArg (fun z : ℂ => ‖z‖) eb
      simpa only [Complex.norm_conj, norm_inv] using h5
    have h1 := b α hα'
    have h2 := b β hβ
    have p : 0 < ‖β‖ := norm_pos_iff.2 (nz β hβ)
    have h3 : 1 ≤ ‖β‖⁻¹ := (one_le_inv₀ p).2 h2
    linarith
  refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => ?_)
  by_contra c
  exact hv (fin v c)
end CMBaseChange
end
end
