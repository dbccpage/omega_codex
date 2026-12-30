import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField

open NumberField IsDedekindDomain RamanujanSelberg Complex Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.WhittakerExponentBound

namespace GeneralLinearForms.Proofs₂.GodementJacquetIsobaricProof

theorem q_pos {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero h0
  unfold q
  exact_mod_cast this

theorem rootMultiplicity_prod₂ {ι : Type} (s : Finset ι) (f : ι → ℂ[X]) (h : ∀ i ∈ s, f i ≠ 0) (t : ℂ) : (∏ i ∈ s, f i).rootMultiplicity t = ∑ i ∈ s, (f i).rootMultiplicity t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : f a ≠ 0 := h a (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ s, f i ≠ 0 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul (mul_ne_zero h1 (Finset.prod_ne_zero_iff.mpr h2)), ih h2]

theorem comp_ne {Q : ℂ[X]} (hQ : Q ≠ 0) {a : ℂ} (ha : a ≠ 0) : Q.comp (C a * X) ≠ 0 := by
  intro h
  apply hQ
  have : (Q.comp (C a * X)).comp (C a⁻¹ * X) = Q := by
    rw [comp_assoc]
    simp [← mul_assoc, ← C_mul, ha]
  rw [← this, h, zero_comp]

theorem rootMultiplicity_comp_C_mul_X₃ (P : ℂ[X]) {a : ℂ} (ha : a ≠ 0) (t : ℂ) : (P.comp (C a * X)).rootMultiplicity t = P.rootMultiplicity (a * t) := by
  have := rootMultiplicity_comp_C_mul_X_add_C P a 0 t (isUnit_iff_ne_zero.mpr ha)
  simpa using this

theorem rootMultiplicity_mul_prod_comp₃ {n : ℕ} (A : ℂ[X]) (hA : A ≠ 0) (P : Fin n → ℂ[X]) (hP : ∀ j, P j ≠ 0) (β : Fin n → ℂ) (hβ : ∀ j, β j ≠ 0) (t : ℂ) :
    A * ∏ j, (P j).comp (C (β j) * X) ≠ 0 ∧ (A * ∏ j, (P j).comp (C (β j) * X)).rootMultiplicity t = A.rootMultiplicity t + ∑ j, (P j).rootMultiplicity (β j * t) := by
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (P j).comp (C (β j) * X) ≠ 0 := fun j _ => comp_ne (hP j) (hβ j)
  have h2 := mul_ne_zero hA (Finset.prod_ne_zero_iff.mpr h1)
  refine ⟨h2, ?_⟩
  rw [rootMultiplicity_mul h2, rootMultiplicity_prod₂ _ _ h1]
  congr 1
  exact Finset.sum_congr rfl fun j _ => rootMultiplicity_comp_C_mul_X₃ _ (hβ j) t

theorem ev_big {n : ℕ} (A : ℂ[X]) (P : Fin n → ℂ[X]) (β : Fin n → ℂ) (T : ℂ) : (A * ∏ j, (P j).comp (C (β j) * X)).eval T = A.eval T * ∏ j, (P j).eval (β j * T) := by
  rw [eval_mul, eval_prod]
  simp [eval_comp]

lemma an {f : ℂ → ℂ} (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f Set.univ :=
  (hf.differentiableOn).analyticOnNhd isOpen_univ

lemma mul_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (f0 : f ≠ 0) (g0 : g ≠ 0) : (fun s => f s * g s) ≠ 0 := by
  intro h
  rcases (an hf).eq_zero_or_eq_zero_of_mul_eq_zero (an hg) (fun z _ => congrFun h z) isPreconnected_univ with h | h
  · exact f0 (funext fun z => h z (Set.mem_univ z))
  · exact g0 (funext fun z => h z (Set.mem_univ z))

lemma prod_ne {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (hd : ∀ i, Differentiable ℂ (f i)) (hn : ∀ i, f i ≠ 0) :
    Differentiable ℂ (fun z => ∏ i ∈ s, f i z) ∧ (fun z => ∏ i ∈ s, f i z) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun h => by simpa using congrFun h 0⟩
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact ⟨(hd a).mul ih.1, mul_ne (hd a) ih.1 (hn a) ih.2⟩

theorem eul_sum {ι : Type} (s : Finset ι) (m : ι → Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (∑ i ∈ s, m i) x = ∏ i ∈ s, eulerFactorPolynomial (m i) x := by
  induction s using Finset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    simp [eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add]

theorem eul_map (m : Multiset ℂ) (c x : ℂ) : eulerFactorPolynomial (m.map fun z => z * c) x = eulerFactorPolynomial m (c * x) := by
  simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp]
  congr 2; funext z; ring

theorem multiset_map_finset_sum₂₀ {ι : Type} (s : Finset ι) (m : ι → Multiset ℂ) (g : ℂ → ℂ) : (∑ i ∈ s, m i).map g = ∑ i ∈ s, (m i).map g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

theorem rpow_neg_mul_qs {k : Type} [Field k] [NumberField k] (u : Pl k) (x : ℝ) (s : ℂ) : (((q u) ^ (-x) : ℝ) : ℂ) * qs u s = qs u (s + x) := by
  have hq0 := q_pos u
  have hqc : (q u : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold qs
  rw [Complex.ofReal_cpow hq0.le, ← Complex.cpow_add _ _ hqc]
  congr 1; push_cast; ring

theorem main : NumberFieldPlaces.St_q1 → WhittakerExponentBound.GodementJacquetForDirichletTwists → WhittakerExponentBound.GodementJacquetTwistsIsobaric := by
  intro _ hgj k _ _ _ _ v M₀ T₀ Y a' o' hT₀ hvT hY hGs
  set S : Finset (Pl k) := insert v T₀ with hS
  let β : Fin Y.r → Sys k := fun i u => if h : u ∉ S then (hY u h).choose i else 0
  have hβ : ∀ u (h : u ∉ S), (∀ i, Sat u (Y.f i).φ (β i u)) ∧ a' u = ∑ i, (β i u).map fun w : ℂ => w * (q u ^ (-Y.x i) : ℝ) := by
    intro u h
    have := (hY u h).choose_spec
    simp only [β, dif_pos h]
    exact this
  have hq0 := q_pos v
  choose P Q A B j₀ hP hQ hdiv hT using fun i => hgj k v (Y.f i) M₀ T₀ (β i) (o' i) hT₀ hvT (fun u hu => (hβ u hu).1 i) (hGs i)
  have hc : ∀ i : Fin Y.r, (((q v) ^ (-Y.x i) : ℝ) : ℂ) ≠ 0 := fun i => by
    have : (0 : ℝ) < (q v) ^ (-Y.x i) := Real.rpow_pos_of_pos hq0 _
    exact_mod_cast this.ne'
  have bP := fun t => rootMultiplicity_mul_prod_comp₃ 1 one_ne_zero P hP (fun i => (((q v) ^ (-Y.x i) : ℝ) : ℂ)) hc t
  have bQ := fun t => rootMultiplicity_mul_prod_comp₃ 1 one_ne_zero Q hQ (fun i => (((q v) ^ (-Y.x i) : ℝ) : ℂ)) hc t
  refine ⟨_, _, fun s => ∏ i, A i (s + Y.x i), fun s => ∏ i, B i (s - Y.x i), Finset.univ.sup j₀, (bP 0).1, (bQ 0).1, fun z hz => ?_, ?_⟩
  · rw [(bP _).2, (bQ _).2]
    have e : ∀ i : Fin Y.r, (((q v) ^ (-Y.x i) : ℝ) : ℂ) * z⁻¹ = (z * (((q v) ^ Y.x i : ℝ) : ℂ))⁻¹ := fun i => by
      rw [Real.rpow_neg hq0.le, Complex.ofReal_inv, mul_inv, mul_comm]
    have hne : ∀ i : Fin Y.r, z * (((q v) ^ Y.x i : ℝ) : ℂ) ≠ 0 := fun i => by
      have : (0 : ℝ) < (q v) ^ Y.x i := Real.rpow_pos_of_pos hq0 _
      exact mul_ne_zero hz (by exact_mod_cast this.ne')
    have hs : ∑ i, o' i (z * (((q v) ^ Y.x i : ℝ) : ℂ)) = ∑ i, (((Q i).rootMultiplicity ((((q v) ^ (-Y.x i) : ℝ) : ℂ) * z⁻¹) : ℤ) - (P i).rootMultiplicity ((((q v) ^ (-Y.x i) : ℝ) : ℂ) * z⁻¹)) :=
      Finset.sum_congr rfl fun i _ => by rw [hdiv i _ (hne i), e]
    rw [hs, Finset.sum_sub_distrib]
    simp
  · intro j hj χ hχ
    choose Z c b σ dZ nZ hc0 hZ using fun i => hT i j ((Finset.le_sup (Finset.mem_univ i)).trans hj) χ hχ
    simp only [LR, iv] at hZ
    set e : Pl k → ℂ := DeepCharacters.dc χ with he
    set ζ : ℂ := DeepCharacters.dc χ v with hζ
    have hZZ := prod_ne Finset.univ (fun i s => Z i (s + Y.x i)) (fun i => (dZ i).comp (differentiable_id.add_const _)) (fun i h => nZ i (by
      funext s
      have := congrFun h (s - Y.x i)
      simpa using this))
    refine ⟨fun s => ∏ i, Z i (s + Y.x i), ∏ i, c i * exp (-(b i * Y.x i)), ∑ i, b i, ∑ i, (|σ i| + |Y.x i|), hZZ.1, hZZ.2,
      Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hc0 i) (exp_ne_zero _), fun s hs => ?_⟩
    have hle : ∀ i, |σ i| + |Y.x i| ≤ ∑ i, (|σ i| + |Y.x i|) := fun i =>
      Finset.single_le_sum (f := fun i => |σ i| + |Y.x i|) (fun _ _ => by positivity) (Finset.mem_univ i)
    have h1 : ∀ i, σ i < (s + Y.x i).re := fun i => by
      have := hle i
      have a1 := le_abs_self (σ i)
      have a2 := neg_abs_le (Y.x i)
      simp only [add_re, ofReal_re]; linarith
    have h2 : ∀ i, σ i < (s - Y.x i).re := fun i => by
      have := hle i
      have a1 := le_abs_self (σ i)
      have a2 := le_abs_self (Y.x i)
      simp only [sub_re, ofReal_re]; linarith
    choose L L0 hL hL0 g1 g10 using fun i => hZ i _ (h1 i)
    choose M0 M hM0 hM g20 g2 using fun i => hZ i _ (h2 i)
    refine ⟨∏ i, L i, ∏ i, M i, ?_, ?_, ?_, ?_⟩
    · have := hasProd_prod (s := Finset.univ) fun i _ => hL i
      unfold LR
      convert this using 2 with u
      have hu : u.1 ∉ S := u.2
      rw [(hβ u.1 hu).2, eul_sum, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [eul_map, ← rpow_neg_mul_qs]
      congr 2; ring
    · have := hasProd_prod (s := Finset.univ) fun i _ => hM i
      unfold LR
      convert this using 2 with u
      have hu : u.1 ∉ S := u.2
      have hqu := q_pos u.1
      unfold iv
      rw [(hβ u.1 hu).2, multiset_map_finset_sum₂₀, eul_sum, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have e1 : ((β i u.1).map fun w : ℂ => w * (q u.1 ^ (-Y.x i) : ℝ)).map (·⁻¹) = ((β i u.1).map (·⁻¹)).map fun w : ℂ => w * (q u.1 ^ (-(-Y.x i)) : ℝ) := by
        simp only [Multiset.map_map, Function.comp]
        congr 1; funext w
        rw [mul_inv, neg_neg, Real.rpow_neg hqu.le, Complex.ofReal_inv, inv_inv]
      rw [e1, eul_map]
      have e2 : (((q u.1) ^ (-(-Y.x i)) : ℝ) : ℂ) * ((e u.1)⁻¹ * qs u.1 s) = (e u.1)⁻¹ * qs u.1 (s - Y.x i) := by
        have := rpow_neg_mul_qs u.1 (-Y.x i) s
        rw [mul_left_comm, this]; congr 2; push_cast; ring
      rw [e2]
    · rw [ev_big, ev_big, eval_one, one_mul, one_mul]
      show (∏ j, _) * (∏ i, Z i (s + Y.x i)) = (∏ j, _) * (∏ i, A i (s + Y.x i)) * ∏ i, L i
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := g1 i
      rw [← rpow_neg_mul_qs] at this
      have e3 : (((q v) ^ (-Y.x i) : ℝ) : ℂ) * (ζ * qs v s) = ζ * ((((q v) ^ (-Y.x i) : ℝ) : ℂ) * qs v s) := by ring
      rw [e3]; exact this
    · have e4 : ∀ i, Z i (1 - s + Y.x i) = c i * exp (b i * (s - Y.x i)) * B i (s - Y.x i) * M i := fun i => by
        rw [← g2 i]; congr 1; ring
      simp only [e4]
      rw [Finset.sum_mul, exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : exp (b i * (s - Y.x i)) = exp (-(b i * Y.x i)) * exp (b i * s) := by
        rw [← exp_add]; congr 1; ring
      rw [this]; ring

end GeneralLinearForms.Proofs₂.GodementJacquetIsobaricProof
