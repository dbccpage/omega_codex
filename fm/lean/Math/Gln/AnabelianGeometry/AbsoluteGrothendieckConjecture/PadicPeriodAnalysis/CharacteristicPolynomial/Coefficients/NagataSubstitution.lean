import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Reduction.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

section Gen

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {n : ℕ}

def uniformRadiusWeight (r : ℝ) (t : Fin n →₀ ℕ) : ℝ := t.prod ((fun _ : Fin n => r) · ^ ·)

theorem uniformRadius_gaussNorm_one_le (r : ℝ) : polyradiusGaussNorm (fun _ : Fin n => r) (1 : MvPowerSeries (Fin n) C') ≤ 1 := by
  have := polyradiusGaussNorm_C (C' := C') (fun _ : Fin n => r) 1
  rw [map_one, norm_one] at this
  exact this.le

theorem isRestricted_and_gaussNorm_pow_le {r : ℝ} (hr : 0 < r) {x : MvPowerSeries (Fin n) C'}
    (hx : IsRestricted (fun _ => r) x) {b : ℝ} (hb : 0 ≤ b)
    (hxb : polyradiusGaussNorm (fun _ => r) x ≤ b) (k : ℕ) :
    IsRestricted (fun _ => r) (x ^ k) ∧ polyradiusGaussNorm (fun _ => r) (x ^ k) ≤ b ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨isRestricted_one _, uniformRadius_gaussNorm_one_le r⟩
  | succ k ih =>
    refine ⟨by rw [pow_succ]; exact isRestricted.mul _ ih.1 hx, ?_⟩
    rw [pow_succ, polyradiusGaussNorm_mul (fun _ => hr) ih.1 hx, pow_succ]
    exact mul_le_mul ih.2 hxb (polyradiusGaussNorm_nonneg _ _) (pow_nonneg hb _)

theorem gaussNorm_prod_pow_le_uniformRadiusWeight {r : ℝ} (hr : 0 < r) {v : Fin n → MvPowerSeries (Fin n) C'}
    (hvR : ∀ i, IsRestricted (fun _ => r) (v i)) (hvg : ∀ i, polyradiusGaussNorm (fun _ => r) (v i) ≤ r)
    (d : Fin n →₀ ℕ) :
    IsRestricted (fun _ => r) (d.prod fun s e => v s ^ e) ∧
      polyradiusGaussNorm (fun _ => r) (d.prod fun s e => v s ^ e) ≤ uniformRadiusWeight r d := by
  classical
  have key : ∀ s : Finset (Fin n), IsRestricted (fun _ => r) (∏ i ∈ s, v i ^ d i) ∧
      polyradiusGaussNorm (fun _ => r) (∏ i ∈ s, v i ^ d i) ≤ ∏ i ∈ s, r ^ d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ⟨isRestricted_one (R := C') (fun _ : Fin n => r), uniformRadius_gaussNorm_one_le (C' := C') r⟩
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hp := isRestricted_and_gaussNorm_pow_le hr (hvR i) hr.le (hvg i) (d i)
      refine ⟨isRestricted.mul _ hp.1 ih.1, ?_⟩
      rw [polyradiusGaussNorm_mul (fun _ => hr) hp.1 ih.1]
      exact mul_le_mul hp.2 ih.2 (polyradiusGaussNorm_nonneg _ _) (pow_nonneg hr.le _)
  exact key d.support

theorem isRestricted_and_gaussNorm_subst_le_via_tate {r : ℝ} (hr : 0 < r) {v : Fin n → MvPowerSeries (Fin n) C'}
    (hv0 : ∀ i, constantCoeff (v i) = 0)
    (hvR : ∀ i, IsRestricted (fun _ => r) (v i)) (hvg : ∀ i, polyradiusGaussNorm (fun _ => r) (v i) ≤ r)
    {f : MvPowerSeries (Fin n) C'} (hf : IsRestricted (fun _ => r) f) :
    IsRestricted (fun _ => r) (subst v f) ∧
      polyradiusGaussNorm (fun _ => r) (subst v f) ≤ polyradiusGaussNorm (fun _ => r) f := by
  classical
  have hs : HasSubst v := hasSubst_of_constantCoeff_zero hv0
  have Wpos : ∀ t : Fin n →₀ ℕ, 0 < uniformRadiusWeight r t := fun t => polyradius_prod_pow_pos₂ (fun _ => hr) t
  have hterm : ∀ d e, ‖coeff e (d.prod fun s e => v s ^ e)‖ * uniformRadiusWeight r e ≤ uniformRadiusWeight r d :=
    fun d e => (norm_coeff_mul_le_polyradiusGaussNorm (gaussNorm_prod_pow_le_uniformRadiusWeight hr hvR hvg d).1 e).trans (gaussNorm_prod_pow_le_uniformRadiusWeight hr hvR hvg d).2
  have hsum : ∀ e (B : ℝ), 0 ≤ B →
      (∀ d, ‖coeff d f‖ * (‖coeff e (d.prod fun s e => v s ^ e)‖ * uniformRadiusWeight r e) ≤ B) →
      ‖coeff e (subst v f)‖ * uniformRadiusWeight r e ≤ B := by
    intro e B hB h
    rw [← le_div_iff₀ (Wpos e), coeff_subst hs f e, finsum_eq_sum _ (coeff_subst_finite hs f e)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hB (Wpos e).le)
      fun d _ => ?_
    rw [smul_eq_mul, norm_mul, le_div_iff₀ (Wpos e), mul_assoc]
    exact h d
  have M0 : 0 ≤ polyradiusGaussNorm (fun _ : Fin n => r) f := polyradiusGaussNorm_nonneg _ f
  have hcf : ∀ d, ‖coeff d f‖ * uniformRadiusWeight r d ≤ polyradiusGaussNorm (fun _ : Fin n => r) f :=
    fun d => norm_coeff_mul_le_polyradiusGaussNorm hf d
  have hT : ∀ d e, ‖coeff d f‖ * (‖coeff e (d.prod fun s e => v s ^ e)‖ * uniformRadiusWeight r e) ≤
      ‖coeff d f‖ * uniformRadiusWeight r d := fun d e =>
    mul_le_mul_of_nonneg_left (hterm d e) (norm_nonneg _)
  refine ⟨?_, polyradiusGaussNorm_le_of_forall_le M0 fun e => hsum e _ M0 fun d => (hT d e).trans (hcf d)⟩
  show Tendsto (fun t => ‖coeff t (subst v f)‖ * uniformRadiusWeight r t) cofinite (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hf' : Tendsto (fun t => ‖coeff t f‖ * uniformRadiusWeight r t) cofinite (𝓝 0) := hf
  have hbad : {d | ¬ ‖coeff d f‖ * uniformRadiusWeight r d ≤ ε / 2}.Finite :=
    Filter.eventually_cofinite.mp (hf'.eventually (Iic_mem_nhds hε2))
  have hev : ∀ d ∈ {d | ¬ ‖coeff d f‖ * uniformRadiusWeight r d ≤ ε / 2}, ∀ᶠ e in cofinite,
      ‖coeff d f‖ * (‖coeff e (d.prod fun s e => v s ^ e)‖ * uniformRadiusWeight r e) ≤ ε / 2 := by
    intro d _
    have hd : Tendsto (fun e => ‖coeff e (d.prod fun s e => v s ^ e)‖ * uniformRadiusWeight r e) cofinite
        (𝓝 0) := (gaussNorm_prod_pow_le_uniformRadiusWeight hr hvR hvg d).1
    have ht := hd.const_mul ‖coeff d f‖
    rw [mul_zero] at ht
    exact ht.eventually (Iic_mem_nhds hε2)
  filter_upwards [(Filter.eventually_all_finite hbad).2 hev] with e he
  have hle : ‖coeff e (subst v f)‖ * uniformRadiusWeight r e ≤ ε / 2 := by
    refine hsum e _ hε2.le fun d => ?_
    by_cases hd : ‖coeff d f‖ * uniformRadiusWeight r d ≤ ε / 2
    · exact (hT d e).trans hd
    · exact he d hd
  have hnn : 0 ≤ ‖coeff e (subst v f)‖ * uniformRadiusWeight r e := mul_nonneg (norm_nonneg _) (Wpos e).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end Gen

section Sub

def nagataSeriesVars {R : Type*} [CommRing R] {g : ℕ} (N : Fin g → ℕ) (s : Fin g → R) :
    Fin (g + 1) → MvPowerSeries (Fin (g + 1)) R :=
  Fin.cases (X 0) (fun j => X j.succ + C (s j) * X 0 ^ N j)

variable {R : Type*} [CommRing R] {g : ℕ}

theorem nagataSeriesVars_zero (N : Fin g → ℕ) (s : Fin g → R) : nagataSeriesVars N s 0 = X 0 := by
  simp [nagataSeriesVars]

theorem nagataSeriesVars_succ (N : Fin g → ℕ) (s : Fin g → R) (j : Fin g) :
    nagataSeriesVars N s j.succ = X j.succ + C (s j) * X 0 ^ N j := by
  simp [nagataSeriesVars]

theorem nagataSeriesVars_cc {N : Fin g → ℕ} (hN : ∀ i, 1 ≤ N i) (s : Fin g → R) (i : Fin (g + 1)) :
    constantCoeff (nagataSeriesVars N s i) = 0 := by
  cases i using Fin.cases with
  | zero => simp [nagataSeriesVars_zero]
  | succ j => simp [nagataSeriesVars_succ, zero_pow (Nat.one_le_iff_ne_zero.mp (hN j))]

theorem nagataSeriesVars_has {N : Fin g → ℕ} (hN : ∀ i, 1 ≤ N i) (s : Fin g → R) :
    HasSubst (nagataSeriesVars N s) :=
  hasSubst_of_constantCoeff_zero (nagataSeriesVars_cc hN s)

theorem nagataSeriesVars_inv {N : Fin g → ℕ} (hN : ∀ i, 1 ≤ N i) (s : Fin g → R)
    (f : MvPowerSeries (Fin (g + 1)) R) :
    subst (nagataSeriesVars N (-s)) (subst (nagataSeriesVars N s) f) = f := by
  have hb := nagataSeriesVars_has hN (-s)
  rw [subst_comp_subst_apply (nagataSeriesVars_has hN s) hb]
  have : (fun i => subst (nagataSeriesVars N (-s)) (nagataSeriesVars N s i)) = X := by
    funext i
    cases i using Fin.cases with
    | zero => rw [nagataSeriesVars_zero, subst_X hb, nagataSeriesVars_zero]
    | succ j =>
      rw [nagataSeriesVars_succ, subst_add hb, subst_mul hb, subst_pow hb, subst_X hb, subst_X hb,
        subst_C, nagataSeriesVars_succ, nagataSeriesVars_zero, Pi.neg_apply, map_neg]
      ring
  rw [this, subst_self]
  rfl

theorem nagataSeriesVars_map {R' : Type*} [CommRing R'] (φ : R →+* R') (N : Fin g → ℕ) :
    (fun i => map φ (nagataSeriesVars N (fun _ => (1 : R)) i)) = nagataSeriesVars N (fun _ => (1 : R')) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [nagataSeriesVars_zero]
  | succ j => simp [nagataSeriesVars_succ]

end Sub

section Tau

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem nagataSeriesVars_tate {r : ℝ} (hr : 0 < r) (N : Fin g → ℕ) (s : Fin g → C')
    (hs : ∀ j, ‖s j‖ * r ^ N j ≤ r) (i : Fin (g + 1)) :
    IsRestricted (fun _ => r) (nagataSeriesVars N s i) ∧ polyradiusGaussNorm (fun _ => r) (nagataSeriesVars N s i) ≤ r := by
  have hX : ∀ k : Fin (g + 1), IsRestricted (fun _ => r) (X k : MvPowerSeries (Fin (g + 1)) C') :=
    fun k => by rw [MvPowerSeries.X_def]; exact isRestricted_monomial _ _ _
  have hXg : ∀ k : Fin (g + 1), polyradiusGaussNorm (fun _ => r) (X k : MvPowerSeries (Fin (g + 1)) C') ≤ r :=
    fun k => (polyradiusGaussNorm_X (fun _ => hr) k).le
  cases i using Fin.cases with
  | zero => rw [nagataSeriesVars_zero]; exact ⟨hX 0, hXg 0⟩
  | succ j =>
    rw [nagataSeriesVars_succ]
    have hp := isRestricted_and_gaussNorm_pow_le hr (hX 0) hr.le (hXg 0) (N j)
    have hCm : IsRestricted (fun _ => r) (C (s j) * X 0 ^ N j : MvPowerSeries (Fin (g + 1)) C') :=
      isRestricted.mul _ (isRestricted_C _ _) hp.1
    refine ⟨isRestricted.add _ (hX _) hCm, ?_⟩
    refine (polyradiusGaussNorm_add_le_max (fun _ => hr) (hX _) hCm).trans (max_le (hXg _) ?_)
    rw [polyradiusGaussNorm_mul (fun _ => hr) (isRestricted_C _ _) hp.1, polyradiusGaussNorm_C]
    exact (mul_le_mul_of_nonneg_left hp.2 (norm_nonneg _)).trans (hs j)

theorem neg_hs {r : ℝ} {N : Fin g → ℕ} {s : Fin g → C'} (hs : ∀ j, ‖s j‖ * r ^ N j ≤ r) :
    ∀ j, ‖(-s) j‖ * r ^ N j ≤ r := fun j => by simpa [Pi.neg_apply, norm_neg] using hs j

theorem sub_tate {r : ℝ} (hr : 0 < r) {N : Fin g → ℕ} (hN : ∀ i, 1 ≤ N i)
    {s : Fin g → C'} (hs : ∀ j, ‖s j‖ * r ^ N j ≤ r) {f : MvPowerSeries (Fin (g + 1)) C'}
    (hf : IsRestricted (fun _ => r) f) :
    IsRestricted (fun _ => r) (subst (nagataSeriesVars N s) f) ∧
      polyradiusGaussNorm (fun _ => r) (subst (nagataSeriesVars N s) f) ≤ polyradiusGaussNorm (fun _ => r) f :=
  isRestricted_and_gaussNorm_subst_le_via_tate hr (nagataSeriesVars_cc hN s) (fun i => (nagataSeriesVars_tate hr N s hs i).1)
    (fun i => (nagataSeriesVars_tate hr N s hs i).2) hf

def tateNagataAut {r : ℝ} (hr : 0 < r) {N : Fin g → ℕ} (hN : ∀ i, 1 ≤ N i) (s : Fin g → C')
    (hs : ∀ j, ‖s j‖ * r ^ N j ≤ r) :
    polyradiusTateAlgebra C' (g + 1) (fun _ => r) ≃+* polyradiusTateAlgebra C' (g + 1) (fun _ => r) where
  toFun f := ⟨subst (nagataSeriesVars N s) (f : MvPowerSeries (Fin (g + 1)) C'), (sub_tate hr hN hs f.2).1⟩
  invFun f := ⟨subst (nagataSeriesVars N (-s)) (f : MvPowerSeries (Fin (g + 1)) C'),
    (sub_tate hr hN (neg_hs hs) f.2).1⟩
  left_inv f := Subtype.ext (nagataSeriesVars_inv hN s f)
  right_inv f := Subtype.ext (by
    have := nagataSeriesVars_inv hN (-s) (f : MvPowerSeries (Fin (g + 1)) C')
    rwa [neg_neg] at this)
  map_mul' f h := Subtype.ext (subst_mul (nagataSeriesVars_has hN s) _ _)
  map_add' f h := Subtype.ext (subst_add (nagataSeriesVars_has hN s) _ _)

theorem tateNagataAut_coe {r : ℝ} (hr : 0 < r) {N : Fin g → ℕ} (hN : ∀ i, 1 ≤ N i) (s : Fin g → C')
    (hs : ∀ j, ‖s j‖ * r ^ N j ≤ r) (f : polyradiusTateAlgebra C' (g + 1) (fun _ => r)) :
    ((tateNagataAut hr hN s hs f : polyradiusTateAlgebra C' (g + 1) (fun _ => r)) : MvPowerSeries (Fin (g + 1)) C') =
      subst (nagataSeriesVars N s) (f : MvPowerSeries (Fin (g + 1)) C') := rfl

theorem tateNagataAut_iso {r : ℝ} (hr : 0 < r) {N : Fin g → ℕ} (hN : ∀ i, 1 ≤ N i) (s : Fin g → C')
    (hs : ∀ j, ‖s j‖ * r ^ N j ≤ r) (f : polyradiusTateAlgebra C' (g + 1) (fun _ => r)) :
    polyradiusGaussNorm (fun _ => r) ((tateNagataAut hr hN s hs f : polyradiusTateAlgebra C' (g + 1) (fun _ => r)) :
      MvPowerSeries (Fin (g + 1)) C') = polyradiusGaussNorm (fun _ => r) (f : MvPowerSeries (Fin (g + 1)) C') := by
  rw [tateNagataAut_coe]
  apply le_antisymm (sub_tate hr hN hs f.2).2
  have h2 := (sub_tate hr hN (neg_hs hs) (sub_tate hr hN hs f.2).1).2
  rwa [nagataSeriesVars_inv hN s] at h2

theorem rescale_subst_nagataSeriesVars (a : C') (ha : a ≠ 0) {N : Fin g → ℕ} (hN : ∀ i, 1 ≤ N i)
    (f : MvPowerSeries (Fin (g + 1)) C') :
    rescale (fun _ => a) (subst (nagataSeriesVars N (fun j => a / a ^ N j)) f) =
      subst (nagataSeriesVars N (fun _ => (1 : C'))) (rescale (fun _ => a) f) := by
  have hA : HasSubst ((fun _ : Fin (g + 1) => a) • (X : Fin (g + 1) → MvPowerSeries (Fin (g + 1)) C')) :=
    HasSubst.smul_X _
  have h1 := nagataSeriesVars_has hN (fun _ => (1 : C'))
  have hs := nagataSeriesVars_has hN (fun j => a / a ^ N j)
  rw [rescale_eq_subst, rescale_eq_subst, subst_comp_subst_apply hs hA,
    subst_comp_subst_apply hA h1]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [nagataSeriesVars_zero, subst_X hA, Pi.smul_apply', subst_smul h1, subst_X h1, nagataSeriesVars_zero]
  | succ j =>
    rw [nagataSeriesVars_succ, subst_add hA, subst_mul hA, subst_pow hA, subst_X hA, subst_X hA, subst_C,
      Pi.smul_apply', Pi.smul_apply', subst_smul h1, subst_X h1, nagataSeriesVars_succ,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, map_one, one_mul]
    have hc : (C (a / a ^ N j) : MvPowerSeries (Fin (g + 1)) C') * C a ^ N j = C a := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ ha)]
    linear_combination (X 0 ^ N j : MvPowerSeries (Fin (g + 1)) C') * hc

theorem coeff_rescale_const {m : ℕ} (a : C') (f : MvPowerSeries (Fin m) C') (I : Fin m →₀ ℕ) :
    coeff I (rescale (fun _ => a) f) = coeff I f * a ^ (I.sum fun _ k => k) := by
  rw [coeff_rescale, mul_comm]
  congr 1
  simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

theorem rescaledCoeffClass_eq_mk {m : ℕ} (ε : NNReal) (a : C') (f : MvPowerSeries (Fin m) C') (I : Fin m →₀ ℕ)
    (h : ‖coeff I (rescale (fun _ => a) f)‖ ≤ 1) :
    rescaledCoeffClass ε a f I = Ideal.Quotient.mk _ ⟨coeff I (rescale (fun _ => a) f), h⟩ := by
  have h' : ‖coeff I f * a ^ (I.sum fun _ k => k)‖ ≤ 1 := by rwa [← coeff_rescale_const]
  rw [rescaledCoeffClass, dif_pos h']
  congr 1
  exact Subtype.ext (coeff_rescale_const a f I).symm

end Tau

theorem coe_subst (S : Type*) [CommRing S] {g : ℕ} {N : Fin g → ℕ} (hN : ∀ i, 1 ≤ N i)
    (P : MvPolynomial (Fin (g + 1)) S) :
    ((AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution.nagataPolySubst S N P : MvPolynomial (Fin (g + 1)) S) : MvPowerSeries (Fin (g + 1)) S) =
      subst (nagataSeriesVars N (fun _ => (1 : S))) (P : MvPowerSeries (Fin (g + 1)) S) := by
  have hs := nagataSeriesVars_has (R := S) hN (fun _ => 1)
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution.nagataPolySubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.coe_C, subst_C]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coe_add, MvPolynomial.coe_add, hp, hq, subst_add hs]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul, hp, subst_mul hs, MvPolynomial.coe_X,
      subst_X hs]
    congr 1
    cases i using Fin.cases with
    | zero => simp [AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution.nagataPolySubst, nagataSeriesVars_zero]
    | succ j => simp [AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution.nagataPolySubst, nagataSeriesVars_succ]

section Red

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem rescaledCoeffClass_subst_nagataSeriesVars {r : ℝ} (hr : 0 < r) {a : C'} (ha : ‖a‖ = r) (ε : NNReal) {N : Fin g → ℕ}
    (hN : ∀ i, 1 ≤ N i) (f : MvPowerSeries (Fin (g + 1)) C') (hfR : IsRestricted (fun _ => r) f)
    (hf : polyradiusGaussNorm (fun _ => r) f ≤ 1) (P : MvPolynomial (Fin (g + 1)) (unitBallModSmall C' ε))
    (hP : ∀ I, P.coeff I = rescaledCoeffClass ε a f I) (I : Fin (g + 1) →₀ ℕ) :
    (AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution.nagataPolySubst (unitBallModSmall C' ε) N P).coeff I =
      rescaledCoeffClass ε a (subst (nagataSeriesVars N (fun j => a / a ^ N j)) f) I := by
  classical
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; linarith
  have hb : ∀ I, ‖coeff I (rescale (fun _ => a) f)‖ ≤ 1 := fun I => by
    rw [coeff_rescale, norm_mul]
    have h1 : ‖I.prod fun _ m => a ^ m‖ = uniformRadiusWeight r I := by
      simp [uniformRadiusWeight, Finsupp.prod, norm_prod, norm_pow, ha]
    rw [h1, mul_comm]
    exact (norm_coeff_mul_le_polyradiusGaussNorm hfR I).trans hf
  let FO : MvPowerSeries (Fin (g + 1)) (unitBallValuationSubring C') := fun I => ⟨coeff I (rescale (fun _ => a) f), hb I⟩
  have hFO : map (algebraMap (unitBallValuationSubring C') C') FO = rescale (fun _ => a) f := by
    ext I; rw [coeff_map]; rfl
  have hFS : map (Ideal.Quotient.mk (smallNormIdeal C' ε)) FO = (P : MvPowerSeries (Fin (g + 1)) _) := by
    ext I; rw [coeff_map, CompatibilityTheory.MvPolynomial.coeff_coe, hP, rescaledCoeffClass_eq_mk ε a f I (hb I)]; rfl
  have hO := nagataSeriesVars_has (R := unitBallValuationSubring C') hN (fun _ => 1)
  have hC : rescale (fun _ => a) (subst (nagataSeriesVars N (fun j => a / a ^ N j)) f) =
      map (algebraMap (unitBallValuationSubring C') C') (subst (nagataSeriesVars N (fun _ => (1 : unitBallValuationSubring C'))) FO) := by
    rw [rescale_subst_nagataSeriesVars a ha0 hN f, map_subst hO, nagataSeriesVars_map, hFO]
  have hS : map (Ideal.Quotient.mk (smallNormIdeal C' ε)) (subst (nagataSeriesVars N (fun _ => (1 : unitBallValuationSubring C'))) FO) =
      subst (nagataSeriesVars N (fun _ => (1 : unitBallModSmall C' ε))) (map (Ideal.Quotient.mk (smallNormIdeal C' ε)) FO) := by
    rw [map_subst hO, nagataSeriesVars_map]
  have hc : coeff I (rescale (fun _ => a) (subst (nagataSeriesVars N (fun j => a / a ^ N j)) f)) =
      ((coeff I (subst (nagataSeriesVars N (fun _ => (1 : unitBallValuationSubring C'))) FO) : unitBallValuationSubring C') : C') := by
    rw [hC, coeff_map]; rfl
  have hb' : ‖coeff I (rescale (fun _ => a) (subst (nagataSeriesVars N (fun j => a / a ^ N j)) f))‖ ≤ 1 := by
    rw [hc]; exact (coeff I (subst (nagataSeriesVars N (fun _ => (1 : unitBallValuationSubring C'))) FO)).2
  rw [rescaledCoeffClass_eq_mk ε a _ I hb', ← CompatibilityTheory.MvPolynomial.coeff_coe, coe_subst _ hN, ← hFS, ← hS,
    coeff_map]
  congr 1
  exact Subtype.ext hc.symm

end Red

theorem tateNagataSubstitution_thm : tateNagataSubstitution := by
  intro C' _ _ _ g r hr a ha ε _ N hN
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; linarith
  have hs : ∀ j, ‖(fun j => a / a ^ N j) j‖ * r ^ N j ≤ r := fun j => by
    simp only [norm_div, norm_pow, ha]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  refine ⟨tateNagataAut hr hN _ hs, fun f => tateNagataAut_iso hr hN _ hs f, fun f P hf hP I => ?_⟩
  rw [tateNagataAut_coe]
  exact rescaledCoeffClass_subst_nagataSeriesVars hr ha ε hN _ f.2 hf P hP I

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
