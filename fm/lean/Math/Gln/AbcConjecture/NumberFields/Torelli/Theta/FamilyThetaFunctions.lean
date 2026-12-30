import Gln.AbcConjecture.NumberFields.Torelli.Theta.Siegel

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

namespace Theta.PeriodFamilyThetas
variable {g : ℕ} {Ω : ComplexSquareMatrix₈ g}

theorem eval_smul {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (h : P.IsHomogeneous k) (r : ℂ) (y : ι → ℂ) :
    P.eval (r • y) = r ^ k * P.eval y := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = k := by
    have := h (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem per_add (x y : Euc g) : per Ω (x + y) = per Ω x + per Ω y := by
  ext i; simp [per, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]; ring

theorem per_sub (x y : Euc g) : per Ω (x - y) = per Ω x - per Ω y := by
  rw [eq_sub_iff_add_eq, ← per_add, sub_add_cancel]

theorem per_smul (r : ℝ) (x : Euc g) : per Ω (r • x) = (r : ℂ) • per Ω x := by
  ext i; simp [per, mulVec, dotProduct, mul_add, Finset.mul_sum, mul_left_comm]

theorem per_single (j : Fin g) : per Ω (EuclideanSpace.single j 1) = Pi.single j 1 := by
  ext i
  by_cases h : i = j <;> simp [per, mulVec, dotProduct, apply_ite im, h]

theorem per_inj (h : Upper Ω) : Function.Injective (per Ω) := by
  intro x y e
  rw [← sub_eq_zero, ← per_sub] at e
  rw [← sub_eq_zero]
  generalize x - y = u at e
  have h1 : (Ω.map im) *ᵥ (fun j => (u j).im) = 0 := by
    ext i
    simpa [per, mulVec, dotProduct] using congrArg im (congrFun e i)
  have h2 : (fun j => (u j).im) = 0 := by
    by_contra hh
    simpa [h1] using h.2.dotProduct_mulVec_pos hh
  have h3 := congrFun h2
  ext i
  simp only [Pi.zero_apply] at h3
  refine Complex.ext ?_ (h3 i)
  simpa [per, mulVec, dotProduct, h3] using congrArg re (congrFun e i)

theorem thetaChar_zero_even (Ω : ComplexSquareMatrix₈ g) (z : Fin g → ℂ) : thetaWithCharacteristic Ω 0 0 (-z) = thetaWithCharacteristic Ω 0 0 z := by
  unfold thetaWithCharacteristic
  rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp [dotProduct, mulVec]

def gv (p q : Fin g → ℤ) : Euc g := WithLp.toLp 2 fun j => q j + p j * I

theorem gaussianVector_mem_gauss (hG : GaussLaws) (p q : Fin g → ℤ) : gv p q ∈ gauss g := ((hG g).2 _).2 ⟨p, q, fun _ => rfl⟩

abbrev ThetaCharacteristicIndex (g : ℕ) := (Fin g → Fin 2) × (Fin g → Fin 2)

def dd (c : ThetaCharacteristicIndex g) : Euc g := gv (fun j => (c.1 j : ℕ)) fun j => (c.2 j : ℕ)

def hf (c : ThetaCharacteristicIndex g) : Euc g := (2 : ℝ)⁻¹ • dd c

def S4 (Ω : ComplexSquareMatrix₈ g) (c : ThetaCharacteristicIndex g) (x : Euc g) : ℂ :=
  exp (4 * (π * I * ((fun j => ((x j).im : ℂ)) ⬝ᵥ per Ω x))) * th2 Ω ((2 : ℂ) • per Ω x) c

def Laws (g : ℕ) (χ : Euc g → ℂ) : Prop := ∀ Ω : ComplexSquareMatrix₈ g, Upper Ω → Sec (gauss g) 1 χ (thetaUnitaryGauge Ω) ∧
  ∀ c, Sec (gauss g) 4 1 (S4 Ω c) ∧
    ∀ x, S4 Ω c x = exp (π * I * (∑ j, (hf c j).im * (hf c j).re + 2 * sy x (hf c) : ℝ)) * thetaUnitaryGauge Ω (2 • x + hf c)

theorem laws (hG : GaussLaws) (hS : SeriesLaws) (g : ℕ) : ∃ χ, Laws g χ := by
  obtain ⟨χ, h1, h2⟩ := hS g
  refine ⟨χ, fun Ω hΩ => ⟨(h2 Ω hΩ).1, fun c => ?_⟩⟩
  have e : ∀ x, S4 Ω c x = exp (π * I * (∑ j, (hf c j).im * (hf c j).re + 2 * sy x (hf c) : ℝ)) * thetaUnitaryGauge Ω (2 • x + hf c) := by
    intro x
    rw [← (h2 Ω hΩ).2.2 (hf c) x, S4, th2]
    congr 2 <;> funext j <;> simp [hf, dd, gv, div_eq_inv_mul]
  refine ⟨fun l hl => ⟨by simp, fun x => ?_⟩, e⟩
  obtain ⟨n, hn⟩ := ((hG g).1.2 l).1 hl (dd c) (gaussianVector_mem_gauss hG _ _)
  have e1 : 2 * sy l (hf c) = n := by
    rw [← hn, hf, sy, sy, ← Complex.coe_smul, inner_smul_right]; simp
  have e2 : sy (x + l) (hf c) = sy x (hf c) + sy l (hf c) := by simp [sy, inner_add_left]
  have e3 : sy (2 • l) (2 • x + hf c) = 4 * sy l x + 2 * sy l (hf c) := by
    simp only [sy, two_nsmul, inner_add_left, inner_add_right, add_im]; ring
  rw [e, e, show 2 • (x + l) + hf c = 2 • x + hf c + 2 • l by rw [smul_add]; abel,
    (((h2 Ω hΩ).1) _ ((gauss g).nsmul_mem hl 2)).2, h1 l hl, e2, e3, mul_add (2 : ℝ), e1, one_mul, Pi.one_apply, one_mul,
    ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, ← mul_one (exp (π * I * (4 : ℕ) * _ + _)), ← exp_int_mul_two_pi_mul_I n,
    ← exp_add]
  congr 2
  push_cast; ring

theorem secondOrderTheta_add_lattice {χ} (hL : Laws g χ) (h : Upper Ω) (x : Euc g) {l : Euc g} (hl : l ∈ gauss g) :
    ∃ r : ℂ, th2 Ω ((2 : ℂ) • per Ω (x + l)) = r • th2 Ω ((2 : ℂ) • per Ω x) := by
  have := fun c => (eq_inv_mul_iff_mul_eq₀ (exp_ne_zero _)).2 ((((hL Ω h).2 c).1 l hl).2 x)
  simp only [S4, ← mul_assoc] at this
  exact ⟨_, funext this⟩

def reps (g : ℕ) (M : ℕ) : Finset (Euc g) := open Classical in
  ((Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) M) ×ˢ Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) M).image
    fun p => (M : ℝ)⁻¹ • gv p.1 p.2

theorem rep (hG : GaussLaws) {M : ℕ} (hM : 0 < M) {l : Euc g} (hl : l ∈ gauss g) :
    ∃ x ∈ reps g M, ∃ l' ∈ gauss g, (M : ℝ)⁻¹ • l = x + l' := by
  classical
  obtain ⟨p, q, h⟩ := ((hG g).2 l).1 hl
  have M0 : (0 : ℤ) < M := by exact_mod_cast hM
  have M1 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨(M : ℝ)⁻¹ • gv (fun j => p j % M) fun j => q j % M, ?_, gv (fun j => p j / M) fun j => q j / M, gaussianVector_mem_gauss hG _ _, ?_⟩
  · simp only [reps, Finset.mem_image]
    refine ⟨(fun j => p j % M, fun j => q j % M), ?_, rfl⟩
    simp [Int.emod_nonneg _ M0.ne', Int.emod_lt_of_pos _ M0]
  · ext j
    simp only [gv, h, Int.emod_def, PiLp.smul_apply, PiLp.add_apply, real_smul]
    push_cast
    field_simp
    ring

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {F : Fam W B} {Λ : AddSubgroup W} {T : Euc g ≃L[ℝ] W}
  {Ω : B → ComplexSquareMatrix₈ g} {N : B → W →L[ℂ] (Fin g → ℂ)} {b : B}

theorem onto (hP : Periods F T Ω N) (hb : b ∈ F.D) (w : W) : ∃ x, F.z b (T x) = w := by
  have : Function.Injective (F.z b).toLinearMap := by
    intro x y e
    obtain ⟨x, rfl⟩ := T.surjective x
    obtain ⟨y, rfl⟩ := T.surjective y
    refine congrArg T (per_inj (hP.upper b hb) ?_)
    rw [← hP.eq b hb, ← hP.eq b hb]
    exact congrArg _ e
  obtain ⟨y, rfl⟩ := LinearMap.injective_iff_surjective.1 this w
  exact ⟨T.symm y, by simp⟩

theorem N_inj (hP : Periods F T Ω N) (hb : b ∈ F.D) : Function.Injective (N b) := by
  intro x y e
  obtain ⟨x, rfl⟩ := onto hP hb x
  obtain ⟨y, rfl⟩ := onto hP hb y
  rw [hP.eq b hb, hP.eq b hb] at e
  rw [per_inj (hP.upper b hb) e]

omit [FiniteDimensional ℂ W] in
theorem N_sum (hP : Periods F T Ω N) (hb : b ∈ F.D) (v : Fin g → ℂ) :
    N b (∑ j, v j • F.z b (T (EuclideanSpace.single j 1))) = v := by
  simp only [map_sum, map_smul, hP.eq b hb, per_single]
  exact (pi_eq_sum_univ' v).symm

variable (F T N) in
def Q (p : B × W) : ℂ := -∑ j, N p.1 p.2 j * F.ℓ (T (EuclideanSpace.single j 1)) p.2

theorem Q_eq (hT : Std Λ T) (hP : Periods F T Ω N) (hb : b ∈ F.D) (x : Euc g) :
    F.ℓ (T x) (F.z b (T x)) + Q F T N (b, F.z b (T x)) = π * I * ((fun j => ((x j).im : ℂ)) ⬝ᵥ per (Ω b) x) := by
  have e := N_inj hP hb (N_sum hP hb (N b (F.z b (T x))))
  have e' := congrArg (F.ℓ (T x)) e
  simp only [map_sum, map_smul, smul_eq_mul] at e'
  rw [← e', Q, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, F.gauge b hb, hT.1, hP.eq b hb, sy, EuclideanSpace.inner_single_right]
  simp; ring

omit [FiniteDimensional ℂ W] in
theorem analyticAt_N_of_periods (hP : Periods F T Ω N) {p : B × W} (hb : p.1 ∈ F.D) : AnalyticAt ℂ (fun q : B × W => N q.1 q.2) p :=
  ((ContinuousLinearMap.id ℂ (W →L[ℂ] (Fin g → ℂ))).analyticAt_bilinear _).comp₂ ((hP.anN _ hb).comp analyticAt_fst)
    analyticAt_snd

omit [FiniteDimensional ℂ W] in
theorem analyticAt_Q_of_periods (hP : Periods F T Ω N) {p : B × W} (hb : p.1 ∈ F.D) : AnalyticAt ℂ (Q F T N) p :=
  (Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_pi_iff.1 (analyticAt_N_of_periods hP hb) j).mul
    (((F.ℓ _).analyticAt _).comp analyticAt_snd)).neg

omit [FiniteDimensional ℂ W] in
theorem analyticAt_family_theta (hA : ThetaSeriesAnalytic) (hP : Periods F T Ω N) {p : B × W} (hb : p.1 ∈ F.D) (u v : Fin g → ℂ) (r : ℂ) :
    AnalyticAt ℂ (fun q : B × W => thetaWithCharacteristic (Ω q.1) u v (r • N q.1 q.2)) p :=
  (hA g u v (fun i j => Ω p.1 i j) _ (hP.upper _ hb)).comp₂ (f := fun q : B × W => fun i j => Ω q.1 i j)
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (hP.an i j _ hb).comp analyticAt_fst)
    ((analyticAt_N_of_periods hP hb).fun_const_smul (c := r))

omit [FiniteDimensional ℂ W] in
theorem sec (hT : Std Λ T) {n : ℕ} {χ s : Euc g → ℂ} {s' : W → ℂ} (h : Sec (gauss g) n χ s) (e : ∀ x, s' (T x) = s x) :
    Sec Λ n (fun l => χ (T.symm l)) s' := by
  intro l hl
  obtain ⟨l, rfl⟩ := T.surjective l
  have := h l ((hT.2 l).1 hl)
  refine ⟨by simpa using this.1, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := T.surjective x
  rw [← map_add, e, e, this.2, hT.1]; simp

end Theta.PeriodFamilyThetas
open Theta.PeriodFamilyThetas

theorem Theta.thetasOf_proof : SiegelFacts → GaussLaws → ThetaSeriesAnalytic → SeriesLaws → ThetasOf := by
  classical
  intro hF hG hA hS g
  obtain ⟨k, m, -, hm, hF⟩ := hF g
  obtain ⟨χ, hL⟩ := laws hG hS g
  have m2 : 0 < 2 * m := by omega
  refine ⟨2 * m, m2, fun W _ _ _ B _ _ F Λ T Ω N hT hP => ?_⟩
  let e := Fintype.equivFin (ThetaCharacteristicIndex g)
  let ϑ : B × W → ℂ := fun p => exp (Q F T N p) * thetaWithCharacteristic (Ω p.1) 0 0 (N p.1 p.2)
  let E : B × W → ℂ := fun p => exp (4 * Q F T N p)
  have E0 : ∀ p, E p ≠ 0 := fun p => exp_ne_zero _
  have Ea : ∀ p : B × W, p.1 ∈ F.D → AnalyticAt ℂ E p := fun p hp => (analyticAt_const.mul (analyticAt_Q_of_periods hP hp)).cexp'
  let f : Fin (Fintype.card (ThetaCharacteristicIndex g)) → B × W → ℂ := fun j p => E p * th2 (Ω p.1) ((2 : ℂ) • N p.1 p.2) (e.symm j)
  have f1 : ∀ b ∈ F.D, ∀ x, F.flat 1 ϑ b (T x) = thetaUnitaryGauge (Ω b) x := fun b hb x => by
    simp only [Fam.flat, ϑ, thetaUnitaryGauge, ← Q_eq hT hP hb, hP.eq b hb, exp_add, Nat.cast_one, one_mul, mul_assoc]
  have f4 : ∀ b ∈ F.D, ∀ j x, F.flat 4 (f j) b (T x) = S4 (Ω b) (e.symm j) x := fun b hb j x => by
    simp only [Fam.flat, f, E, S4, ← Q_eq hT hP hb, hP.eq b hb, exp_add, Nat.cast_ofNat, mul_add]
    ring
  have fe : ∀ p, (fun j => f j p) ∘ e = E p • th2 (Ω p.1) ((2 : ℂ) • N p.1 p.2) := fun p => by
    funext c; simp [f]
  refine ⟨⟨ϑ, ⟨_, fun p hp => (analyticAt_Q_of_periods hP hp.1).cexp'.mul (by simpa using analyticAt_family_theta hA hP hp.1 0 0 1),
      fun b hb => sec hT (hL _ (hP.upper b hb)).1 (f1 b hb)⟩, fun b hb => ?_, fun b z => ?_, 4, by norm_num, _, f,
    ⟨_, fun j => ⟨fun p hp => (Ea p hp.1).mul (analyticAt_family_theta hA hP hp.1 _ _ 2),
      fun b hb => sec hT ((hL _ (hP.upper b hb)).2 _).1 (f4 b hb j)⟩⟩, fun b hb z h0 => ?_, fun b hb x y ⟨r, hr⟩ => ?_,
    fun b hb z v r h => ?_, k, (reps g (2 * m)).image T, fun b hb w => ⟨fun h => ?_, fun ⟨z, r, h⟩ P hk h0 => ?_⟩⟩,
    f1, fun j x hx => ?_⟩
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 ((hF _ (hP.upper b hb)).1 ((2 : ℂ) • per (Ω b) 0))
    refine ⟨F.z b (T (2 • 0 + hf c)), fun h0 => ?_⟩
    have := ((hL _ (hP.upper b hb)).2 c).2 0
    rw [← f1 b hb, Fam.flat, h0, mul_zero, mul_zero] at this
    exact mul_ne_zero (exp_ne_zero _) hc this
  · simp [ϑ, Q, thetaChar_zero_even]
  · have := fe (b, z)
    rw [h0] at this
    exact smul_ne_zero (E0 _) ((hF _ (hP.upper b hb)).1 _) this.symm
  · obtain ⟨x, rfl⟩ := T.surjective x
    obtain ⟨y, rfl⟩ := T.surjective y
    have h1 : th2 (Ω b) ((2 : ℂ) • per (Ω b) x) =
        ((E (b, F.z b (T x)))⁻¹ * r * E (b, F.z b (T y))) • th2 (Ω b) ((2 : ℂ) • per (Ω b) y) := by
      funext c
      have := hr (e c)
      simp only [f, hP.eq b hb, Equiv.symm_apply_apply] at this
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc, ← this, inv_mul_cancel_left₀ (E0 _)]
    obtain ⟨l, hl, h2⟩ := (hF _ (hP.upper b hb)).2.1 _ _ _
      (fun h0 => (hF _ (hP.upper b hb)).1 _ (by rw [h1, h0, zero_smul])) h1
    rw [← smul_add, ← per_add] at h2
    rw [← map_sub, hT.2, per_inj (hP.upper b hb) (smul_right_injective _ two_ne_zero h2), add_sub_cancel_left]
    exact hl
  · have dE : DifferentiableAt ℂ (fun w => E (b, w)) z := ((Ea (b, z) hb).comp₂ analyticAt_const analyticAt_id).differentiableAt
    have := (hF _ (hP.upper b hb)).2.2.1 ((2 : ℂ) • N b z) ((2 : ℂ) • N b v) (r - fderiv ℂ (fun w => E (b, w)) z v / E (b, z))
      fun c => by
        have dT : DifferentiableAt ℂ (th2 (Ω b) · c) (((2 : ℂ) • N b) z) :=
          ((hA g _ _ (Ω b) _ (hP.upper b hb)).comp₂ (f := fun _ : Fin g → ℂ => fun i j => Ω b i j) (g := id) analyticAt_const
            analyticAt_id).differentiableAt
        have h1 := (dE.hasFDerivAt.fun_mul (dT.hasFDerivAt.comp z ((2 : ℂ) • N b).hasFDerivAt)).fderiv
        have h2 := h (e c)
        simp only [f, Equiv.symm_apply_apply] at h2
        erw [h1] at h2
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          smul_eq_mul, Function.comp_apply] at h2
        have := E0 (b, z)
        field_simp
        linear_combination h2
    exact N_inj hP hb (by simpa using this)
  · by_cases h0 : w = 0
    · exact ⟨0, 0, by simp [h0]⟩
    obtain ⟨z, r, hz⟩ := (hF _ (hP.upper b hb)).2.2.2.2 (w ∘ e) (fun hh => h0 (funext fun j => by simpa using congrFun hh (e.symm j)))
      fun P hk hz => by
        rw [← MvPolynomial.eval_rename]
        refine h _ hk.rename_isHomogeneous fun x _ => ?_
        rw [MvPolynomial.eval_rename, fe, eval_smul hk, hz, mul_zero]
    obtain ⟨z', hz'⟩ : ∃ z', (2 : ℂ) • N b z' = z := ⟨_, by rw [N_sum hP hb ((2 : ℂ)⁻¹ • z), smul_inv_smul₀ two_ne_zero]⟩
    refine ⟨z', r / E (b, z'), fun j => ?_⟩
    have := congrFun hz (e.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [f, hz', this, ← mul_assoc, div_mul_cancel₀ _ (E0 _)]
  · have ev : ∀ y : Fin (Fintype.card (ThetaCharacteristicIndex g)) → ℂ, P.eval y = (P.rename e.symm).eval (y ∘ e) := fun y => by
      rw [MvPolynomial.eval_rename, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    have hk' : (P.rename e.symm).IsHomogeneous k := hk.rename_isHomogeneous
    have := (hF _ (hP.upper b hb)).2.2.2.1 _ hk' fun l hl => by
      obtain ⟨x, hx, l', hl', e1⟩ := rep hG m2 hl
      obtain ⟨s, hs⟩ := secondOrderTheta_add_lattice hL (hP.upper b hb) x hl'
      have h1 := h0 _ (Finset.mem_image_of_mem _ hx)
      rw [ev, fe, eval_smul hk', hP.eq b hb, mul_eq_zero, or_iff_right (pow_ne_zero _ (E0 _))] at h1
      have e2 : (m : ℂ)⁻¹ • per (Ω b) l = (2 : ℂ) • per (Ω b) (x + l') := by
        rw [← e1, per_smul, smul_smul]
        congr 1
        push_cast; field_simp
      rw [e2, hs, eval_smul hk', h1, mul_zero]
    rw [show w = r • fun j => f j (b, z) from funext h, eval_smul hk, ev, fe, eval_smul hk', this, mul_zero, mul_zero]
  · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    refine ⟨_, 2 • x + hf (e.symm j), ?_, fun b hb => (f4 b hb j x).trans (((hL _ (hP.upper b hb)).2 _).2 x)⟩
    simp only [reps, Finset.mem_image] at hx'
    obtain ⟨p, -, rfl⟩ := hx'
    have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have : (2 * m) • (2 • ((2 * m : ℕ) : ℝ)⁻¹ • gv p.1 p.2 + hf (e.symm j)) = 2 • gv p.1 p.2 + m • dd (e.symm j) := by
      simp only [hf, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul]
      congr 2 <;> push_cast <;> field_simp
    rw [this]
    exact add_mem (nsmul_mem (gaussianVector_mem_gauss hG _ _) _) (nsmul_mem (gaussianVector_mem_gauss hG _ _) _)

end AbcNumberFields.Torelli
