import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.ArchimedeanBumps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FiniteTestFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.PoissonFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicHeights
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace BoundAtInfinity
open Grand.Jacquet LocalTensorProducts FinitePlaceFourierBounds AdelicMatrixHeights

theorem fits_iff (X : Mat r r E) : Fits 1 X ↔ ∀ v, ‖part v X‖ ≤ 1 := by
  have := off_empty X
  simp only [Off, Finset.notMem_empty, not_false_eq_true, forall_true_left] at this
  simp [Fits, this]

theorem det_le (ξ : Mat r r E) {x : GA r E} (hx : Fits 1 x.1) :
    detNorm x ≤ (6 * (1 + ‖realMat x.1 - realMat ξ‖)) ^ (r * Module.finrank ℚ E) * htInf ξ := by
  set D := ‖realMat x.1 - realMat ξ‖
  have hD : 0 ≤ D := norm_nonneg _
  have h1 : ∏ᶠ v, ‖ev v (GeneralLinearGroup.det x).1‖ ≤ 1 := by
    refine (finprod_le (mem_integral.2 fun v => ?_) ∅).trans_eq Finset.prod_empty
    rw [GeneralLinearGroup.val_det_apply, RingHom.map_det]
    exact LocalHaarMeasure.norm_det_le _ ((LocalTensorProducts.norm_le_iff zero_le_one).1 ((fits_iff _).1 hx v))
  have h2 := inf_le (b := (6 * (1 + D)) ^ r) (F := fun w => ‖evI w x.1.det‖) (G := fun w => htAt (ξ.map (evI w))) (fun w => norm_nonneg _) fun w => by
    have := (s_ht (E := E)).det _ r (ξ.map (evI w)) ((x.1 - ξ).map (evI w)) ((⌈D⌉₊ + 1 : ℕ) : w.Completion) (by rw [norm_nat]; simp) fun i j => by
      rw [norm_nat]
      have h3 : D ≤ (⌈D⌉₊ + 1 : ℕ) := (Nat.le_ceil D).trans (by simp)
      refine (norm_evalInfinitePlace_le w ((x.1 - ξ) i j)).trans (le_trans ?_ h3)
      simpa [realMat] using norm_le_pi_norm (realMat x.1 - realMat ξ) (i, j)
    rw [← Matrix.map_add _ (map_add _), add_sub_cancel, norm_nat] at this
    rw [RingHom.map_det]
    refine this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (htAt_nonneg _))
    have := Nat.ceil_lt_add_one hD
    push_cast; linarith
  rw [pow_mul]
  exact (mul_le_of_le_one_right (Finset.prod_nonneg fun w _ => by positivity) h1).trans h2

theorem length_le (ξ X : Mat r r E) : length X ≤ (2 * htInf ξ * (1 + ‖realMat X - realMat ξ‖)) ^ (r * r) := by
  obtain ⟨h1, h2⟩ := (s_ht (E := E)).inf r ξ
  have h3 := norm_le_norm_add_norm_sub' (realMat X) (realMat ξ)
  have h4 := norm_nonneg (realMat X - realMat ξ)
  refine (Finset.prod_le_prod₀ (g := fun _ => 2 * htInf ξ * (1 + ‖realMat X - realMat ξ‖)) (fun _ _ => by positivity) fun p _ => ?_).trans_eq
    (by simp)
  have : ‖arch (X p.1 p.2)‖ ≤ ‖realMat X‖ := norm_le_pi_norm (realMat X) p
  nlinarith

theorem point (ξ : Mat r r E) {x : GA r E} (hx : Fits 1 x.1) {I C p : ℝ} {Z K : ℕ} (hI : 0 ≤ I) (hp : 0 ≤ p) (hZ : p ≤ Z)
    (h : (1 + ‖realMat x.1 - realMat ξ‖) ^ (r * Module.finrank ℚ E * Z + r * r * K) * I ≤ C) :
    I * Real.exp (-p * detPos x) ≤ C * 6 ^ (r * Module.finrank ℚ E * Z) * 2 ^ (r * r * K) * htInf ξ ^ (p + (r * r * K : ℕ)) * major 1 K x.1 := by
  have h1 := one_le_htInf ξ
  have h2 := det_le ξ hx
  have h3 := length_le ξ x.1
  have hl := length_pos x.1
  have hD := norm_nonneg (realMat x.1 - realMat ξ)
  set D := 1 + ‖realMat x.1 - realMat ξ‖ with hD'
  have D1 : 1 ≤ D := by linarith
  have e : Real.exp (-p * detPos x) ≤ (6 * D) ^ (r * Module.finrank ℚ E * Z) * htInf ξ ^ p := by
    rw [show -p * detPos x = -detPos x * p by ring, Real.exp_mul, ← detNorm_eq_exp]
    refine (Real.rpow_le_rpow (detNorm_pos x).le h2 hp).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), pow_mul _ _ Z, ← Real.rpow_natCast _ Z]
    gcongr
    exact one_le_pow₀ (by linarith)
  rw [hx.major, ← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.rpow_add (by positivity), Real.rpow_natCast]
  calc _ ≤ I * ((6 * D) ^ (r * Module.finrank ℚ E * Z) * htInf ξ ^ p) * ((2 * htInf ξ * D) ^ (r * r)) ^ K := by gcongr
    _ = D ^ (r * Module.finrank ℚ E * Z + r * r * K) * I * 6 ^ (r * Module.finrank ℚ E * Z) * 2 ^ (r * r * K) *
        (htInf ξ ^ p * htInf ξ ^ (r * r * K)) := by rw [← pow_mul, pow_add, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

theorem fits_mul {v : Place E} {k : GL (Fin r) (Loc v)} (hk : k ∈ maximalCompact r v) {x : GA r E} (hx : Fits 1 x.1) :
    Fits 1 (x * matrixAt v k).1 := by
  have : matrixAt v k ∈ unitsOff r ∅ := mem_unitsOff.2 fun w _ => by
    by_cases h : w = v
    · subst h; rwa [comp_matrixAt]
    · rw [comp_matrixAt_ne h]; exact one_mem _
  intro i j
  simp only [Fits, Nat.cast_one, one_mul, Units.val_mul, mul_apply] at hx ⊢
  exact sum_mem fun l _ => mul_mem (hx i l) (mem_unitsOff_empty.1 this l j).1

theorem major_mul {v : Place E} {k : GL (Fin r) (Loc v)} (hk : k ∈ maximalCompact r v) (K : ℕ) (x : GA r E) :
    major 1 K (x * matrixAt v k).1 = major 1 K x.1 := by
  by_cases hx : Fits 1 x.1
  · rw [hx.major, (fits_mul hk hx).major]
    simp only [length, ← compArch_apply, map_mul, compArch_matrixAt, mul_one]
  · rw [major_eq_zero hx, major_eq_zero fun h => hx (by simpa using fits_mul (inv_mem hk) h)]

theorem ft_localMatrixCharacter_zero_eq_ite {v : Place E} (h : SelfDual (localAdditiveCharacter₂ 1 v)) (y : Mv r v) : ft (truncatedLocalMatrixCharacter v 0) y = if ‖y‖ ≤ 1 then 1 else 0 := by
  split_ifs with hy
  · exact ft_localMatrixCharacter_zero_of_norm_le_one hy
  · by_contra h0
    refine hy ((LocalTensorProducts.norm_le_iff zero_le_one).2 fun i j => ?_)
    simpa using (h _).1 (waveAt_eq_one_of_fourier_ne_zero 0 y h0 i j)

theorem foldr_eq {f : GA r E → ℂ} {Y : Place E → (GA r E → ℂ) → GA r E → ℂ} {c : Place E → ℂ} (l : List (Place E))
    (h : ∀ v ∈ l, ∀ b : ℂ, Y v (b • f) = c v • b • f) : l.foldr Y f = (l.map c).prod • f := by
  induction l with
  | nil => simp
  | cons v l ih => rw [List.foldr_cons, ih fun w hw => h w (by simp [hw]), h v (by simp), smul_smul]; simp

theorem continued (heu : St_euler E) [NeZero r] {α : Place E → Fin r → ℂ} {β : Place E → Multiset ℂ} {g : Place E → ℂ → ℂ} {L : ℂ → ℂ}
    {T : Finset (Place E)} {f : GA r E → ℂ} {φ : RealMat r r E → ℂ} {Ψ : ∀ v : Place E, Mv r v → ℂ} {Φ : Mat r r E → ℂ}
    (hl : ∀ v, IsLocal v α (β v) (g v)) (hL : IsStd β L) (hf : InClass α f) (hT : IsForm T α f) (hφ : Bump φ) (hΨ : ∀ v, IsStep (Ψ v))
    (hoff : ∀ v ∉ T, Ψ v = truncatedLocalMatrixCharacter v 0) (hon : ∀ v ∈ T, ∀ s b : ℂ, yl (β v) (Ψ v) (placeNormNegPow v s) (b • f) = g v (placeNormNegPow v s) • b • f)
    (hΦ : ∀ X, Φ X = φ (realMat X) * ∏ᶠ v, Ψ v fun i j => ev v (X i j)) (hB : IsBruhat Φ) (h0 : ∀ X, X.det = 0 → Φ X = 0 ∧ hat Φ X = 0)
    {s : ℂ} (hs : s.re < 0) (x : GA r E) : op Φ (s + (r - 1) / 2) f x = (L s * ∏ v ∈ T, g v (placeNormNegPow v s)) * zInf φ s f x := by
  have hr : 1 ≤ r := NeZero.one_le
  have hA : Aut f := ⟨⟨hT.1.1, hT.1.2⟩, hT.1.3⟩
  have d1 : Differentiable ℂ fun s => op Φ (s + (r - 1) / 2) f x := (differentiable_op hB hT.1 x).comp (f := fun s : ℂ => s + (r - 1) / 2) (by fun_prop)
  have d2 : Differentiable ℂ fun s => (∏ v ∈ T, g v (placeNormNegPow v s)) * zInf φ s f x :=
    (Differentiable.fun_finsetProd fun v _ => diff_g (hl v)).mul (differentiable_zInf hφ hA.1 x)
  rw [← sub_eq_zero, mul_assoc]
  refine mero_eq (u := fun s => op Φ (s + (r - 1) / 2) f x - L s * ((∏ v ∈ T, g v (placeNormNegPow v s)) * zInf φ s f x))
    (fun z => (d1.analyticAt z).meromorphicAt.sub ((hL.1 z).mul (d2.analyticAt z).meromorphicAt)) ?_
    (d1.continuous.continuousAt.sub ((hL.2.1 s hs).continuousAt.mul d2.continuous.continuousAt))
  obtain ⟨σ, hσ⟩ := heu r hr
  obtain ⟨τ, hτ⟩ := hL.2.2
  refine ⟨max (max σ τ) r, fun s hs => ?_⟩
  simp only [max_lt_iff] at hs
  have e := congrFun (hσ α β g T f φ Ψ 1 s (fun v => ⟨hl v, hΨ v, by simp⟩) hf hT hφ hoff (.inl rfl) hs.1.1) x
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  simp only [Pi.one_apply, one_mul, chi, one_pow, finprod_one, mul_one, ← hΦ] at e
  rw [foldr_eq (c := fun v => g v (placeNormNegPow v s)) _ fun v hv => hon v (by simpa using hv) s, Finset.prod_map_toList,
    Pi.smul_apply, zInf_smul, ← hτ s hs.1.2] at e
  rw [sub_eq_zero, (s_poisson r hr Φ f x _ hB h0 hA).1 (by simp; linarith [hs.2]), e, smul_eq_mul]

end BoundAtInfinity
open BoundAtInfinity Grand.Jacquet LocalTensorProducts FinitePlaceFourierBounds AdelicMatrixHeights

theorem s_inf (heu : St_euler E) : St_inf E := by
  intro r hr
  have : NeZero r := ⟨by omega⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨K, hK⟩ := integrable_major (n := r) (E := E) (σ := r + 1) one_ne_zero (by simp)
  obtain ⟨c, hc, hten⟩ := s_tensor (E := E) r
  refine ⟨(r * r * K : ℕ) - (r + 1) / 2, fun φ θ hφ => ?_⟩
  filter_upwards [eventually_ge_atTop (r + 1)] with k hk
  have hk' : (r : ℝ) + 1 ≤ k := by exact_mod_cast hk
  set Z := ⌈θ * k⌉₊
  have hZ : θ * k ≤ Z := Nat.le_ceil _
  obtain ⟨C, hC⟩ := decay_tw hφ (Z + 1) (r * Module.finrank ℚ E * Z + r * r * K)
  have C0 : 0 ≤ C := le_trans (by positivity) (hC 0 (by simp; positivity) 0 0)
  set M := ∫ x : GA r E, Real.exp (-(r + 1 : ℝ) * detPos x) * major 1 K x.1 ∂.haar
  have hG0 : ∀ x : GA r E, 0 ≤ Real.exp (-(r + 1 : ℝ) * detPos x) * major 1 K x.1 := fun x => mul_nonneg (by positivity) (major_nonneg ..)
  have M0 : 0 ≤ M := integral_nonneg hG0
  set C' := C * 6 ^ (r * Module.finrank ℚ E * Z) * 2 ^ (r * r * K)
  refine ⟨c * C' * M, fun α β g L T f A ξ s s' hl hL hf hT hA hne hsd hs ⟨b1, b2, b3⟩ x₀ => ?_⟩
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 1)
  have h1 := one_le_htInf ξ
  obtain ⟨m, hm, hlev⟩ := hf.2
  choose Ψ' s1 s2 s3 s4 s5 using fun v : Place E => exists_test v (eventually_local (n := r) hm v)
  set Ψ : ∀ v : Place E, Mv r v → ℂ := fun v => if v ∈ T then Ψ' v else truncatedLocalMatrixCharacter v 0
  have hon : ∀ v ∈ T, Ψ v = Ψ' v := fun v hv => if_pos hv
  have hoff : ∀ v ∉ T, Ψ v = truncatedLocalMatrixCharacter v 0 := fun v hv => if_neg hv
  have hΨ : ∀ v, IsStep (Ψ v) := fun v => by
    by_cases hv : v ∈ T
    · rw [hon v hv]; exact s1 v
    · rw [hoff v hv]; exact isStep_localMatrixCharacter 0
  have hb := bump_archMatrixCharacter_of_bump (bump_tw hφ (s - s')) ξ
  set φ' := archMatrixCharacterTwist (tw φ (s - s')) ξ
  set Φ : Mat r r E → ℂ := fun X => φ' (realMat X) * ∏ᶠ v, Ψ v fun i j => ev v (X i j)
  obtain ⟨hB, hhat⟩ := hten φ' Ψ Φ hb hΨ (T.eventually_cofinite_notMem.mono hoff) fun _ => rfl
  replace hhat : ∀ Y, hat Φ Y = c * (∫ x, archMatrixCharacterTwist φ' (-Y) x) * ((∏ v ∈ T, ft (Ψ' v) (part v Y)) * if Off T Y then 1 else 0) := fun Y => by
    rw [hhat, finprod_eq (S := T) Y fun v hv => by rw [hoff v hv, ft_localMatrixCharacter_zero_eq_ite (hsd v hv)]; rfl]
    rw [Finset.prod_congr rfl fun v hv => by rw [hon v hv]]; rfl
  have h0 : ∀ X, X.det = 0 → Φ X = 0 ∧ hat Φ X = 0 := fun X hX => by
    constructor
    · refine mul_eq_zero_of_left ?_ _
      by_contra h
      have : IsUnit (square (realMat X)).det := (Matrix.isUnit_iff_isUnit_det _).1 (hb.2.2 _ (subset_tsupport _ h))
      rw [square_realMat, ← RingHom.map_det, hX, map_zero] at this
      exact not_isUnit_zero this
    · obtain ⟨v, hv⟩ := hne
      rw [hhat, Finset.prod_eq_zero hv, zero_mul, mul_zero]
      by_contra h
      obtain ⟨κ, -, e⟩ := s3 v _ h
      refine κ.det_ne_zero ?_
      rw [e, ← map_zero (ev v), ← hX, RingHom.map_det]; rfl
  have hAut : Aut f := ⟨⟨hT.1.1, hT.1.2⟩, hT.1.3⟩
  have e := continued heu hl hL hf hT hb hΨ hoff (fun v hv s b => by
    rw [hon v hv]
    refine yl_eq_smul_of_principal_invariant (hl v) (s1 v) (s3 v) (s4 v) ?_ (fun κ hκ g => by simp only [Pi.smul_apply, hlev κ hκ]) s
    simpa using ((s_class (E := E)).lin r α b f 0).1 hf ((s_class (E := E)).zero r α ∅).1) (fun _ => rfl) hB h0 (s := s') (by linarith) x₀
  rw [zInf_tw φ ξ s s', Pi.smul_apply, smul_eq_mul, ← e, (s_poisson r hr Φ f x₀ _ hB h0 hAut).2 (by simp; linarith)]
  set p := -s'.re - (r + 1) / 2 with hp
  rw [show ((r * r * K : ℕ) : ℝ) - (r + 1) / 2 - s'.re = p + (r * r * K : ℕ) by rw [hp]; ring]
  set H := htInf ξ ^ (p + (r * r * K : ℕ))
  have H0 : 0 ≤ H := by positivity
  have ht : ‖s - s'‖ ≤ Z + 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (by rwa [Complex.sub_im, abs_sub_comm]))
    rw [Complex.sub_re, abs_of_nonneg (by linarith)]; linarith
  have pt : ∀ x : GA r E, ‖hat Φ x.1 * power (r - (s' + (r - 1) / 2)) x * f (x₀ * x⁻¹)‖ ≤
      c * C' * H * A * ((Real.exp (-(r + 1 : ℝ) * detPos x) * major 1 K x.1) * ∏ v ∈ T, ‖ft (Ψ' v) (part v x.1)‖) := fun x => by
    have := hG0 x
    by_cases hx : hat Φ x.1 = 0
    · rw [hx, zero_mul, zero_mul, norm_zero]; positivity
    have hx' := hx
    simp only [hhat, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false, not_not, not_exists, not_and] at hx'
    have hfit : Fits 1 x.1 := (fits_iff _).2 fun v => by
      by_cases hv : v ∈ T
      · obtain ⟨κ, ⟨hκ, -⟩, e⟩ := s3 v _ (hx'.2.1 v hv)
        have := (LocalHaarMeasure.mem_K.1 hκ).1
        rw [e] at this
        exact (LocalTensorProducts.norm_le_iff zero_le_one).2 this
      · exact hx'.2.2 v hv
    have := point ξ hfit (p := p) (norm_nonneg _) (by linarith) (by linarith) (hC _ ht ξ x.1)
    have e2 : ‖power (r - (s' + (r - 1) / 2)) x‖ = Real.exp (-p * detPos x) * Real.exp (-(r + 1 : ℝ) * detPos x) := by
      rw [Grand.Edge.norm_power, ← Real.exp_add, hp]; congr 1; simp; ring
    rw [hhat, if_pos hx'.2.2]
    simp only [norm_mul, e2, mul_one, norm_prod, Complex.norm_real, Real.norm_of_nonneg hc.le]
    calc _ = c * (‖∫ u, archMatrixCharacterTwist φ' (-x.1) u‖ * Real.exp (-p * detPos x)) * ‖f (x₀ * x⁻¹)‖ * Real.exp (-(r + 1 : ℝ) * detPos x) *
          ∏ v ∈ T, ‖ft (Ψ' v) (part v x.1)‖ := by ring
      _ ≤ c * (C' * H * major 1 K x.1) * A * Real.exp (-(r + 1 : ℝ) * detPos x) * ∏ v ∈ T, ‖ft (Ψ' v) (part v x.1)‖ := by
          have := major_nonneg 1 K x.1
          gcongr; exact hA _
      _ = _ := by ring
  have av := average_prod (G := fun x : GA r E => .ofReal (Real.exp (-(r + 1 : ℝ) * detPos x) * major 1 K x.1))
    (((continuous_detPos.const_mul _).rexp.measurable.mul (measurable_major Units.continuous_val)).ennreal_ofReal)
    (fun v κ hκ x => by
      have : detPos (matrixAt v κ) = 0 := by
        rw [← neg_eq_zero, ← log_detNorm, detNorm_matrixAt, (LocalHaarMeasure.mem_K.1 hκ).2, Real.log_one]
      rw [major_mul hκ, detPos_mul, this, add_zero])
    (a := fun v κ => ‖ft (Ψ' v) (of.symm κ.1)‖ₑ) (fun v => ((s2 v).comp LocalHaarMeasure.emb.measurable).enorm) s5 T
  rw [← ofReal_integral_eq_lintegral_ofReal hK (.of_forall hG0)] at av
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (pt x)).trans ?_
  rw [show c * C' * M * H * A = c * C' * H * A * M by ring]
  simp only [ENNReal.ofReal_mul (show 0 ≤ c * C' * H * A by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  convert av using 2 with x
  funext x
  rw [ENNReal.ofReal_mul (hG0 x), ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _]
  simp only [ofReal_norm]; rfl

end GeneralLinearForms.Arcs
