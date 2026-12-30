import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalSections
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift.Gm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}

theorem sat_norm (hC : CasselmanShalikaFamilies ψ 𝔉) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) {χ : ZZ 𝔉} (h : IsSat 𝔉 χ) (j) : ‖χ j‖ = 1 := by
  obtain ⟨χ', h', hn⟩ := ((hC ho).2 hu).1
  obtain ⟨w, i⟩ := j
  have := congrFun (LC.sat_unique (h w) (h' w)) i
  have e : χ ⟨w, i⟩ = χ' ⟨w, i⟩ := this
  rw [e]; exact hn _
theorem y_ne {χ : ZZ 𝔉} (hn : ∀ j, ‖χ j‖ = 1) (z : ZZ 𝔉) (w i) : yV 𝔉 χ z w i ≠ 0 := by
  have h0 : χ ⟨w, (𝔉 w).β.blk i⟩ ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
  have q0 : (qv w.1 : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ w.1
  exact mul_ne_zero h0 (by simp [Complex.cpow_eq_zero_iff, q0])
theorem yD_ne_zero {y : Ov v → Fin n → ℂ} (h : ∀ w i, y w i ≠ 0) (w i) : yD y w i ≠ 0 := inv_ne_zero (h _ _)
theorem rightTranslate_sphericalSection (hI : IwasawaProperties n v) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (h : IsSph W f) {k} (hk : k ∈ EvenUnitaryIntegralPoints n v) :
    rt k f = f := by
  funext x
  obtain ⟨a, b, k', hk', rfl⟩ := hI.2.1 x
  show f (mH a * nH b * k' * k) = _
  rw [mul_assoc, h.1.2.1, h.1.2.1, h.2 _ hk', h.2 _ ((EvenUnitaryIntegralPoints n v).mul_mem hk' hk)]
theorem sph_flat (hI : IwasawaProperties n v) {du} {W : ZZ 𝔉 → FnL n v} {lam : ZZ 𝔉 → ℂ} {f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (h : ∀ z, IsSph (W z) (f z)) (hf : (fun z => lam z • W z) ∈ flatWhittakerFamilies 𝔉 Λ du) :
    FlatSec 𝔉 Λ du fun z => lam z • f z := by
  refine ⟨fun z => isSec_smul (h z).1 _, fun k hk => ?_, open_of_sub (EvenUnitaryIntegralPoints n v) isOpen_evenIntegralSubgroup fun k hk z => ?_⟩
  · convert hf using 2 with z
    show lam z • f z k = _
    rw [(h z).2 k hk]
  · funext x
    exact congrArg (fun t => lam z • t) (congrFun (rightTranslate_sphericalSection hI (h z) hk) x)
theorem exF (hI : IwasawaProperties n v) (hC : CasselmanShalikaFamilies ψ 𝔉) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ)
    {χ : ZZ 𝔉} (hχ : IsSat 𝔉 χ) : ∃ (W : ZZ 𝔉 → FnL n v) (lam : ZZ 𝔉 → ℂ) (f f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
      (∀ z, IsTensorCasselmanShalika ψ (yV 𝔉 χ z) (W z)) ∧ (∀ z, IsTensorCasselmanShalika ψ (yD (yV 𝔉 χ z)) (dualWhittakerFunction₂ (W z))) ∧
      (∀ z, dualWhittakerFunction₂ (dualWhittakerFunction₂ (W z)) = W z) ∧ Laurent (residueCardAbove v) lam ∧ lam ≠ 0 ∧
      (∀ z, IsSph (W z) (f z)) ∧ (∀ z, IsSph (dualWhittakerFunction₂ (W z)) (f' z)) ∧
      FlatSec 𝔉 Λ false (fun z => lam z • f z) ∧ FlatSec 𝔉 Λ true (fun z => lam z • f' z) := by
  have hn := sat_norm hC ho hu hχ
  obtain ⟨W, lam, h1, -, -, l1, l0, hfl, -, -⟩ := ((hC ho).2 hu).2 χ Λ hχ hJ
  have s1 := fun z => (hC ho).1 _ _ (y_ne hn z) (h1 z)
  have s2 := fun z => (hC ho).1 _ _ (yD_ne_zero (y_ne hn z)) (s1 z).2.2.2.1
  choose f hf using fun z => ((hA false).2.sph (W z) (s1 z).2.2.1).exists
  choose f' hf' using fun z => ((hA true).2.sph (dualWhittakerFunction₂ (W z)) (s2 z).2.2.1).exists
  refine ⟨W, lam, f, f', h1, fun z => (s1 z).2.2.2.1, fun z => (s1 z).2.2.2.2.1, l1, l0, hf, hf',
    sph_flat hI hf hfl, sph_flat hI hf' ?_⟩
  have := (hA false).1.dual _ hfl
  exact this
theorem evenUnitaryZetaIntegral_smul₂ (W : LocalOddUnitary n v → ℂ) (c : ℂ) (f : LocalEvenUnitary n v → FnL n v) : EvenUnitaryZetaIntegral W (c • f) = c * EvenUnitaryZetaIntegral W f := by
  unfold EvenUnitaryZetaIntegral
  rw [← quotientIntegral_mul_left]
  congr 1
  funext h
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
theorem Mint_smul_eq_mul (c : ℂ) (f : LocalEvenUnitary n v → FnL n v) (x a) : SiegelIntertwiningIntegral (c • f) x a = c * SiegelIntertwiningIntegral f x a := by
  unfold SiegelIntertwiningIntegral
  rw [← integral_const_mul]
  rfl
end UnitaryLift.SphericalSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalSections
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift.Gm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}

def Apr (t : Ov v → Fin (2 * n + 1) → ℂ) (y : Ov v → Fin n → ℂ) : ℂ :=
  ∏ w, ∏ a, ∏ i, (1 - t w a * y w i * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ))
theorem q_ne (w : Ov v) : (qv w.1 : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ w.1
theorem laurent_residueCard_cpow_neg (𝔉 : FamilyOverPlaces n v) (j : FamilyBlockIndex 𝔉) : Laurent (residueCardAbove v) fun z : ZZ 𝔉 => (qv j.1.1 : ℂ) ^ (-z j) := by
  have := Laurent.inv_var (hq v) (σ := FamilyBlockIndex 𝔉) j
  convert this using 2 with z
  rw [qv_placeOver_eq_qE, Complex.cpow_neg]; rfl
theorem laurent_residueCard_cpow (𝔉 : FamilyOverPlaces n v) (j : FamilyBlockIndex 𝔉) : Laurent (residueCardAbove v) fun z : ZZ 𝔉 => (qv j.1.1 : ℂ) ^ (z j) := by
  have := Laurent.poly (q := residueCardAbove v) (MvPolynomial.X j : MvPolynomial (FamilyBlockIndex 𝔉) ℂ)
  convert this using 2 with z
  rw [qv_placeOver_eq_qE]; simp [powerPoint]
theorem lyV (χ : ZZ 𝔉) (w i) : Laurent (residueCardAbove v) fun z => yV 𝔉 χ z w i :=
  (Laurent.const _).mul (laurent_residueCard_cpow_neg 𝔉 ⟨w, (𝔉 w).β.blk i⟩)
theorem lyD (χ : ZZ 𝔉) (hn : ∀ j, ‖χ j‖ = 1) (w i) : Laurent (residueCardAbove v) fun z => yD (yV 𝔉 χ z) w i := by
  have := (Laurent.const (q := residueCardAbove v) (χ ⟨cO w, (𝔉 (cO w)).β.blk i⟩)⁻¹).mul (laurent_residueCard_cpow 𝔉 ⟨cO w, (𝔉 (cO w)).β.blk i⟩)
  convert this using 2 with z
  simp only [yD, yV, Fam.y, zc]
  rw [mul_inv, Complex.cpow_neg, inv_inv]
theorem laurent_iAs {y : ZZ 𝔉 → Ov v → Fin n → ℂ} (h : ∀ w i, Laurent (residueCardAbove v) fun z => y z w i) :
    Laurent (residueCardAbove v) fun z => invAsaiLValueAtOne (y z) := by
  have one : ∀ {G : ZZ 𝔉 → ℂ}, Laurent (residueCardAbove v) G → Laurent (residueCardAbove v) fun z => 1 - G z := fun h => lsub (Laurent.const 1) h
  unfold invAsaiLValueAtOne
  by_cases hs : Split v
  · simp only [if_pos hs]
    refine LC.laurent_finset_prod₂ _ fun i _ => LC.laurent_finset_prod₂ _ fun j _ => one ?_
    simp only [div_eq_mul_inv]
    exact ((h _ _).mul (h _ _)).mul (Laurent.const _)
  · simp only [if_neg hs]
    refine (LC.laurent_finset_prod₂ _ fun i _ => one ((h _ _).mul (Laurent.const _))).mul
      (LC.laurent_finset_prod₂ _ fun i _ => LC.laurent_finset_prod₂ _ fun j _ => one ?_)
    simp only [div_eq_mul_inv]
    exact ((h _ _).mul (h _ _)).mul (Laurent.const _)
theorem laurent_rankinSelbergEulerProduct (t : Ov v → Fin (2 * n + 1) → ℂ) {y : ZZ 𝔉 → Ov v → Fin n → ℂ}
    (h : ∀ w i, Laurent (residueCardAbove v) fun z => y z w i) : Laurent (residueCardAbove v) fun z => Apr t (y z) :=
  LC.laurent_finset_prod₂ _ fun w _ => LC.laurent_finset_prod₂ _ fun a _ => LC.laurent_finset_prod₂ _ fun i _ => lsub (Laurent.const 1)
    (((Laurent.const _).mul (h _ _)).mul (Laurent.const _))
theorem bij (hu : IsUnramifiedFamily 𝔉) (w) : Function.Bijective (𝔉 w).β.blk := ⟨(hu w).1, (𝔉 w).β.surj⟩
theorem gN_eq_Apr (hu : IsUnramifiedFamily 𝔉) {ℓ : LTv n v} {t} (hL : IsUnramifiedLocalFactor ℓ t) {χ : ZZ 𝔉} (hχ : IsSat 𝔉 χ) (z) :
    gN 𝔉 ℓ z = Apr t (yV 𝔉 χ z) := by
  have H := hL 𝔉 χ hu hχ
  have e1 : eps 𝔉 ℓ (fun j => z j + 1 / 2) = 1 := Finset.prod_eq_one fun j _ => by
    simp [(H j).1, (H j).2.1]
  rw [gN, e1, one_mul, iL, Apr, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_comm, ← (bij hu w).prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [((H ⟨w, (𝔉 w).β.blk i⟩).2.2 _).1]
  refine Finset.prod_congr rfl fun a _ => ?_
  show 1 - t w a * χ ⟨w, (𝔉 w).β.blk i⟩ * (qv w.1 : ℂ) ^ (-(z ⟨w, (𝔉 w).β.blk i⟩ + 1 / 2)) =
    1 - t w a * (χ ⟨w, (𝔉 w).β.blk i⟩ * (qv w.1 : ℂ) ^ (-z ⟨w, (𝔉 w).β.blk i⟩)) * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ)
  rw [show -(z ⟨w, (𝔉 w).β.blk i⟩ + 1 / 2) = -z ⟨w, (𝔉 w).β.blk i⟩ + (-1 / 2 : ℂ) by ring,
    Complex.cpow_add _ _ (q_ne w)]
  ring
theorem gammaFactor_eq_of_isSatake (hu : IsUnramifiedFamily 𝔉) {ℓ : LTv n v} {t} (hL : IsUnramifiedLocalFactor ℓ t) {χ : ZZ 𝔉} (hχ : IsSat 𝔉 χ)
    (hs : ∀ w (u : ℂ), ∏ a, (1 - t (cO w) a * u) = ∏ a, (1 - (t w a)⁻¹ * u)) (z) :
    gD 𝔉 ℓ z = Apr t (yD (yV 𝔉 χ z)) := by
  have H := hL 𝔉 χ hu hχ
  rw [gD, iLd, Apr, Fintype.prod_sigma]
  refine Eq.trans ?_ (prod_comp_conjPlaceOver₂ fun w => ∏ a, ∏ i, (1 - t w a * yD (yV 𝔉 χ z) w i * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ)))
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_comm, ← (bij hu w).prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [((H ⟨w, (𝔉 w).β.blk i⟩).2.2 _).2]
  simp only [mul_assoc]
  rw [hs]
  refine Finset.prod_congr rfl fun a _ => ?_
  have e : yD (yV 𝔉 χ z) (cO w) i = (χ ⟨w, (𝔉 w).β.blk i⟩)⁻¹ * (qv w.1 : ℂ) ^ (z ⟨w, (𝔉 w).β.blk i⟩) := by
    show (yV 𝔉 χ z (cO (cO w)) i)⁻¹ = _
    rw [conjPlaceOver_conjPlaceOver]
    simp only [yV, Fam.y, zc]
    rw [mul_inv, Complex.cpow_neg, inv_inv]
  have e2 : qv (cO w).1 = qv w.1 := by rw [qv_placeOver_eq_qE, qv_placeOver_eq_qE]
  rw [e, e2]
  show 1 - (t w a)⁻¹ * ((χ ⟨w, (𝔉 w).β.blk i⟩)⁻¹ * (qv w.1 : ℂ) ^ (-(1 / 2 - z ⟨w, (𝔉 w).β.blk i⟩))) = _
  rw [show -(1 / 2 - z ⟨w, (𝔉 w).β.blk i⟩) = z ⟨w, (𝔉 w).β.blk i⟩ + (-1 / 2 : ℂ) by ring,
    Complex.cpow_add _ _ (q_ne w)]
  ring
theorem prod_conj_eq_of_unitaryCasselmanShalikaFormula {t : Ov v → Fin (2 * n + 1) → ℂ} {W : LocalOddUnitary n v → ℂ} (h : UnitaryCasselmanShalikaFormula t W) (w) (u : ℂ) :
    ∏ a, (1 - t (cO w) a * u) = ∏ a, (1 - (t w a)⁻¹ * u) := by
  unfold UnitaryCasselmanShalikaFormula at h
  split_ifs at h with hs
  · exact Finset.prod_congr rfl fun a _ => by rw [(h.1 w a).2]
  · obtain ⟨z, hz, -⟩ := h
    have key : ∀ g : ℂ → ℂ, ∏ a, g (uEig z a) = (∏ i, g (z i)) * (∏ i, g ((z i)⁻¹ : ℂˣ)) * g 1 := fun g => by
      simp only [uEig, Function.comp]
      rw [(ixE n).symm.prod_comp (fun b => g (Sum.elim (symplecticEigenvalues z) (fun _ => 1) b))]
      simp [Fintype.prod_sum_type, symplecticEigenvalues]
    rw [conjPlaceOver_of_not_split hs, hz w, key fun x => 1 - x * u, key fun x => 1 - x⁻¹ * u]
    simp only [Units.val_inv_eq_inv_val, inv_inv, inv_one]
    ring
theorem far_t (t : Ov v → Fin (2 * n + 1) → ℂ) : ∃ X : ℝ, ∀ r : ℝ, X < r → ∀ w a,
    ‖t w a‖ * residueCardAbove v ^ (-r) < residueCardAbove v ^ (1 / 2 : ℝ) := by
  have hq := hq v
  set T : ℝ := 1 + ∑ w, ∑ a, ‖t w a‖ with hT
  have T1 : 1 ≤ T := by
    have : 0 ≤ ∑ w, ∑ a, ‖t w a‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨Real.logb (residueCardAbove v) T, fun r hr w a => ?_⟩
  have q0 : 0 < residueCardAbove v := by linarith
  have h1 : ‖t w a‖ ≤ T := by
    have a1 : ‖t w a‖ ≤ ∑ a, ‖t w a‖ := Finset.single_le_sum (f := fun a => ‖t w a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    have a2 : ∑ a, ‖t w a‖ ≤ ∑ w, ∑ a, ‖t w a‖ := Finset.single_le_sum (f := fun w => ∑ a, ‖t w a‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ w)
    linarith
  have h2 : residueCardAbove v ^ (-r) < T⁻¹ := by
    have : residueCardAbove v ^ (-r) < residueCardAbove v ^ (-(Real.logb (residueCardAbove v) T)) := Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
    rwa [Real.rpow_neg q0.le (Real.logb _ _), Real.rpow_logb q0 hq.ne' (by linarith)] at this
  have h3 : 1 ≤ residueCardAbove v ^ (1 / 2 : ℝ) := Real.one_le_rpow hq.le (by norm_num)
  have T0 : 0 < T := by linarith
  calc ‖t w a‖ * residueCardAbove v ^ (-r) ≤ T * residueCardAbove v ^ (-r) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg q0.le _)
    _ < T * T⁻¹ := mul_lt_mul_of_pos_left h2 T0
    _ = 1 := mul_inv_cancel₀ T0.ne'
    _ ≤ _ := h3
end UnitaryLift.SphericalSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalSections
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift.Gm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}

theorem zetaIntegral_sphericalSection_eq (C : Ctx ψ 𝔉 𝒲 Λ θ) {du} {W₀} (hW : W₀ ∈ 𝒲) {t : Ov v → Fin (2 * n + 1) → ℂ}
    {y : ZZ 𝔉 → Ov v → Fin n → ℂ} (ly : ∀ w i, Laurent (residueCardAbove v) fun z => y z w i) {lam : ZZ 𝔉 → ℂ}
    (l1 : Laurent (residueCardAbove v) lam) {F : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hF : FlatSec 𝔉 Λ du fun z => lam z • F z)
    (X : ℝ) (hz : ∀ z ∈ half (FamilyBlockIndex 𝔉) du X, EvenUnitaryZetaIntegral W₀ (F z) * Apr t (y z) = invAsaiLValueAtOne (y z)) (z) (hs : sgn 𝔉 du z ∈ shiftedOrthantTubeDomain _ θ) :
    EvenUnitaryZetaIntegral W₀ (lam z • F z) * Apr t (y z) = lam z * invAsaiLValueAtOne (y z) := by
  have hq := hq v
  obtain ⟨P, Q, lP, lQ, E⟩ := C.pqT hF hW
  have lA := laurent_rankinSelbergEulerProduct t ly
  have lI := laurent_iAs ly
  have key := laurent_eq_of_eqOn_open hq (lP.mul lA) ((l1.mul lI).mul lQ) (half_open du (max X θ)) (half_ne du (max X θ)) fun z' hz' => by
    have h1 : z' ∈ half (FamilyBlockIndex 𝔉) du X := fun i => (le_max_left _ _).trans_lt (hz' i)
    have h2 : sgn 𝔉 du z' ∈ shiftedOrthantTubeDomain _ θ := fun i => by
      have := (le_max_right X θ).trans_lt (hz' i)
      have c := C.lt
      cases du <;> simp [sgn] at this ⊢ <;> linarith
    have e1 := (E z' h2).2.1
    have e2 := hz z' h1
    rw [← e1, evenUnitaryZetaIntegral_smul₂]
    linear_combination lam z' * Q z' * e2
  have e := E z hs
  refine mul_right_cancel₀ e.1 ?_
  have k := key z
  rw [← e.2.1] at k
  linear_combination k
theorem norm_familySatakeParameter {χ : ZZ 𝔉} (hn : ∀ j, ‖χ j‖ = 1) (z w i) :
    ‖yV 𝔉 χ z w i‖ = residueCardAbove v ^ (-(z ⟨w, (𝔉 w).β.blk i⟩).re) := by
  have q0 : 0 < qv w.1 := residueCard_pos₃ _
  simp only [yV, Fam.y, zc]
  rw [norm_mul, hn, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0, qv_placeOver_eq_qE, Complex.neg_re]
theorem unr_main (hI : IwasawaProperties n v) (C : Ctx ψ 𝔉 𝒲 Λ θ) (h23 : UnramifiedZetaComputation n ψ) (hC : CasselmanShalikaFamilies ψ 𝔉) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉)
    {χ : ZZ 𝔉} (hχ : IsSat 𝔉 χ) {mn md} (hM : IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md) {ℓ : LTv n v} {a b} {W₀} (hW : W₀ ∈ 𝒲)
    {t} (hs : IsNormalizedSphericalOddUnitary W₀) (hc : UnitaryCasselmanShalikaFormula t W₀) (hL : IsUnramifiedLocalFactor ℓ t) (hG : IsGamma 𝔉 Λ 𝒲 a b) (z) :
    a z * gN 𝔉 ℓ z * (md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) = mn z * invAsaiLValueAtOne (yV 𝔉 χ z) * (b z * gD 𝔉 ℓ z) := by
  have hq := hq v
  have hn := sat_norm hC ho hu hχ
  obtain ⟨W, lam, f, f', c1, c2, dd, l1, l0, sf, sf', ff, ff'⟩ := exF hI hC ho hu C.api C.jac hχ
  obtain ⟨D, m, ρ, g, hD⟩ := C.rat true _ ff'
  obtain ⟨la, lb, -, η, hη, fe⟩ := hG
  have S : ∀ y x c, md y * ∑ l, ρ l y * g l y x c = D y * mn y * (lam y * f y x c) := fun y x c => by
    have lg : Laurent (residueCardAbove v) fun w => ∑ l, ρ l w * g l w x c :=
      LC.lsum _ fun l _ => (hD.2.2.1 l).1.mul ((C.api _).2.lau _ (hD.2.2.1 l).2 x c)
    have lF : Laurent (residueCardAbove v) fun w => lam w * f w x c := (C.api false).2.lau _ ff x c
    obtain ⟨B, hB⟩ := exists_bound_abs_re y
    obtain ⟨X, hX⟩ := hD.2.2.2 B
    obtain ⟨X', hX'⟩ := hM.2.2.2.2 B
    have e : (fun s : ℂ => md (fun j => y j + s) * ∑ l, ρ l (fun j => y j + s) * g l (fun j => y j + s) x c) =
        fun s => D (fun j => y j + s) * mn (fun j => y j + s) * (lam (fun j => y j + s) * f (fun j => y j + s) x c) :=
      LF.eq_of_half ((ldiff hq hM.2.1 y).mul (ldiff hq lg y)) ((ldiff hq (hD.1.mul hM.1) y).mul (ldiff hq lF y))
        (-1) (max X X') (by norm_num) fun s hs => by
        have e1 := (hX y hB s (by simp only [dualSignReal, if_true]; linarith [le_max_left X X']) x c).2
        have e2 := (hX' y hB s (by simp only [dualSignReal, if_true]; linarith [le_max_right X X'])
          (dualWhittakerFunction₂ (W fun j => y j + s)) (f' fun j => y j + s) (f fun j => y j + s)
          (by simpa [yS] using c2 _) (sf' _) (by rw [dd]; exact sf _) x c).2
        beta_reduce at e1
        rw [Mint_smul_eq_mul] at e1
        linear_combination (-(md fun j => y j + s)) * e1 + D (fun j => y j + s) * lam (fun j => y j + s) * e2
    simpa using congrFun e 0
  have key1 : ∀ y ∈ strip (FamilyBlockIndex 𝔉) (1 / 2 - θ), md y * ∑ l, ρ l y * EvenUnitaryZetaIntegral W₀ (g l y) = D y * mn y * EvenUnitaryZetaIntegral W₀ (lam y • f y) := fun y hy => by
    have e := C.zetaIntegral_sum_smul (fun l => (hD.2.2.1 l).2) hW hy fun l => md y * ρ l y
    have e' : (∑ l, (md y * ρ l y) • g l y) = (D y * mn y) • (lam y • f y) := by
      funext x c
      have := S y x c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at this ⊢
      simpa only [mul_assoc] using this
    rw [e', evenUnitaryZetaIntegral_smul₂] at e
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  obtain ⟨X₁, hX₁⟩ := far_t t
  have wh := C.wm.2.1 W₀ hW
  have T1 := zetaIntegral_sphericalSection_eq C hW (lyV χ) l1 ff (max X₁ 0) fun y hy => (h23 ho W₀ t _ _ _ hs wh hc (c1 y) (y_ne hn y) (sf y)
    fun w a i => by
      rw [norm_mul, norm_familySatakeParameter hn, qv_placeOver_eq_qE]
      exact hX₁ _ (by simpa using (le_max_left _ _).trans_lt (hy _)) w a).2
  have T2 := zetaIntegral_sphericalSection_eq C hW (lyD χ hn) l1 ff' (max X₁ 0) fun y hy => (h23 ho W₀ t _ _ _ hs wh hc (c2 y)
    (yD_ne_zero (y_ne hn y)) (sf' y) fun w a i => by
      have e : ‖yD (yV 𝔉 χ y) w i‖ = residueCardAbove v ^ (-(-(y ⟨cO w, (𝔉 (cO w)).β.blk i⟩).re)) := by
        simp only [yD]
        rw [norm_inv, norm_familySatakeParameter hn, Real.rpow_neg (hq.le.trans' zero_le_one), inv_inv, neg_neg]
      rw [norm_mul, e, qv_placeOver_eq_qE]
      exact hX₁ _ (by simpa using (le_max_left _ _).trans_lt (hy _)) w a).2
  have sym := prod_conj_eq_of_unitaryCasselmanShalikaFormula hc
  have gNe := gN_eq_Apr hu hL hχ
  have gDe := gammaFactor_eq_of_isSatake hu hL hχ sym
  have lgN : Laurent (residueCardAbove v) (gN 𝔉 ℓ) := by rw [show gN 𝔉 ℓ = _ from funext gNe]; exact laurent_rankinSelbergEulerProduct t (lyV χ)
  have lgD : Laurent (residueCardAbove v) (gD 𝔉 ℓ) := by rw [show gD 𝔉 ℓ = _ from funext gDe]; exact laurent_rankinSelbergEulerProduct t (lyD χ hn)
  have lX := hD.1.mul l1
  have X0 := lne hq hD.1 l1 (ne_zero_of_nonzeroOnDiagonalLines hD.2.1) l0
  have lA := (la.mul lgN).mul (hM.2.1.mul (laurent_iAs (lyD χ hn)))
  have lB := (hM.1.mul (laurent_iAs (lyV χ))).mul (lb.mul lgD)
  refine laurent_mul_left_cancel₂ hq lX X0 lA lB (laurent_eq_of_eqOn_open hq (lX.mul lA) (lX.mul lB) (strip_open (min η (1 / 2 - θ)))
    (strip_ne (lt_min hη (by linarith [C.lt]))) fun y hy => ?_) z
  have y1 : y ∈ strip (FamilyBlockIndex 𝔉) (1 / 2 - θ) := strip_mono (min_le_right _ _) hy
  have h1 := key1 y y1
  have h2 := fe W₀ hW _ D m ρ g ff' hD y (strip_mono (min_le_left _ _) hy)
  have t1 := T1 y (sgn_strip false y1)
  have t2 := T2 y (sgn_strip true y1)
  rw [← gNe] at t1
  rw [← gDe] at t2
  beta_reduce at h2
  linear_combination (-(D y * a y * gN 𝔉 ℓ y * md y)) * t2 + (D y * mn y * b y * gD 𝔉 ℓ y) * t1 +
    gN 𝔉 ℓ y * gD 𝔉 ℓ y * (-(md y) * h2 + b y * h1)
end UnitaryLift.SphericalSections
namespace UnitaryLift
theorem tUnr' (hI : IwasawaPropertiesAll) (hF : FlatFamiliesAll) (hS : SectionPropertiesAll) (hR : IntertwiningRationalityAll) (h22a : LocalZetaIntegralRationalAll) (h23 : UnramifiedZetaIntegralAll) (hC : CasselmanShalikaFamiliesAll) : UnramifiedFamilyComputation := by
  intro E _ _ _ n v ψ hn hok 𝔉 𝒲 ho hu χ hχ mn md hM 𝒲' ℓ Λ a b θ hθ hW hE hex hΛ hG z
  obtain ⟨W₀, hW₀, t, hs, hc, hL⟩ := hex
  exact SphericalSections.unr_main (hI E n v ψ hn hok) (Gm.mkCtx hF hS hR h22a hn hok (le_max_right θ 0) (max_lt hθ (by norm_num)) hW
    (Gm.exponentBound_mono₂ hE (le_max_left θ 0)) hΛ fun W h F hF' => Gm.zetaIntegrableOnCosets_of_smooth (hW.1.2.2.1 W h) hF')
    (h23 E n v ψ hn hok) (hC E n v ψ hn hok 𝔉 𝒲') ho hu hχ hM hW₀ hs hc hL hG z
theorem tUnr (hU : UnramifiedFamilyComputation) (hMs : SphericalIntertwiningFactorAll) (hC : CasselmanShalikaFamiliesAll) : UnramifiedComputationAll := by
  intro E _ _ _ n v ψ hn hok 𝔉 𝒲 ho hu χ hχ
  have hnn := SphericalSections.sat_norm (hC E n v ψ hn hok 𝔉 𝒲) ho hu hχ
  obtain ⟨mn, md, l1, l2, m0, nd, hsp, hfar⟩ := hMs E n v ψ hn hok 𝔉 𝒲 ho hu χ hχ hnn true
  exact ⟨mn, md, l1, l2, m0, SymplecticTransfer.LocalZetaIntegrals.ne_zero_of_nonzeroOnDiagonalLines nd, fun hs z => by simpa [yS] using hsp hs z,
    hU E n v ψ hn hok 𝔉 𝒲 ho hu χ hχ mn md ⟨l1, l2, m0, nd, hfar⟩⟩
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalSections
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift.Gm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}

variable (w : Ov v) (u : ℂ)
def dG (g : LocalOddUnitary n v) : ℝ := ‖(toGL w g).val.det‖
theorem zero_lt_dG (g : LocalOddUnitary n v) : 0 < dG w g := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero _)
theorem oddUnitaryDet_mul (g h : LocalOddUnitary n v) : dG w (g * h) = dG w g * dG w h := by simp [dG, Matrix.det_mul]
theorem dG_eq_one_of_mem_KG {g : LocalOddUnitary n v} (h : g ∈ OddUnitaryIntegralPoints n v) : dG w g = 1 := norm_det_integralGLSubgroup ((toGL_mem_integralGLSubgroup w).2 h)
def cG (g : LocalOddUnitary n v) : ℂ := ((dG w g : ℝ) : ℂ) ^ u
theorem cG_mul (g h : LocalOddUnitary n v) : cG w u (g * h) = cG w u g * cG w u h := by
  simp only [cG, oddUnitaryDet_mul, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (zero_lt_dG w g).le (zero_lt_dG w h).le _
theorem cG_K {g : LocalOddUnitary n v} (h : g ∈ OddUnitaryIntegralPoints n v) : cG w u g = 1 := by simp [cG, dG_eq_one_of_mem_KG w h]
theorem cG_one : cG w u (1 : LocalOddUnitary n v) = 1 := cG_K w u (one_mem _)
theorem cG_neg (g : LocalOddUnitary n v) : cG w (-u) g * cG w u g = 1 := by
  have h0 : ((dG w g : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_dG w g).ne'
  simp only [cG]
  rw [Complex.cpow_neg, inv_mul_cancel₀]
  simp [Complex.cpow_eq_zero_iff, h0]
theorem norm_inv_det (a : LocalSiegelLevi n v) (w : Ov v) : ‖evO w (a⁻¹).val.det‖ = ‖evO w a.val.det‖⁻¹ := by
  have := congrArg (fun x => ‖evO w x‖) (Matrix.det_mul (a⁻¹).val a.val)
  simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, map_one, norm_one, map_mul, norm_mul] at this
  exact eq_inv_of_mul_eq_one_left this.symm
theorem dG_mG_eq_norm_det_div (a : LocalSiegelLevi n v) : dG w (mG a) = ‖(gw w a).val.det‖ / ‖(gw (cO w) a).val.det‖ := by
  simp only [dG, toGL_det, placeComponent_det, mat_oddLevi, det_fromBlocks_zero₂₁, det_one, mul_one, det_conjTranspose, map_mul, norm_mul]
  rw [show (star (a⁻¹).val.det) = star (a⁻¹).val.det from rfl, norm_semilocalEval_star, norm_inv_det, div_eq_mul_inv]
theorem twistCharacter_emb_skewUnipotent (b : Skew n (SemilocalCompletion v)) : cG w u (emb (nH b)) = 1 := by
  have : dG w (emb (nH b)) = 1 := by
    simp [dG, toGL_det, mat_emb, mat_siegelUnipotent₃]
  simp [cG, this]
theorem twistCharacter_levi_star (a : LocalSiegelLevi n v) : cG w u (mG (stU a)) = cG w u (mG a) := by
  have : dG w (mG (stU a)) = dG w (mG a) := by
    have c2 : ∀ (x : SemilocalCompletion v) (t : Ov v), t = w → ‖evO t x‖ = ‖evO w x‖ := by rintro x _ rfl; rfl
    simp only [dG_mG_eq_norm_det_div, placeComponent_det, det_outerInvolution, norm_semilocalEval_star, norm_inv_det]
    rw [c2 _ _ (conjPlaceOver_conjPlaceOver w), inv_div_inv]
  simp [cG, this]
theorem twistCharacter_levi_mul (a b : LocalSiegelLevi n v) : cG w u (mG (a * b)) = cG w u (mG a) * cG w u (mG b) := by
  rw [← cG_mul]; simp only [mG, map_mul]
theorem twistCharacter_levi_one : cG w u (mG (1 : LocalSiegelLevi n v)) = 1 := by
  have : mG (1 : LocalSiegelLevi n v) = 1 := by simp only [mG, map_one]
  rw [this, cG_one]
theorem cG_dual (a : LocalSiegelLevi n v) : cG w u (mG (dSign n _ * stU a)) = cG w u (mG a) := by
  rw [twistCharacter_levi_mul, twistCharacter_levi_star, cG_K w u (emb_mem_oddUnitaryIntegralPoints_iff.2 (evenLevi_mem_evenIntegralSubgroup_iff.2 signDiagonal_mem_integralGL)), one_mul]
def twS (F : LocalEvenUnitary n v → FnL n v) : LocalEvenUnitary n v → FnL n v := fun x g => cG w u (emb x) * cG w u (mG g) * F x g
theorem Mint_twS (F : LocalEvenUnitary n v → FnL n v) (x a) : SiegelIntertwiningIntegral (twS w u F) x a = cG w u (emb x) * cG w u (mG a) * SiegelIntertwiningIntegral F x a := by
  unfold SiegelIntertwiningIntegral
  rw [← integral_const_mul]
  congr 1
  funext b
  have e : cG w u (emb ((w0 n _)⁻¹ * nH b * x)) = cG w u (emb x) := by
    rw [map_mul, map_mul, cG_mul, cG_mul, twistCharacter_emb_skewUnipotent, cG_K w u (emb_mem_oddUnitaryIntegralPoints_iff.2 (inv_mem antidiagWeyl_mem_evenUnitaryIntegralPoints)), one_mul, one_mul]
  simp only [twS, e, cG_dual]
theorem ZH_cG_mul_twS (W : LocalOddUnitary n v → ℂ) (F : LocalEvenUnitary n v → FnL n v) : EvenUnitaryZetaIntegral (fun g => cG w (-u) g * W g) (twS w u F) = EvenUnitaryZetaIntegral W F := by
  unfold EvenUnitaryZetaIntegral
  congr 1
  funext h
  have := cG_neg w u (emb h)
  simp only [twS, twistCharacter_levi_one, mul_one]
  linear_combination (W (emb h) * F h 1) * this
theorem isSection_twist_shift {du} (ap : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (hs : cP w.1 ≠ w.1) {z : ZZ 𝔉} {F} (h : IsSec (WhittakerModelOverPlaces 𝔉 ψ du z) 0 F) :
    IsSec (WhittakerModelOverPlaces 𝔉 ψ du (shift 𝔉 w u z)) 0 (twS w u F) := by
  refine ⟨fun x => ?_, fun a b x => ?_, ?_⟩
  · obtain ⟨Fl, hF, e⟩ := ap.surj z _ (h.1 x)
    have := Submodule.smul_mem _ (cG w u (emb x)) (ap.mem Fl hF (shift 𝔉 w u z))
    convert this using 1
    funext g
    simp only [twS, Pi.smul_apply, smul_eq_mul]
    rw [ap.shift Fl hF w hs z u g, e, mul_assoc]
    congr 2
    simp only [cG, dG_mG_eq_norm_det_div]
  · funext g
    simp only [twS, h.2.1 a b x, Pi.smul_apply, smul_eq_mul, rt, map_mul, cG_mul, twistCharacter_emb_skewUnipotent, twistCharacter_levi_mul, mul_one]
    ring
  · obtain ⟨J, hJ, e⟩ := smooth_iff_exists_open_subgroup.1 h.2.2
    refine smooth_iff_exists_open_subgroup.2 ⟨J ⊓ EvenUnitaryIntegralPoints n v, hJ.inter isOpen_evenIntegralSubgroup, fun k hk => ?_⟩
    funext x g
    have := congrFun (congrFun (e k hk.1) x) g
    simp only [rt] at this
    simp only [twS, rt, map_mul, cG_mul, cG_K w u (emb_mem_oddUnitaryIntegralPoints_iff.2 hk.2), mul_one, this]
end UnitaryLift.SphericalSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalSections
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift.Gm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}

variable {𝒲' : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ' : ℝ}
theorem tw_line (hIw : IwasawaProperties n v) (C : Ctx ψ 𝔉 𝒲 Λ θ) (C' : Ctx ψ 𝔉 𝒲' Λ θ') (h22b : LocalZetaConstantNonzero ψ 𝔉 𝒲) (w : Ov v)
    (hs : cP w.1 ≠ w.1) (u : ℂ) (hT : ∀ W ∈ 𝒲, (fun g => cG w (-u) g * W g) ∈ 𝒲') {a b a' b'}
    (hG : IsGamma 𝔉 Λ 𝒲 a b) (hG' : IsGamma 𝔉 Λ 𝒲' a' b') (z z' : ZZ 𝔉) (hz : z' = shift 𝔉 w u z) :
    a z * b' z' = a' z' * b z := by
  have hq := hq v
  have gd := (C.api true).1.good z
  obtain ⟨W, hW, f, c, hf, hP, c0, hZ⟩ := h22b C.wm Λ C.api true z _ le_rfl gd.ne gd.rinv
  have hsec : IsSec (WhittakerModelOverPlaces 𝔉 ψ true z') 0 (twS w u (f z)) :=
    hz ▸ isSection_twist_shift w u (C.api true).1 hs ⟨hP, (hf.1 z).2⟩
  obtain ⟨f', hf', e⟩ := (C'.api true).2.ext z' _ hsec
  have ln : ∀ s : ℂ, f' (fun j => z' j + s) = twS w u (f fun j => z j + s) := fun s => by
    funext x g
    obtain ⟨a, b, k, hk, rfl⟩ := hIw.2.1 x
    rw [((C'.api true).2.line f' hf' z' s).2 a b k hk g, e]
    simp only [twS]
    rw [((C.api true).2.line f hf z s).2 a b k hk g]
    ring
  have hW' := hT W hW
  have hZ' : ∀ s : ℂ, EvenUnitaryZetaIntegral (fun g => cG w (-u) g * W g) (f' fun i => z' i + s) = c := fun s => by
    rw [ln, ZH_cG_mul_twS]; exact (hZ s).2
  obtain ⟨D, m, ρ, g, hM⟩ := C.rat true f hf
  obtain ⟨D', m', ρ', g', hM'⟩ := C'.rat true f' hf'
  obtain ⟨B, hB⟩ := exists_bound_abs_re z
  obtain ⟨B', hB'⟩ := exists_bound_abs_re z'
  obtain ⟨X, hX⟩ := hM.2.2.2 (max B B')
  obtain ⟨X', hX'⟩ := hM'.2.2.2 (max B B')
  have lg : ∀ x y, Laurent (residueCardAbove v) fun w => ∑ l, ρ l w * g l w x y := fun x y =>
    LC.lsum _ fun l _ => (hM.2.2.1 l).1.mul ((C.api _).2.lau _ (hM.2.2.1 l).2 x y)
  have lg' : ∀ x y, Laurent (residueCardAbove v) fun w => ∑ l, ρ' l w * g' l w x y := fun x y =>
    LC.lsum _ fun l _ => (hM'.2.2.1 l).1.mul ((C'.api _).2.lau _ (hM'.2.2.1 l).2 x y)
  have gm : ∀ x y, (fun s : ℂ => D' (fun j => z' j + s) * (cG w u (emb x) * cG w u (mG y) *
      ∑ l, ρ l (fun j => z j + s) * g l (fun j => z j + s) x y)) =
      fun s => D (fun j => z j + s) * ∑ l, ρ' l (fun j => z' j + s) * g' l (fun j => z' j + s) x y := fun x y =>
    LF.eq_of_half ((ldiff hq hM'.1 z').mul ((ldiff hq (lg x y) z).const_mul _)) ((ldiff hq hM.1 z).mul (ldiff hq (lg' x y) z'))
      (-1) (max X X') (by norm_num) fun s hs => by
      have e1 := (hX z (fun j => (hB j).trans (le_max_left _ _)) s
        (by simp only [dualSignReal, if_true]; linarith [le_max_left X X']) x y).2
      have e2 := (hX' z' (fun j => (hB' j).trans (le_max_right _ _)) s
        (by simp only [dualSignReal, if_true]; linarith [le_max_right X X']) x y).2
      rw [ln, Mint_twS] at e2
      rw [← e1, ← e2]; ring
  obtain ⟨T, hT₁⟩ := C.gamma_line hG hf hM hW fun s => (hZ s).2
  obtain ⟨T', hT'⟩ := C'.gamma_line hG' hf' hM' hW' hZ'
  obtain ⟨Y, hY⟩ := far z (-1 / 2 + θ)
  obtain ⟨Y', hY'⟩ := far z' (-1 / 2 + θ')
  have fr : ∀ s : ℂ, max (max T T') (max Y Y') < s.re →
      D (fun j => z j + s) * D' (fun j => z' j + s) * (a (fun j => z j + s) * b' (fun j => z' j + s)) =
      D (fun j => z j + s) * D' (fun j => z' j + s) * (a' (fun j => z' j + s) * b (fun j => z j + s)) := fun s hs => by
    have h1 := hT₁ s (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hs)
    have h2 := hT' s (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hs)
    have t1 : sgn 𝔉 false (fun j => z j + s) ∈ shiftedOrthantTubeDomain _ θ := fun i => by
      simpa [sgn] using (hY s).1 (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hs) i
    have t2 : sgn 𝔉 false (fun j => z' j + s) ∈ shiftedOrthantTubeDomain _ θ' := fun i => by
      simpa [sgn] using (hY' s).1 (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hs) i
    have e3 : twS w u (∑ l, (D' (fun j => z' j + s) * ρ l (fun j => z j + s)) • g l (fun j => z j + s)) =
        ∑ l, (D (fun j => z j + s) * ρ' l (fun j => z' j + s)) • g' l (fun j => z' j + s) := by
      funext x y
      have := congrFun (gm x y) s
      have A : ∀ (c : ℂ) {κ : ℕ} (r : Fin κ → ZZ 𝔉 → ℂ) (G : Fin κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (t : ZZ 𝔉),
          (∑ l, (c * r l t) • G l t) x y = c * ∑ l, r l t * G l t x y := fun c κ r G t => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      simp only [twS]
      rw [A, A]
      linear_combination this
    have e4 := congrArg (EvenUnitaryZetaIntegral fun g => cG w (-u) g * W g) e3
    rw [ZH_cG_mul_twS, zsum' W _ (fun l => C.zi' (hM.2.2.1 l).2 hW _) fun l => (C.za _ W hW _ (hM.2.2.1 l).2).1 _ t1,
      zsum' _ _ (fun l => C'.zi' (hM'.2.2.1 l).2 hW' _) fun l => (C'.za _ _ hW' _ (hM'.2.2.1 l).2).1 _ t2] at e4
    simp only [mul_assoc, ← Finset.mul_sum] at e4
    refine mul_left_cancel₀ c0 ?_
    linear_combination (-(b' (fun j => z' j + s) * D' (fun j => z' j + s))) * h1 +
      (b (fun j => z j + s) * D (fun j => z j + s)) * h2 + (b (fun j => z j + s) * b' (fun j => z' j + s)) * e4
  have dA := (ldiff hq hM.1 z).mul (ldiff hq hM'.1 z')
  have dF := (ldiff hq hG.1 z).mul (ldiff hq hG'.2.1 z')
  have dG := (ldiff hq hG'.1 z').mul (ldiff hq hG.2.1 z)
  have hall := LF.eq_of_half (dA.mul dF) (dA.mul dG) 1 (max (max T T') (max Y Y')) one_ne_zero
    fun s hs => fr s (by rwa [one_mul] at hs)
  have hA : ∃ s, D (fun j => z j + s) * D' (fun j => z' j + s) ≠ 0 := by
    by_contra h
    push Not at h
    exact LF.mul_ne (ldiff hq hM.1 z) (ldiff hq hM'.1 z') (hM.2.1 z) (hM'.2.1 z') (funext h)
  have := cancel1 dA hA dF dG (fun s => congrFun hall s) 0
  simpa only [Pi.mul_apply, add_zero] using this
end UnitaryLift.SphericalSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalSections
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift.Gm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}

theorem cocharacterWeight_conj_swap (μ : LocalCocharacter n v) (w : Ov v) (a : OddUnitaryIndex n) : wtM μ (cO w) (sw a) = -wtM μ w a := by
  rcases a with (a | a) | a <;> simp [wtM, wG, sw]
theorem wt_shape {w : Ov v} (hs : cP w.1 ≠ w.1) (w' : Ov v) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ∃ c : Fin (2 * n + 1), (∃ b, c < b) ∧ ∃ k : ℤ, ∀ a, wtM (omV w' n i) w a + k = if ixE n a ≤ c then 1 else 0 := by
  classical
  have hc : cO w ≠ w := fun e => hs (congrArg Subtype.val e)
  rcases placeOver_eq_or_eq_conj w w' with rfl | rfl
  · have m1 : omV w' n i w' = om n i := by simp [omV]
    have m2 : omV w' n i (cO w') = 0 := by simp [omV, Pi.single_apply, hc]
    refine ⟨⟨i - 1, by omega⟩, ⟨⟨2 * n, by omega⟩, by simp only [Fin.mk_lt_mk]; omega⟩, 0, ?_⟩
    rintro ((a | a) | a)
    · have := a.2
      simp only [wtM, wG, Sum.elim_inl, m1, om, ixE, Fin.le_def, Equiv.coe_fn_mk, add_zero]
      split_ifs <;> omega
    · have := a.2
      simp only [wtM, wG, Sum.elim_inl, Sum.elim_inr, m2, ixE, Fin.le_def, Equiv.coe_fn_mk, add_zero, Pi.neg_apply, Pi.zero_apply, neg_zero]
      split_ifs <;> omega
    · simp only [wtM, wG, Sum.elim_inr, ixE, Fin.le_def, Equiv.coe_fn_mk, add_zero, Pi.zero_apply]
      split_ifs <;> omega
  · have m1 : omV (cO w) n i (cO w) = om n i := by simp [omV]
    have m2 : omV (cO w) n i w = 0 := by simp [omV, Pi.single_apply, hc.symm]
    refine ⟨⟨2 * n - i, by omega⟩, ⟨⟨2 * n, by omega⟩, by simp only [Fin.mk_lt_mk]; omega⟩, 1, ?_⟩
    rintro ((a | a) | a)
    · have := a.2
      simp only [wtM, wG, Sum.elim_inl, m2, ixE, Fin.le_def, Equiv.coe_fn_mk, Pi.zero_apply]
      split_ifs <;> omega
    · have := a.2
      simp only [wtM, wG, Sum.elim_inl, Sum.elim_inr, m1, om, ixE, Fin.le_def, Equiv.coe_fn_mk, Pi.neg_apply]
      split_ifs <;> omega
    · simp only [wtM, wG, Sum.elim_inr, ixE, Fin.le_def, Equiv.coe_fn_mk, Pi.zero_apply]
      split_ifs <;> omega
theorem rad_det {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F] {wt : ι → ℤ} {u : GL ι F}
    (h : u ∈ unipotentRadicalGL wt F) : u.val.det = 1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact Rad.det hx
  | one => simp
  | mul x y _ _ a b => simp [Matrix.det_mul, a, b]
  | inv x _ a =>
    have := Matrix.det_mul (x⁻¹).val x.val
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, a, mul_one] at this
    exact this.symm
theorem lift_gen {w : Ov v} (hs : cP w.1 ≠ w.1) {μ : LocalCocharacter n v} {wc : Fin (2 * n + 1) → ℤ} {k : ℤ}
    (hk : ∀ a, wtM μ w a + k = wc (ixE n a)) {u : GL (Fin (2 * n + 1)) (Fv E w.1)} (hu : Rad wc u.val) :
    ∃ g ∈ contractedUnipotentRadical μ, toGL w g = u := by
  have hS : Split v := (split_iff w).2 hs
  obtain ⟨g, e⟩ : ∃ g, toGL w g = u := ⟨(splitPlaceGLEquiv hS w).symm u, (splitPlaceGLEquiv hS w).apply_symm_apply u⟩
  refine ⟨g, ?_, e⟩
  subst e
  have R : Rad (wtM μ w) (gw w g.1).val := fun a b e' => by
    have := hu (ixE n a) (ixE n b) (by rw [← hk, ← hk]; omega)
    rw [toGL_apply_indexEquiv] at this
    simpa [one_apply, placeComponent_val_apply] using this
  have R' : Rad (wtM μ (cO w)) (gw (cO w) g.1).val := fun a b e' => by
    have h1 := cocharacterWeight_conj_swap μ w (sw a)
    have h2 := cocharacterWeight_conj_swap μ w (sw b)
    rw [oddIndexSwap_oddIndexSwap] at h1 h2
    have : evO w (mat g⁻¹ (sw b) (sw a)) = _ :=
      R.inv (gw w g.1).inv_mul (sw b) (sw a) (by omega)
    show evO (cO w) (mat g a b) = _
    rw [evalAt_conjPlace_mat, this]
    by_cases e : a = b
    · subst e; rw [one_apply_eq, one_apply_eq, map_one]
    · rw [one_apply_ne e, one_apply_ne fun e' => e (by simpa using (congrArg sw e').symm), map_zero]
  rw [contractedUnipotentRadical, Subgroup.mem_iInf]
  intro t
  rcases placeOver_eq_or_eq_conj w t with rfl | rfl
  · exact Subgroup.subset_closure R
  · exact Subgroup.subset_closure R'
theorem lift_rad {w : Ov v} (hs : cP w.1 ≠ w.1) {μ : LocalCocharacter n v} {wc : Fin (2 * n + 1) → ℤ} {k : ℤ}
    (hk : ∀ a, wtM μ w a + k = wc (ixE n a)) : unipotentRadicalGL wc (Fv E w.1) ≤ (contractedUnipotentRadical μ).map (toGL w) :=
  (Subgroup.closure_le _).2 fun _ hu => by
    obtain ⟨g, hg, e⟩ := lift_gen hs hk hu
    exact ⟨g, hg, e⟩
theorem exponentBound_of_intertwiner_range {w : Ov v} (hs : cP w.1 ≠ w.1) {ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))} {y : ℂ}
    (hρ : AutomorphicRepresentationsGL.SC ρ) (T : ρ.Y →ₗ[ℂ] (LocalOddUnitary n v → ℂ)) (r : LinearMap.range T = 𝒲)
    (A : ∀ (g : LocalOddUnitary n v) (x : ρ.Y), cG w y g • T (ρ.π (toGL w g) x) = rt g (T x)) (θ : ℝ) : OddUnitaryExponentBound 𝒲 θ := by
  intro w' i lam h1 h2 hJ
  exfalso
  obtain ⟨ξ, hξ, hn, -⟩ := hJ
  apply hn
  obtain ⟨y₀, rfl⟩ : ξ ∈ LinearMap.range T := r ▸ hξ
  obtain ⟨c, hb, k, hk⟩ := wt_shape (n := n) hs w' h1 h2
  have sc := hρ.2.2 c hb y₀
  refine Submodule.span_induction (p := fun x _ => T x ∈ Submodule.span ℂ
    {x | ∃ u ∈ contractedUnipotentRadical (omV w' n i), ∃ ξ ∈ 𝒲, x = rt u ξ - ξ}) ?_ ?_ ?_ ?_ sc
  · rintro x ⟨u, hu, y', rfl⟩
    obtain ⟨g, hg, rfl⟩ := lift_rad hs (wc := fun a => if a ≤ c then 1 else 0) hk hu
    have d1 : cG w y g = 1 := by
      have : dG w g = 1 := by simp [dG, rad_det hu]
      simp [cG, this]
    refine Submodule.subset_span ⟨g, hg, T y', r ▸ LinearMap.mem_range_self T y', ?_⟩
    rw [← A, d1, one_smul]
    exact map_sub T _ _
  · rw [map_zero]; exact zero_mem _
  · intro x x' _ _ a b
    rw [map_add]; exact add_mem a b
  · intro c' x _ a
    rw [map_smul]; exact Submodule.smul_mem _ _ a
theorem exponentBound_of_supercuspidal {w : Ov v} (hs : cP w.1 ≠ w.1) {ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))} {y : ℂ}
    (hρ : AutomorphicRepresentationsGL.SC ρ) (h : IsIsomorphicViaPlace w 𝒲 (ρ.tw y)) (θ : ℝ) : OddUnitaryExponentBound 𝒲 θ := by
  obtain ⟨T, -, r, hT⟩ := h
  exact exponentBound_of_intertwiner_range hs hρ T r (fun g x => (map_smul T (cG w y g) (ρ.π (toGL w g) x)).symm.trans (hT g x)) θ
end UnitaryLift.SphericalSections
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.SphericalSections
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift.Gm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ}

variable {𝒲' : Submodule ℂ (LocalOddUnitary n v → ℂ)}
theorem tw_mem (w : Ov v) (hW : IsUnitaryWhittakerModel ψ 𝒲) (hW' : IsUnitaryWhittakerModel ψ 𝒲') {ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))} {y y' : ℂ}
    (h : IsIsomorphicViaPlace w 𝒲 (ρ.tw y)) (h' : IsIsomorphicViaPlace w 𝒲' (ρ.tw y')) :
    ∀ W ∈ 𝒲, (fun g => cG w (-(y - y')) g * W g) ∈ 𝒲' := by
  obtain ⟨T, i, r, hT⟩ := h
  obtain ⟨T', i', r', hT'⟩ := h'
  have A : ∀ g (x : ρ.Y), cG w y g • T (ρ.π (toGL w g) x : ρ.Y) = rt g (T x) := fun g x =>
    (map_smul T (cG w y g) (ρ.π (toGL w g) x)).symm.trans (hT g x)
  have A' : ∀ g (x : ρ.Y), cG w y' g • T' (ρ.π (toGL w g) x : ρ.Y) = rt g (T' x) := fun g x =>
    (map_smul T' (cG w y' g) (ρ.π (toGL w g) x)).symm.trans (hT' g x)
  have inW : ∀ x, T x ∈ 𝒲 := fun x => r ▸ LinearMap.mem_range_self T x
  have inW' : ∀ x, T' x ∈ 𝒲' := fun x => r' ▸ LinearMap.mem_range_self T' x
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.2 i)
  have hS' : ∀ x, S (T x) = x := fun x => LinearMap.congr_fun hS x
  let ev : (LocalOddUnitary n v → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1
  let lam : (LocalOddUnitary n v → ℂ) →ₗ[ℂ] ℂ := ev ∘ₗ T' ∘ₗ S
  have lamT : ∀ a : ρ.Y, lam (T a) = T' a 1 := fun a => congrArg (fun x : ρ.Y => T' x 1) (hS' a)
  have un : ∀ {g : LocalOddUnitary n v}, g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) → ∀ s, cG w s g = 1 := fun {g} hg s => by
    have : dG w g = 1 := by simp [dG, ((unitriangular_toGL_iff_mem_borelRadical w).2 hg).det]
    simp [cG, this]
  obtain ⟨c, hc⟩ := hW.2.2 lam (fun x hx W hWm => by
    obtain ⟨a, rfl⟩ : W ∈ LinearMap.range T := r ▸ hWm
    have e1 : rt x (T a) = T (ρ.π (toGL w x) a : ρ.Y) := by rw [← A x a, un hx, one_smul]
    have e2 : rt x (T' a) = T' (ρ.π (toGL w x) a : ρ.Y) := by rw [← A' x a, un hx, one_smul]
    have e3 := hW'.2.1 _ (inW' a) x hx 1
    have l2 : lam (T a) = T' a 1 := lamT a
    rw [e1, lamT, l2]
    calc T' (ρ.π (toGL w x) a : ρ.Y) 1 = rt x (T' a) 1 := (congrFun e2 1).symm
      _ = T' a (x * 1) := by simp [rt]
      _ = _ := e3)
  have key : ∀ a : ρ.Y, T' a 1 = c * T a 1 := fun a => (lamT a).symm.trans (hc _ (inW a))
  have full : ∀ (a : ρ.Y) g, T' a g = c * (cG w (-(y - y')) g * T a g) := fun a g => by
    have e1 : T a g = cG w y g * T (ρ.π (toGL w g) a : ρ.Y) 1 := by
      have := congrFun (A g a) 1
      simpa [rt] using this.symm
    have e2 : T' a g = cG w y' g * T' (ρ.π (toGL w g) a : ρ.Y) 1 := by
      have := congrFun (A' g a) 1
      simpa [rt] using this.symm
    rw [e2, key, e1]
    have e3 : cG w y' g = cG w (-(y - y')) g * cG w y g := by
      have h0 : ((dG w g : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_dG w g).ne'
      simp only [cG]
      rw [← Complex.cpow_add _ _ h0]
      congr 1
      ring
    rw [e3]; ring
  have c0 : c ≠ 0 := fun e => by
    refine hW'.1.2.1 ?_
    rw [← r', LinearMap.range_eq_bot]
    exact LinearMap.ext fun a => funext fun g => by simp [full a g, e]
  intro W hWm
  obtain ⟨a, rfl⟩ : W ∈ LinearMap.range T := r ▸ hWm
  have := Submodule.smul_mem _ c⁻¹ (inW' a)
  convert this using 1
  funext g
  show cG w (-(y - y')) g * T a g = c⁻¹ * T' a g
  rw [full a g, inv_mul_cancel_left₀ c0]
end UnitaryLift.SphericalSections
end
end
section
noncomputable section
namespace UnitaryLift
theorem tTw (hI : IwasawaPropertiesAll) (hF : FlatFamiliesAll) (hS : SectionPropertiesAll) (hR : IntertwiningRationalityAll) (h22a : LocalZetaIntegralRationalAll) (h22b : LocalZetaConstantNonzeroAll) : TTw := by
  intro E _ _ _ n v ψ hn hok 𝔉 𝒲 w ρ y y' 𝒲' Λ a b a' b' hs hρ hW hW' hi hi' hJ hG hG' z
  have zi : ∀ {𝒱 : Submodule ℂ (LocalOddUnitary n v → ℂ)}, IsUnitaryWhittakerModel ψ 𝒱 → ∀ W ∈ 𝒱, ∀ F : LocalEvenUnitary n v → FnL n v, SymplecticTransfer.FSmooth F → Gm.ZetaIntegrableOnCosets W F :=
    fun h W hm _ hF' => Gm.zetaIntegrableOnCosets_of_smooth (h.1.2.2.1 W hm) hF'
  exact SphericalSections.tw_line (hI E n v ψ hn hok)
    (Gm.mkCtx hF hS hR h22a hn hok le_rfl (by norm_num) hW (SphericalSections.exponentBound_of_supercuspidal hs hρ hi 0) hJ (zi hW))
    (Gm.mkCtx hF hS hR h22a hn hok le_rfl (by norm_num) hW' (SphericalSections.exponentBound_of_supercuspidal hs hρ hi' 0) hJ (zi hW'))
    (h22b E n v ψ hn hok 𝔉 𝒲) w hs (y - y') (SphericalSections.tw_mem w hW hW' hi hi') hG hG' z _ rfl
end UnitaryLift
end
end
