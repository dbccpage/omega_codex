import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.KroneckerProducts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.UnramifiedHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.PolynomialFamilies
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Cl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory UnitaryLift.Fl
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
def cM (w : Ov v) : GL (Fin n) (Fv E w.1) →* GL (Fin n) (Fv E (cO w).1) := GeneralLinearGroup.map (cW w)
theorem placeComponent_conj_stU (w : Ov v) (a : LocalSiegelLevi n v) : gw (cO w) (stU a) = starGL (cM w (gw w a)) := by
  have h : ∀ x : LocalSiegelLevi n v, gw (cO w) (GeneralLinearGroup.map (starRingEnd (SemilocalCompletion v)) x) = cM w (gw w x) := fun x =>
    Units.ext (Matrix.ext fun i j => evalAt_conjPlace_star_eq_completionConj w _)
  rw [stU, h]
  exact (congrArg (cM w) (map_starGL (evO w) a)).trans (map_starGL (cW w) _)
theorem cM_t (w : Ov v) (ν : Fin n → ℤ) : ∃ d ∈ IntegralGLSubgroup (cO w).1 (Fin n), cM w (tμ n w.1 ν) = tμ n (cO w).1 ν * d := by
  let ε : (Fv E (cO w).1)ˣ := Units.map (cW w).toMonoidHom (unif w.1) * (unif (cO w).1)⁻¹
  have h : ‖(Units.map (cW w).toMonoidHom (unif w.1)).val‖ = (qv (cO w).1)⁻¹ := by
    change ‖cW w (unif w.1).val‖ = _
    rw [norm_completionConj, norm_unif, coe_conjPlaceOver, residueCard_conjPlace₅]
  have e1 : ‖ε.val‖ = 1 := by
    have q := (residueCard_pos₃ (cO w).1).ne'
    simp only [ε, Units.val_mul, norm_mul, h]
    rw [Units.val_inv_eq_inv_val, norm_inv, norm_unif]
    exact mul_inv_cancel₀ (inv_ne_zero q)
  refine ⟨dg fun i => ε ^ ν i, diagonal_mem_integralGL_iff.2 fun i => ?_, ?_⟩
  · rw [Units.val_zpow_eq_zpow_val, norm_zpow, e1, _root_.one_zpow]
  change GeneralLinearGroup.map _ (dg _) = dg _ * dg _
  rw [map_diagonalGL₂, ← diagonalGL_mul₂]
  congr 1; funext i
  simp only [Pi.mul_apply, map_zpow, ε, mul_zpow, _root_.inv_zpow]
  rw [mul_left_comm, mul_inv_cancel, mul_one]
theorem cM_mem {w : Ov v} {x : GL (Fin n) (Fv E w.1)} (h : x ∈ IntegralGLSubgroup w.1 (Fin n)) : cM w x ∈ IntegralGLSubgroup (cO w).1 (Fin n) := by
  rw [mem_integralGLSubgroup] at h ⊢
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact (norm_completionConj w _).trans_le (h.1 i j)
  · rw [← map_inv]; exact (norm_completionConj w _).trans_le (h.2 i j)
theorem cs_conj (hok : IsUnramifiedAdditiveDatum ψ) (w : Ov v) {y} {X : GL (Fin n) (Fv E (cO w).1) → ℂ} (h : IsCasselmanShalika (ψ (cO w)) y X) :
    IsCasselmanShalika (ψ w) y fun g => X (cM w g) := fun u μ k hk hu => by
  obtain ⟨d, hd, e⟩ := cM_t w μ
  have e1 : (cM w u).val = u.val.map (cW w) := rfl
  have e2 : supA (cM w u).val = cW w (supA u.val) := by rw [e1, superdiagonalSum_map₂]
  have hu' : UniT (cM w u) := hu.map _
  change X (cM w (u * tμ n w.1 μ * k)) = _
  have e3 : δnh (cO w).1 μ = δnh w.1 μ := by simp only [δnh, coe_conjPlaceOver, residueCard_conjPlace₅]
  rw [map_mul, map_mul, e, ← mul_assoc, mul_assoc _ d, h _ _ _ (mul_mem hd (cM_mem hk)) hu', e2, hok.cW, e3]
variable {y : Ov v → Fin n → ℂ} {W' : ∀ w : Ov v, LocalGLFunctions n w}
theorem cs_dual (hok : IsUnramifiedAdditiveDatum ψ) (hodd : Odd ψ) (𝔉 : FamilyOverPlaces n v) (hy : ∀ w i, y w i ≠ 0) (h : ∀ w, IsCasselmanShalika (ψ w) (y w) (W' w)) :
    IsTensorCasselmanShalika ψ (yD y) (dualWhittakerFunction₂ (tensorOverPlaces W')) := by
  refine ⟨fun w g => dualWhittaker₂ (W' (cO w)) (cM w g), fun w => cs_conj hok w
    ((LC.stCSd (𝔉 (cO w)) (hodd _) (WhittakerFunctionals.inSchurDual n)).1 _ _ (hy _) (h _)).2, funext fun a => ?_⟩
  simp only [dualWhittakerFunction₂, tensorOverPlaces_apply, dualWhittaker₂]
  rw [← prod_comp_conjPlaceOver₂]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_mul, placeComponent_dSign, placeComponent_conj_stU]
theorem dual_dual_tensor₂ (h : ∀ w, IsCasselmanShalika (ψ w) (y w) (W' w)) : dualWhittakerFunction₂ (dualWhittakerFunction₂ (tensorOverPlaces W')) = tensorOverPlaces W' := funext fun a => by
  rw [dualFunction_dualFunction]
  simp only [tensorOverPlaces_apply]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : gw w (sgU n (SemilocalCompletion v)) = sgU n _ := by
    simp only [gw, sgU, map_diagonalGL₂]; congr 1
  have e3 : sgU n (Fv E w.1) * gw w a = gw w a * sgU n _ := Units.ext (by
    ext i j; simp [sgU, diagonalGL_val, mul_comm])
  rw [map_mul, e, e3]
  exact RankinSelbergTheory.cs_K (h w) (diagonal_mem_integralGL_iff.2 fun i => by simp) _
theorem card_placesAbove_le_two (v : V E) : Fintype.card (Ov v) ≤ 2 := by
  have : Function.Surjective fun b : Bool => if b then chosenPlaceAbove₂ v else cO (chosenPlaceAbove₂ v) := fun w => by
    rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  simpa using Fintype.card_le_of_surjective _ this
theorem wBdV_tensorOverPlaces (h : ∀ w, IsCasselmanShalika (ψ w) (y w) (W' w)) (hy : ∀ w i, y w i ≠ 0) {b0 : ℝ}
    (hb : ∀ w i, ‖y w i‖ ≤ qv w.1 ^ b0 ∧ ‖y w i‖⁻¹ ≤ qv w.1 ^ b0) : SemilocalWhittakerBound b0 1 0 (n * (n - 1)) (tensorOverPlaces W') := by
  have key : ∀ w : Ov v, WhittakerSupportBound₂ w.1 b0 1 0 (n * (n - 1) / 2) (W' w) := fun w => by
    have q1 := one_lt_residueCard₇ w.1
    have lq := Real.log_pos q1
    refine LF.WBd_of_isCasselmanShalika (WhittakerFunctionals.inSchurBd n) (h w) (fun i => -(Real.log ‖y w i‖ / Real.log (qv w.1))) (fun i => ?_) fun i => ?_
    · rw [neg_neg, Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ lq.ne',
        Real.exp_log (norm_pos_iff.2 (hy w i))]
    · have p := norm_pos_iff.2 (hy w i)
      have a1 := Real.log_le_log p (hb w i).1
      have a2 := Real.log_le_log (inv_pos.2 p) (hb w i).2
      rw [Real.log_rpow (by linarith)] at a1 a2
      rw [Real.log_inv] at a2
      rw [abs_neg, abs_le]
      constructor
      · rw [le_div_iff₀ lq]; linarith
      · rw [div_le_iff₀ lq]; linarith
  intro μ k hk
  have e : tensorOverPlaces W' (tA μ * k) = ∏ w : Ov v, W' w (tμ n w.1 (μ w) * gw w k) := by
    simp only [tensorOverPlaces_apply, placeComponent_tA_mul]
  have hk' := mem_semilocalIntegralGL_iff.1 hk
  constructor
  · intro h0 w i j hj
    rw [e] at h0
    exact (key w (μ w) _ (hk' w)).1 (fun c => h0 (Finset.prod_eq_zero (Finset.mem_univ w) c)) i j hj
  set T : ℝ := 1 + ∑ w : Ov v, ∑ i, |(μ w i : ℝ)| with hT
  have hs : ∀ w : Ov v, 0 ≤ ∑ i, |(μ w i : ℝ)| := fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT1 : 1 ≤ T := by
    have := Finset.sum_nonneg fun (w : Ov v) (_ : w ∈ Finset.univ) => hs w
    linarith
  have hw : ∀ w : Ov v, 1 + ∑ i, |(μ w i : ℝ)| ≤ T := fun w => by
    have := Finset.single_le_sum (f := fun w : Ov v => ∑ i, |(μ w i : ℝ)|) (fun w _ => hs w) (Finset.mem_univ w)
    linarith
  have hd : ∀ w : Ov v, 0 ≤ δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|) := fun w =>
    mul_nonneg (LF.δnh_pos _).le (Real.rpow_nonneg (residueCard_pos₃ _).le _)
  rw [e, norm_prod, one_mul]
  calc ∏ w, ‖W' w (tμ n w.1 (μ w) * gw w k)‖
      ≤ ∏ w : Ov v, (δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|)) * T ^ (n * (n - 1) / 2) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => by
          have a := (key w (μ w) _ (hk' w)).2
          rw [one_mul] at a
          refine a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hs w]) (hw w) _) (hd w))
    _ = (∏ w : Ov v, δnh w.1 (μ w) * qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|)) *
        T ^ (Fintype.card (Ov v) * (n * (n - 1) / 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Finset.card_univ, mul_comm (Fintype.card _)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 ?_) (Finset.prod_nonneg fun w _ => hd w)
        have a := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
        calc _ ≤ 2 * (n * (n - 1) / 2) := Nat.mul_le_mul_right _ (card_placesAbove_le_two v)
          _ = _ := a
theorem casselmanShalika_dual_invariance_bound (hok : IsUnramifiedAdditiveDatum ψ) (hodd : Odd ψ) (𝔉 : FamilyOverPlaces n v) (W : FnL n v) (hy : ∀ w i, y w i ≠ 0) (h : IsTensorCasselmanShalika ψ y W) :
    W 1 = 1 ∧ WhL ψ W ∧ (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) ∧ IsTensorCasselmanShalika ψ (yD y) (dualWhittakerFunction₂ W) ∧ dualWhittakerFunction₂ (dualWhittakerFunction₂ W) = W ∧
    ∀ b0, (∀ w i, ‖y w i‖ ≤ qv w.1 ^ b0 ∧ ‖y w i‖⁻¹ ≤ qv w.1 ^ b0) → SemilocalWhittakerBound b0 1 0 (n * (n - 1)) W := by
  obtain ⟨W', h, rfl⟩ := h
  refine ⟨?_, whL_tensorOverPlaces fun w => fun u hu a => RankinSelbergTheory.cs_N (h w) hu a, fun k hk => ?_, cs_dual hok hodd 𝔉 hy h,
    dual_dual_tensor₂ h, fun b0 hb => wBdV_tensorOverPlaces h hy hb⟩
  · rw [tensorOverPlaces_one]; exact Finset.prod_eq_one fun w _ => RankinSelbergTheory.cs_one (h w)
  · rw [rt_tensorOverPlaces₃]; congr 1; funext w; exact RankinSelbergTheory.isCasselmanShalika_rightTranslate (h w) (mem_semilocalIntegralGL_iff.1 hk w)
end UnitaryLift.Cl
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Cl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory UnitaryLift.Fl
section one
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem sph_flat (𝔣 : Fam n v) (hu : 𝔣.Unr) (ha : InAdm 𝔣) :
    (∃ χ, 𝔣.IsSat χ ∧ ∀ i, ‖χ i‖ = 1) ∧
    ∃ ξ, 𝔣.Flat ξ ∧ (∀ z, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (ξ z) = ξ z) ∧ ξ 0 ≠ 0 ∧
      (∀ z, ∀ η ∈ 𝔣.InducedFamilySpace z, (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k η = η) → ∃ c : ℂ, η = c • ξ z) := by
  have key := fun i => @squareIntegrable_gl_one_character F _ _ v (𝔣.β.B i) _ _
    ⟨⟨⟨_, (𝔣.β.surj i).choose_spec⟩⟩, fun a => Subtype.ext (hu.1 (a.2.trans (𝔣.β.surj i).choose_spec.symm))⟩
    (𝔣.δ i) (ha i) (hu.2 i)
  choose χ x₀ h1 h2 h3 h4 using key
  refine ⟨⟨χ, h3, h1⟩, ?_⟩
  let y₀ : 𝔣.Y := PiTensorProduct.tprod ℂ x₀
  have y0 : y₀ ≠ 0 := by
    choose φ hφ using fun i => Module.Projective.exists_dual_eq_one ℂ (h2 i)
    intro e
    have := congrArg (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 𝔣.β.r) ℂ).compLinearMap φ)) e
    simp [y₀, hφ] at this
  have yall : ∀ y : 𝔣.Y, ∃ c : ℂ, y = c • y₀ := fun y => by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      choose c hc using fun i => h4 i (x i)
      refine ⟨r * ∏ i, c i, ?_⟩
      rw [funext hc, MultilinearMap.map_smul_univ, smul_smul]
    | add a b ha hb =>
      obtain ⟨c, rfl⟩ := ha; obtain ⟨d, rfl⟩ := hb
      exact ⟨c + d, (add_smul _ _ _).symm⟩
  let ρ : (∀ i, GL (𝔣.β.B i) (Fv F v)) → Module.End ℂ 𝔣.Y :=
    fun l => PiTensorProduct.map fun i => (𝔣.δ i).π (l i)
  have ρmul : ∀ l l', ρ (l * l') = ρ l * ρ l' := fun l l' => by
    simp only [ρ, Pi.mul_apply, map_mul]; exact PiTensorProduct.map_mul _ _
  let val : (∀ i, GL (𝔣.β.B i) (Fv F v)) → 𝔣.Y := fun l =>
    (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ ((0 : 𝔣.Z) i + 𝔣.β.rho i)) • ρ l y₀
  obtain ⟨ξ₀, hξ⟩ : ∃ ξ₀ : 𝔣.Fn, ∀ l p, ∀ k ∈ IntegralGLSubgroup v (Fin n), 𝔣.β.HasLeviComponent l p → ξ₀ (p * k) = val l := by
    choose L P K hK hQ e using exists_parabolic_mul_integral (v := v) 𝔣.β
    refine ⟨fun g => val (L g), fun l p k hk hp => ?_⟩
    have r := levi_inv_mul_mem_integralGL (hQ _) hp (hK _) hk (e _).symm
    have : L (p * k) = l * (l⁻¹ * L (p * k)) := by simp
    have r1 : ρ (l⁻¹ * L (p * k)) = 1 := by
      simp only [ρ, Pi.mul_apply, Pi.inv_apply, fun i => hu.2 i _ (r i)]
      exact PiTensorProduct.map_one
    simp only [val, norm_det_levi_eq (hQ _) hp (hK _) hk (e _).symm]
    rw [this, ρmul, r1, mul_one]
  have hK0 : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k ξ₀ = ξ₀ := fun k hk => by
    ext1 g
    obtain ⟨l, p, k', hk', hp, rfl⟩ := exists_parabolic_mul_integral 𝔣.β g
    rw [rightTranslate_apply₂, mul_assoc, hξ l p _ (mul_mem hk' hk) hp, hξ l p _ hk' hp]
  have h10 : ξ₀ 1 = y₀ := by
    have := hξ _ _ 1 (one_mem _) Blocks.HasLeviComponent.one
    rw [one_mul] at this
    simp [this, val, ρ, y₀]
  have hm : ξ₀ ∈ 𝔣.InducedFamilySpace 0 := by
    refine Fam.mem_Pi.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, hK0⟩, fun l p g hp => ?_⟩
    obtain ⟨l', p', k', hk', hp', rfl⟩ := exists_parabolic_mul_integral 𝔣.β g
    rw [← mul_assoc, hξ _ _ _ hk' (hp.mul hp'), hξ _ _ _ hk' hp']
    simp only [val, ρmul, map_smul, smul_smul, Module.End.mul_apply, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  have hf := flat_ext hm (one_mem _)
  simp only [mul_one, sub_zero] at hf
  have hKz : ∀ z : 𝔣.Z, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (fun g => mono v (ee 𝔣.β g) z • ξ₀ g) =
      fun g => mono v (ee 𝔣.β g) z • ξ₀ g := fun z k hk => by
    ext1 g; rw [rightTranslate_apply₂, ee_mul_of_mem_integralGL g hk, ← rightTranslate_apply₂ k ξ₀, hK0 k hk]
  refine ⟨_, hf, hKz, fun e => y0 (by simpa [h10] using congrFun e 1), fun z η hη hk => ?_⟩
  · obtain ⟨c, hc⟩ := yall (η 1)
    refine ⟨c, funext fun g => ?_⟩
    obtain ⟨l, p, k, hk', hp, rfl⟩ := exists_parabolic_mul_integral 𝔣.β g
    have a1 := congrFun (hk k hk') 1
    have a2 := congrFun (hKz z k hk') 1
    rw [rightTranslate_apply₂, one_mul] at a1 a2
    have a3 := (Fam.mem_Pi.1 (hf.1 z)).2 l p k hp
    beta_reduce at a3
    rw [Pi.smul_apply, (Fam.mem_Pi.1 hη).2 l p k hp, a3, a1, a2, hc,
      ee_eq_zero_of_mem_integralGL (one_mem _), mono_zero, one_smul, h10, map_smul, smul_comm]
variable {𝔣 : Fam n v} {Λ : 𝔣.Lam}
theorem one_pkg (hc : Continuous ψ) (ho : OddUnram v ψ) (hu : 𝔣.Unr) {χ} (hχ : 𝔣.IsSat χ) (hΛ : 𝔣.Jac ψ Λ) :
    ∃ (ξ : 𝔣.Z → 𝔣.Fn) (W : 𝔣.Z → GL (Fin n) (Fv F v) → ℂ) (lam : 𝔣.Z → ℂ), 𝔣.Flat ξ ∧
      (∀ η, 𝔣.Flat η → (∀ z, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (η z) = η z) → ∃ c : ℂ, ∀ z, η z = c • ξ z) ∧
      (∀ z, IsCasselmanShalika ψ (𝔣.y χ z) (W z)) ∧ (∀ a, Laurent (qv v) fun z => W z a) ∧
      (∀ z (s : ℂ) a, W (fun i => z i + s) a = (‖a.val.det‖ : ℂ) ^ s * W z a) ∧ Laurent (qv v) lam ∧
      (∀ z a, whL Λ z (ξ z) a = lam z * W z a) ∧
      ∀ z, (Antitone fun i => (z i).re) → lam z ≠ 0 ∧
        Submodule.span ℂ (Set.range fun a => rt a (W z)) = 𝔣.FamilyWhittakerModel ψ z := by
  obtain ⟨-, ξ, hF, hK, h0, hl⟩ := sph_flat 𝔣 hu (gl_adm 𝔣)
  obtain ⟨⟨c, e, hc0, hW⟩, hspan⟩ := LocalHarmonicAnalysis.Sph.casselmanShalikaGL_holds 𝔣 hc ⟨ho, hu⟩ χ hχ Λ hΛ ξ hF hK h0
  choose W hcs hval using hW
  have d2 := (LC.stCSd 𝔣 ho (WhittakerFunctionals.inSchurDual n)).2 χ W (LocalHarmonicAnalysis.Sph.sat_ne hu.1 hχ) hcs
  have hv : ∀ z a, whL Λ z (ξ z) a = whL Λ z (ξ z) 1 * W z a := fun z a => by
    simp only [whittakerFunction_apply]
    rw [hval z a, hval z 1, RankinSelbergTheory.cs_one (hcs z), mul_one]
  have hr : ∀ z a, whL Λ z (rt a (ξ z)) = whL Λ z (ξ z) 1 • rt a (W z) := fun z a => funext fun g => by
    rw [whittakerFunction_rightTranslate, Pi.smul_apply, rt, rt, hv, smul_eq_mul]
  have hn : ∀ z, (Antitone fun i => (z i).re) → whL Λ z (ξ z) 1 ≠ 0 := fun z hz e0 => by
    obtain ⟨ξ', h1, h2⟩ := (hΛ.1 z).2.1
    rw [← hspan z hz] at h1
    have : Submodule.span ℂ (Set.range fun a => rt a (ξ z)) ≤ LinearMap.ker (Λ z) := Submodule.span_le.2 (by
      rintro _ ⟨a, rfl⟩
      have := congrFun (hr z a) 1
      rw [e0, zero_smul] at this
      simpa [whittakerFunction_apply] using this)
    exact h2 (this h1)
  refine ⟨ξ, W, fun z => whL Λ z (ξ z) 1, hF, fun η hη hηK => ?_, hcs, d2.1, d2.2,
    by simpa [whittakerFunction_apply] using hΛ.2.1 ξ hF 1, hv, fun z hz => ⟨hn z hz, le_antisymm ?_ ?_⟩⟩
  · obtain ⟨c', hc'⟩ := hl 0 _ (hη.1 0) (hηK 0)
    refine ⟨c', fun z => funext fun g => ?_⟩
    rw [flat_eq hη 0 z g, hc', Pi.smul_apply, Pi.smul_apply, smul_comm, ← flat_eq hF 0 z g]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    have e1 : rt a (W z) = (whL Λ z (ξ z) 1)⁻¹ • whL Λ z (rt a (ξ z)) := by
      rw [hr, smul_smul, inv_mul_cancel₀ (hn z hz), one_smul]
    change rt a (W z) ∈ 𝔣.FamilyWhittakerModel ψ z
    rw [e1]
    exact Submodule.smul_mem _ _ (whittakerFunction_mem_whittakerModel hΛ (𝔣.isRightInvariantSpace_inducedFamilySpace z _ _ (hF.1 z)))
  · intro X hX
    obtain ⟨η, hη, rfl⟩ := (LF.mem_whittakerModel_iff hΛ).1 hX
    rw [← hspan z hz] at hη
    have : (Submodule.span ℂ (Set.range fun a => rt a (ξ z))).map (whL Λ z) ≤
        Submodule.span ℂ (Set.range fun a => rt a (W z)) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨a, rfl⟩
      rw [hr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact this ⟨η, hη, rfl⟩
end one
end UnitaryLift.Cl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Cl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory UnitaryLift.Fl
open scoped Classical
section fs
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def FamilyFlatSections (𝔣 : Fam n v) : Submodule ℂ (𝔣.Z → 𝔣.Fn) where
  carrier := {ξ | 𝔣.Flat ξ}
  add_mem' {a b} ha hb := ⟨fun z => add_mem (ha.1 z) (hb.1 z), fun z z' k hk => by
    simp only [Pi.add_apply, ha.2 z z' k hk, hb.2 z z' k hk]⟩
  zero_mem' := ⟨fun z => zero_mem _, fun z z' k hk => rfl⟩
  smul_mem' c a ha := ⟨fun z => Submodule.smul_mem _ c (ha.1 z), fun z z' k hk => by
    simp only [Pi.smul_apply, ha.2 z z' k hk]⟩
def σF (𝔣 : Fam n v) : Representation ℂ (IntegralGLSubgroup v (Fin n)) (FamilyFlatSections 𝔣) where
  toFun k :=
    { toFun := fun ξ => ⟨fun z => rt k.1 (ξ.1 z), flat_rightTranslate_of_integral ξ.2 k.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun ξ => Subtype.ext (funext fun z => rightTranslate_one₃ _)
  map_mul' a b := LinearMap.ext fun ξ => Subtype.ext (funext fun z => rightTranslate_mul₂ _ _ _)
theorem σF_smooth (𝔣 : Fam n v) : Smooth (σF 𝔣) := fun ξ => by
  have := (flat_open ξ.2).preimage (continuous_subtype_val (p := (· ∈ IntegralGLSubgroup v (Fin n))))
  convert this using 1
  ext k
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun e z => congrFun (congrArg Subtype.val e) z, fun e => Subtype.ext (funext e)⟩
end fs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
variable (𝔉 Λ) in
def πF : Representation ℂ (SemilocalIntegralGL (Fin n) v) (flatWhittakerFamilies 𝔉 Λ false) where
  toFun k :=
    { toFun := fun F => ⟨fun z => rt k.1 (F.1 z), translate_mem_flatWhittakerFamilies_false F.2 k.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun ξ => Subtype.ext (funext fun z => rightTranslate_one₃ _)
  map_mul' a b := LinearMap.ext fun ξ => Subtype.ext (funext fun z => rightTranslate_mul₂ _ _ _)
theorem πF_smooth : Smooth (πF 𝔉 Λ) := fun F => by
  have := (lev_false F.2).preimage (continuous_subtype_val (p := (· ∈ SemilocalIntegralGL (Fin n) v)))
  convert this using 1
  ext k
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_familyStabilizer, Set.mem_ofPred_eq]
  exact ⟨fun e z => congrFun (congrArg Subtype.val e) z, fun e => Subtype.ext (funext e)⟩
variable (𝔉 Λ) in
def FlatSectionTensorMap : MultilinearMap ℂ (fun w : Ov v => FamilyFlatSections (𝔉 w)) (flatWhittakerFamilies 𝔉 Λ false) :=
  (MultilinearMap.pi fun z : ZZ 𝔉 => (tensorMultilinear n v).compLinearMap fun w =>
    whL (Λ w) (zc z w) ∘ₗ LinearMap.proj (zc z w) ∘ₗ (FamilyFlatSections (𝔉 w)).subtype).codRestrict _ fun x => by
    rw [flatWhittakerFamilies_false]
    exact Submodule.subset_span ⟨fun w => (x w).1, fun w => (x w).2, rfl⟩
theorem TF_coe_eq_genF (x : ∀ w, FamilyFlatSections (𝔉 w)) : (FlatSectionTensorMap 𝔉 Λ x).1 = flatTensorGenerator Λ fun w => (x w).1 := rfl
theorem TF_apply_eq_tensorOverPlaces_whL (x : ∀ w, FamilyFlatSections (𝔉 w)) (z : ZZ 𝔉) :
    (FlatSectionTensorMap 𝔉 Λ x).1 z = tensorOverPlaces fun w => whL (Λ w) (zc z w) ((x w).1 (zc z w)) := rfl
theorem πF_app (k : SemilocalIntegralGL (Fin n) v) (F : flatWhittakerFamilies 𝔉 Λ false) (z : ZZ 𝔉) : (πF 𝔉 Λ k F).1 z = rt k.1 (F.1 z) := rfl
theorem πF_val (k : SemilocalIntegralGL (Fin n) v) (F : flatWhittakerFamilies 𝔉 Λ false) : (πF 𝔉 Λ k F).1 = fun z => rt k.1 (F.1 z) := rfl
theorem productFamily_update_rightTranslate (ξ : ∀ w : Ov v, (𝔉 w).Z → (𝔉 w).Fn) (w : Ov v) (η : (𝔉 w).Z → (𝔉 w).Fn)
    (k : GL (Fin n) (Fv E w.1)) (z : ZZ 𝔉) :
    flatTensorGenerator Λ (Function.update ξ w fun z => rt k (η z)) z = rt (ins w k) (flatTensorGenerator Λ (Function.update ξ w η) z) := by
  have e : ∀ η' : (𝔉 w).Z → (𝔉 w).Fn, (fun u => whL (Λ u) (zc z u) (Function.update ξ w η' u (zc z u))) =
      Function.update (fun u => whL (Λ u) (zc z u) (ξ u (zc z u))) w (whL (Λ w) (zc z w) (η' (zc z w))) :=
    fun η' => funext fun u => Function.apply_update (fun u (p : (𝔉 u).Z → (𝔉 u).Fn) => whL (Λ u) (zc z u) (p (zc z u))) ξ w η' u
  simp only [flatTensorGenerator]
  rw [e, e η, rightTranslate_placeInsertion_tensorOverPlaces, whittakerFunction_rightTranslate]
theorem σF_app {w : Ov v} (k : IntegralGLSubgroup w.1 (Fin n)) (ξ : FamilyFlatSections (𝔉 w)) (z) : (σF (𝔉 w) k ξ).1 z = rt k.1 (ξ.1 z) := rfl
theorem flat_mem_span_range_tensorFamily {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) :
    (⟨F, hF⟩ : flatWhittakerFamilies 𝔉 Λ false) ∈ Submodule.span ℂ (Set.range (FlatSectionTensorMap 𝔉 Λ)) := by
  have h := hF
  rw [flatWhittakerFamilies_false] at h
  have key : ∀ x (hx : x ∈ Submodule.span ℂ (flatTensorGenerator Λ '' Flats 𝔉)), ∀ hx' : x ∈ flatWhittakerFamilies 𝔉 Λ false,
      (⟨x, hx'⟩ : flatWhittakerFamilies 𝔉 Λ false) ∈ Submodule.span ℂ (Set.range (FlatSectionTensorMap 𝔉 Λ)) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ξ, h, rfl⟩ := hx
      exact fun _ => Submodule.subset_span ⟨fun w => ⟨ξ w, h w⟩, rfl⟩
    | zero => exact fun _ => zero_mem _
    | add x y hx hy a b =>
      have e := flatWhittakerFamilies_false (𝔉 := 𝔉) (Λ := Λ)
      exact fun _ => add_mem (a (e ▸ hx)) (b (e ▸ hy))
    | smul c x hx a =>
      have e := flatWhittakerFamilies_false (𝔉 := 𝔉) (Λ := Λ)
      exact fun _ => Submodule.smul_mem _ c (a (e ▸ hx))
  exact key F h hF
theorem placeInsertion_coe_mem_integralGL (w : Ov v) (k : IntegralGLSubgroup w.1 (Fin n)) : ins w k.1 ∈ SemilocalIntegralGL (Fin n) v := mem_semilocalIntegralGL_iff.2 fun u => by
  by_cases e : u = w
  · subst e; rw [placeComponent_placeInsertion_self]; exact k.2
  · rw [placeComponent_placeInsertion_of_ne e]; exact one_mem _
def insertMaximalCompact (w : Ov v) : IntegralGLSubgroup w.1 (Fin n) →* SemilocalIntegralGL (Fin n) v where
  toFun k := ⟨ins w k.1, placeInsertion_coe_mem_integralGL w k⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
theorem TF_update_coe (x : ∀ w, FamilyFlatSections (𝔉 w)) (w : Ov v) (y : FamilyFlatSections (𝔉 w)) :
    (FlatSectionTensorMap 𝔉 Λ (Function.update x w y)).1 = flatTensorGenerator Λ (Function.update (fun u => (x u).1) w y.1) := by
  rw [TF_coe_eq_genF]
  congr 1
  funext u
  exact Function.apply_update (fun u (p : FamilyFlatSections (𝔉 u)) => p.1) x w y u
theorem tensorFamily_equivariant_maximalCompact : Eqv (fun w => σF (𝔉 w)) (πF 𝔉 Λ) (FlatSectionTensorMap 𝔉 Λ) fun w => insertMaximalCompact w := by
  intro x w k y
  apply Subtype.ext
  rw [TF_update_coe, πF_val, TF_update_coe]
  funext z
  exact productFamily_update_rightTranslate _ w y.1 k.1 z
theorem kF (j : SemilocalIntegralGL (Fin n) v) (y : ∀ w, FamilyFlatSections (𝔉 w)) :
    πF 𝔉 Λ j (FlatSectionTensorMap 𝔉 Λ y) = FlatSectionTensorMap 𝔉 Λ fun w => σF (𝔉 w) ⟨gw w j.1, mem_semilocalIntegralGL_iff.1 j.2 w⟩ (y w) :=
  Subtype.ext (funext fun z => by
    rw [πF_app, TF_apply_eq_tensorOverPlaces_whL, TF_apply_eq_tensorOverPlaces_whL, rt_tensorOverPlaces₃]
    congr 1; funext w
    rw [σF_app, whittakerFunction_rightTranslate])
theorem fixed_flat {ξ₀ : ∀ w : Ov v, (𝔉 w).Z → (𝔉 w).Fn} (h₀ : ξ₀ ∈ Flats 𝔉)
    (hl : ∀ w, ∀ η, (𝔉 w).Flat η → (∀ z, ∀ k ∈ IntegralGLSubgroup w.1 (Fin n), rt k (η z) = η z) → ∃ c : ℂ, ∀ z, η z = c • ξ₀ w z)
    {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) (hK : ∀ z, ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (F z) = F z) :
    ∃ c : ℂ, F = c • flatTensorGenerator Λ ξ₀ := by
  have : CompactSpace (SemilocalIntegralGL (Fin n) v) := isCompact_iff_compactSpace.1 isCompact_semilocalIntegralGL
  have cw : ∀ w : Ov v, CompactSpace (IntegralGLSubgroup w.1 (Fin n)) := fun w => isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  have key := fixed_span (σ := fun w => σF (𝔉 w)) (π := πF 𝔉 Λ) (T := FlatSectionTensorMap 𝔉 Λ) (κ := fun w => insertMaximalCompact w)
    (J := ⊤) (J' := fun _ => ⊤) πF_smooth (by simpa using isCompact_univ) (fun w => σF_smooth _)
    (fun w => by simpa using isCompact_univ) tensorFamily_equivariant_maximalCompact (fun _ _ _ => trivial)
    (fun j _ => ⟨fun w => ⟨gw w j.1, mem_semilocalIntegralGL_iff.1 j.2 w⟩, fun w => trivial, kF j⟩) (flat_mem_span_range_tensorFamily hF)
    (fun j _ => Subtype.ext (funext fun z => hK z j.1 j.2))
  let y₀ : ∀ w, FamilyFlatSections (𝔉 w) := fun w => ⟨ξ₀ w, h₀ w⟩
  have le : Submodule.span ℂ (FlatSectionTensorMap 𝔉 Λ '' {x | ∀ w, x w ∈ fx (σF (𝔉 w)) ⊤}) ≤ ℂ ∙ FlatSectionTensorMap 𝔉 Λ y₀ := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    have e : ∀ w, ∃ c : ℂ, x w = c • y₀ w := fun w => by
      obtain ⟨c, hc⟩ := hl w (x w).1 (x w).2 fun z k hk =>
        congrFun (congrArg Subtype.val (hx w ⟨k, hk⟩ trivial)) z
      exact ⟨c, Subtype.ext (funext hc)⟩
    choose c hc using e
    rw [funext hc, MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (le key)
  exact ⟨c, (congrArg Subtype.val hc).symm⟩
end UnitaryLift.Cl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Cl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory UnitaryLift.Fl
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem exists_unit (𝔉 : FamilyOverPlaces n v) (hU : IsUnramifiedFamily 𝔉) : ∃ χ, IsSat 𝔉 χ ∧ ∀ j, ‖χ j‖ = 1 := by
  choose χ h1 h2 using fun w => (sph_flat (𝔉 w) (hU w) (gl_adm _)).1
  exact ⟨fun j => χ j.1 j.2, h1, fun j => h2 j.1 j.2⟩
theorem casselmanShalika_family_span_eq (hok : IsUnramifiedAdditiveDatum ψ) (hodd : Odd ψ) (𝔉 : FamilyOverPlaces n v) (hU : IsUnramifiedFamily 𝔉) (χ : ZZ 𝔉) (Λ : FunctionalsOverPlaces 𝔉) (hχ : IsSat 𝔉 χ)
    (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) : ∃ (W : ZZ 𝔉 → FnL n v) (lam : ZZ 𝔉 → ℂ), (∀ z, IsTensorCasselmanShalika ψ (yV 𝔉 χ z) (W z)) ∧
      (∀ a, Laurent (residueCardAbove v) fun z => W z a) ∧
      (∀ z (s : ℂ) a, W (fun j => z j + s) a = (abA a : ℂ) ^ s * W z a) ∧
      Laurent (residueCardAbove v) lam ∧ lam ≠ 0 ∧ (fun z => lam z • W z) ∈ flatWhittakerFamilies 𝔉 Λ false ∧
      (∀ F ∈ flatWhittakerFamilies 𝔉 Λ false, (∀ z, ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (F z) = F z) → ∃ c : ℂ, F = fun z => (c * lam z) • W z) ∧
      ∀ z, (∀ w, Antitone fun i => (zc z w i).re) → W z ∈ WhittakerModelOverPlaces 𝔉 ψ false z ∧
        Submodule.span ℂ (Set.range fun a => rt a (W z)) = WhittakerModelOverPlaces 𝔉 ψ false z := by
  choose ξ W1 lam1 hF hl hcs hla hline hlam hval hanti using
    fun w => one_pkg (hok.cont w) (hodd w) (hU w) (hχ w) (hΛ w)
  have gen : ∀ z, (∏ w, lam1 w (zc z w)) • (tensorOverPlaces fun w => W1 w (zc z w)) = flatTensorGenerator Λ ξ z := fun z => funext fun a => by
    simp only [flatTensorGenerator, tensorOverPlaces_apply, hval, Finset.prod_mul_distrib, Pi.smul_apply, smul_eq_mul]
  have memW : ∀ z, (∀ w, Antitone fun i => (zc z w i).re) → (tensorOverPlaces fun w => W1 w (zc z w)) ∈ WhittakerModelOverPlaces 𝔉 ψ false z :=
    fun z hz => tensorOverPlaces_mem fun w => by
      rw [← (hanti w _ (hz w)).2]
      exact Submodule.subset_span ⟨1, rightTranslate_one₃ _⟩
  refine ⟨fun z => tensorOverPlaces fun w => W1 w (zc z w), fun z => ∏ w, lam1 w (zc z w), fun z => ⟨_, fun w => hcs w _, rfl⟩,
    fun a => SymplecticTransfer.LC.laurent_finset_prod₂ _ fun w _ => laurent_comp_component (hla w (gw w a)), fun z s a => ?_,
    SymplecticTransfer.LC.laurent_finset_prod₂ _ fun w _ => laurent_comp_component (hlam w), fun e => ?_, ?_, fun F hF' hK => ?_, fun z hz => ⟨memW z hz, ?_⟩⟩
  · simp only [tensorOverPlaces_apply, absDet_cpow_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => hline w (zc z w) s (gw w a)
  · obtain ⟨w, -, hw⟩ := Finset.prod_eq_zero_iff.1 (congrFun e 0)
    exact (hanti w (zc 0 w) fun i j _ => le_refl _).1 hw
  · simp only [gen]
    rw [flatWhittakerFamilies_false]
    exact Submodule.subset_span ⟨ξ, hF, rfl⟩
  · obtain ⟨c, rfl⟩ := fixed_flat hF hl hF' hK
    exact ⟨c, funext fun z => by rw [mul_smul, gen]; rfl⟩
  · refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact rightInvariant_placeTensorSpan (fun w => (𝔉 w).rInv_whittakerModel _) a _ (memW z hz)
    · rw [whittakerModelOverPlaces_false, PlaceTensorSpan, Submodule.span_le]
      rintro _ ⟨X, hX, rfl⟩
      have h1 := multilinear_mem_span_image (tensorMultilinear n v) (fun w => Set.range fun a => rt a (W1 w (zc z w))) X fun w => by
        rw [(hanti w _ (hz w)).2]; exact hX w
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨x, hx, rfl⟩
      choose g hg using hx
      refine ⟨semilocalGLOfComponents g, ?_⟩
      change rt _ (tensorOverPlaces _) = tensorOverPlaces _
      rw [rt_tensorOverPlaces₃]
      congr 1; funext w
      rw [placeComponent_mkGL]; exact hg w
end UnitaryLift.Cl
namespace UnitaryLift
open Classical in
theorem casselmanShalikaFamiliesAll_holds : CasselmanShalikaFamiliesAll := fun E _ _ _ n v ψ hn hok 𝔉 _ hodd =>
  ⟨fun y W hy h => Cl.casselmanShalika_dual_invariance_bound hok hodd 𝔉 W hy h, fun hU => ⟨Cl.exists_unit 𝔉 hU, fun χ Λ hχ hΛ =>
    Cl.casselmanShalika_family_span_eq hok hodd 𝔉 hU χ Λ hχ hΛ⟩⟩
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer AdelicSymplecticBasics
variable {K : Type} [Field K] [NumberField K] {w : AdelicSymplecticBasics.Pl K} {n : ℕ}
theorem exists_antitone_re_cpow_neg_eq_perm (y : Fin n → ℂ) (hy : ∀ i, y i ≠ 0) : ∃ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ),
    (Antitone fun i => (z i).re) ∧ ∀ i, (qv w : ℂ) ^ (-z i) = y (σ i) := by
  have q1 := one_lt_residueCard₇ w
  have L : 0 < Real.log (qv w) := Real.log_pos q1
  have q0 : (qv w : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ w).ne'
  refine ⟨Tuple.sort fun i => ‖y i‖, fun i => -(Complex.log (y (Tuple.sort (fun i => ‖y i‖) i)) / (Real.log (qv w) : ℝ)),
    fun i j hij => ?_, fun i => ?_⟩
  · have h := Tuple.monotone_sort (fun i => ‖y i‖) hij
    simp only [Function.comp] at h
    simp only [Complex.neg_re, Complex.div_ofReal_re, Complex.log_re]
    have := Real.log_le_log (norm_pos_iff.2 (hy _)) h
    exact neg_le_neg (div_le_div_of_nonneg_right this L.le)
  · rw [Complex.cpow_def_of_ne_zero q0, neg_neg, ← Complex.ofReal_log (residueCard_pos₃ w).le,
      mul_div_cancel₀ _ (by exact_mod_cast L.ne'), Complex.exp_log (hy _)]
theorem ofReal_zpow_neg_cpow_add {q : ℝ} (hq : 0 < q) (m : ℤ) (s : ℂ) (r : ℝ) :
    (((q ^ (-m) : ℝ) : ℂ)) ^ (s + r) = ((q : ℂ) ^ (-s)) ^ m * ((q ^ (-r * m) : ℝ) : ℂ) := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos hq _).ne'),
    ← Complex.ofReal_log (zpow_pos hq _).le, Real.log_zpow, Complex.cpow_def_of_ne_zero q0,
    ← Complex.exp_int_mul, ← Complex.ofReal_log hq.le, Real.rpow_def_of_pos hq, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem apply_unitriangular_mul_torus_mul (𝔣 : Fam n w) (hu : 𝔣.Unr) (h1 : ∀ i g, (𝔣.δ i).π g = 1) (z : 𝔣.Z) {ξ} (hξ : ξ ∈ 𝔣.InducedFamilySpace z) (u) (hu' : UniT u)
    (μ) (g) : ξ (u * tμ n w μ * g) =
      ((∏ a, ((qv w : ℂ) ^ (-z (𝔣.β.blk a))) ^ μ a) * (δnh w μ : ℂ)) • ξ g := by
  have sm : StrictMono 𝔣.β.blk := 𝔣.β.mono.strictMono_of_injective hu.1
  let e := Equiv.ofBijective _ ⟨hu.1, 𝔣.β.surj⟩
  have U : ∀ i, Unique (𝔣.β.B i) := fun i => ⟨⟨⟨e.symm i, e.apply_symm_apply i⟩⟩, fun a =>
    Subtype.ext (hu.1 (a.2.trans (e.apply_symm_apply i).symm))⟩
  have rho : ∀ a, 𝔣.β.rho (𝔣.β.blk a) = ((((n : ℝ) - 1) / 2 - a : ℝ) : ℂ) := fun a => by
    rw [Blocks.rho, show (Finset.univ.filter fun b => 𝔣.β.blk a < 𝔣.β.blk b) = Finset.Ioi a from
      Finset.ext fun b => by simp [sm.lt_iff_lt], show (Finset.univ.filter fun b => 𝔣.β.blk b < 𝔣.β.blk a) =
      Finset.Iio a from Finset.ext fun b => by simp [sm.lt_iff_lt], Fin.card_Ioi, Fin.card_Iio,
      Nat.sub_sub, Nat.cast_sub (by have := a.2; omega)]
    push_cast; ring
  obtain ⟨l, hl⟩ := Blocks.exists_hasLeviComponent (β := 𝔣.β) (p := u * tμ n w μ) fun a b h => by
    rw [LocalHarmonicAnalysis.Four.mul_t, hu' a b (sm.lt_iff_lt.1 h).le, one_apply_ne (sm.lt_iff_lt.1 h).ne', zero_mul]
  have lv : ∀ i, (l i).val default default = (unif w ^ μ (default : 𝔣.β.B i).1).val := fun i => by
    rw [← hl.2, LocalHarmonicAnalysis.Four.mul_t, hu' _ _ le_rfl, one_apply_eq, one_mul]
  rw [(Fam.mem_Pi.1 hξ).2 l _ g hl]
  have : (PiTensorProduct.map fun i => (𝔣.δ i).π (l i)) = 1 := by
    simp only [h1]
    exact PiTensorProduct.map_one
  beta_reduce
  rw [this, Module.End.one_apply]
  congr 1
  rw [δnh, Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← e.prod_comp]
  refine Finset.prod_congr rfl fun a _ => ?_
  have d : (default : 𝔣.β.B (e a)).1 = a := hu.1 (default : 𝔣.β.B (e a)).2
  rw [det_unique, lv, d, norm_unif_zpow]
  show _ ^ (z (e a) + 𝔣.β.rho (e a)) = _
  rw [show 𝔣.β.rho (e a) = _ from rho a, ofReal_zpow_neg_cpow_add (residueCard_pos₃ w)]
  rfl
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open SymplecticTransfer AdelicSymplecticBasics
theorem csAvg {K : Type} [Field K] [NumberField K] {w : AdelicSymplecticBasics.Pl K} {n : ℕ} {ψ} (h : SymplecticTransfer.OddUnram w ψ)
    (hc : Continuous ψ) {y : Fin n → ℂ} (hy : ∀ i, y i ≠ 0) {W} (hW : SymplecticTransfer.IsCasselmanShalika ψ y W) :
    ∃ (σ : Equiv.Perm (Fin n)) (φ : GL (Fin n) (Fv K w) → ℂ), IsLocallyConstant φ ∧
      (∀ u μ, ∀ k ∈ IntegralGLSubgroup w (Fin n), UniT u → φ (u * tμ n w μ * k) = (∏ i, y (σ i) ^ μ i) * (δnh w μ : ℂ)) ∧
      ∀ g c, ∫ k : IntegralGLSubgroup w (Fin n), W (g * k.1 * c) ∂normalizedHaar _ Set.univ =
        (∫ k : IntegralGLSubgroup w (Fin n), φ (k.1 * c) ∂normalizedHaar _ Set.univ) * W g := by
  classical
  obtain ⟨σ, z0, hz, hq⟩ := exists_antitone_re_cpow_neg_eq_perm (w := w) y hy
  let 𝔣 : Fam n w := TemperedForms.trivFam n w
  let z : 𝔣.Z := z0
  have hU : 𝔣.Unr := ⟨Function.injective_id, fun _ _ _ => MonoidHom.one_apply _⟩
  have h1 : ∀ i g, (𝔣.δ i).π g = 1 := fun _ _ => MonoidHom.one_apply _
  have hχ : 𝔣.IsSat 1 := fun i g _ => by rw [h1]; simp
  have χ1 : ∀ i, ‖(1 : 𝔣.Z) i‖ = 1 := fun i => by simp
  have hne : ψ ≠ 1 := fun e => by
    obtain ⟨x, -, hx⟩ := h.2.2
    exact hx (by rw [e]; rfl)
  obtain ⟨Λ, hΛ⟩ := WhittakerFunctionals.inJac_ps hc hne 𝔣 hU.1
  obtain ⟨-, ξ, hF, hK, h0, hl⟩ := Cl.sph_flat 𝔣 hU (Fl.gl_adm 𝔣)
  obtain ⟨⟨c0, e, hc0, hWv⟩, -⟩ := LocalHarmonicAnalysis.Sph.casselmanShalikaGL_holds 𝔣 hc ⟨h, hU⟩ 1 hχ Λ hΛ ξ hF hK h0
  obtain ⟨W', hcs, hval⟩ := hWv z
  have hy' : 𝔣.y 1 z = y ∘ σ := funext fun a => by
    show (1 : ℂ) * (qv w : ℂ) ^ (-z0 a) = y (σ a)
    rw [one_mul, hq]
  have hWW : W' = W := PolynomialSectionFamilies.cs_uniq hcs (by
    rw [hy']
    intro u μ k hk hu
    rw [hW u μ k hk hu, PolynomialSectionFamilies.schur_perm])
  subst hWW
  set lam : ℂ := c0 * (∏ i, (qv w : ℂ) ^ (e i * z i)) * (∏ i, ∏ j ∈ Finset.Ioi i,
      (1 - 𝔣.y 1 z i / 𝔣.y 1 z j / (qv w : ℂ))) with hlam
  have l0 : lam ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hc0 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)) (LF.cs_ne χ1 (z := z) ?_)
    · rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => (by exact_mod_cast (residueCard_pos₃ w).ne' : (qv w : ℂ) ≠ 0) h.1
    · exact hz
  have hm : ξ z ∈ 𝔣.InducedFamilySpace z := hF.1 z
  have KF : ∀ (z : 𝔣.Z) g, ∀ k ∈ IntegralGLSubgroup w (Fin n), ξ z (g * k) = ξ z g := fun z g k hk => congrFun (hK z k hk) g
  have x1 : ξ z 1 ≠ 0 := fun e0 => h0 (funext fun g => by
    obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
    have := KF 0 1 k hk
    rw [one_mul] at this
    rw [apply_unitriangular_mul_torus_mul 𝔣 hU h1 0 (hF.1 0) u hu μ k, this, ← hF.2 z 0 1 (one_mem _), e0]
    simp)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ x1
  refine ⟨σ, fun g => f (ξ z g), (Fam.smooth_of_mem_inducedFamilySpace hm).isLocallyConstant.comp f, fun u μ k hk hu => ?_, fun g c => ?_⟩
  · have := KF z 1 k hk
    rw [one_mul] at this
    beta_reduce
    rw [apply_unitriangular_mul_torus_mul 𝔣 hU h1 z hm u hu μ k, this, map_smul, hf, smul_eq_mul, mul_one]
    congr 1
    exact Finset.prod_congr rfl fun a _ => by
      show ((qv w : ℂ) ^ (-z0 a)) ^ μ a = _
      rw [hq]
  have hm' : rt c (ξ z) ∈ 𝔣.InducedFamilySpace z := 𝔣.isRightInvariantSpace_inducedFamilySpace z c _ hm
  obtain ⟨T, t1, t2, t3⟩ := LocalHarmonicAnalysis.Four.sum_translate_eq_card_mul_integral (Fam.smooth_of_mem_inducedFamilySpace hm')
  obtain ⟨C, hC⟩ := hl z _ (Submodule.sum_mem _ fun t _ => 𝔣.isRightInvariantSpace_inducedFamilySpace z t.1 _ hm') t2
  have hv : ∀ a, Λ z (rt a (ξ z)) = lam * W' a := hval
  have a1 := t3 (Λ z) g
  rw [hC, rightTranslate_smul, map_smul, hv] at a1
  simp only [rightTranslate_rightTranslate, hv, smul_eq_mul] at a1
  rw [integral_const_mul] at a1
  have a2 := t3 (f ∘ₗ LinearMap.proj 1) 1
  rw [hC, rightTranslate_one₃] at a2
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, map_smul, hf, rightTranslate_apply₂, one_mul, smul_eq_mul, mul_one] at a2
  have N0 : (T.card : ℂ) ≠ 0 := by exact_mod_cast t1.card_pos.ne'
  refine mul_left_cancel₀ (mul_ne_zero N0 l0) ?_
  linear_combination (-1 : ℂ) * a1 + lam * W' g * a2
end UnitaryLift
end
end
