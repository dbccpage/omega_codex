import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.FixedFrameVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.MonomialImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.IdentityStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.GroupRingBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.FiniteSetVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem integralMatrixIndicatorIdentity_of_three_le (hp3 : 3 ≤ p) : integralMatrixIndicatorIdentity p := by
  classical
  intro h H hH a ha ha1 haC n0
  have hp2 : p ≠ 2 := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let TD := AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2
  obtain ⟨hv0, hv1, hcn, -⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds p hp3 _ TD
  set vb := TD.eps 0 - 1 with hvb
  obtain ⟨hUb, hUn, hcong⟩ := untiltCocycleMatrix_cocycle_bounds_one TD H a vb ha haC hv0 hv1
  obtain ⟨H', c, hH'o, hH'H, hF⟩ := exists_isOpen_subgroup_hasFrameAtLevel hp3 TD (monomialIndexType h) H _ _ hH hUb hUn hcong
  refine ⟨H', c, (p : ℝ) ^ h + p, hH'o, hH'H, fun ν => ?_⟩
  set cν := sharpRadiusElement p TD vb ν with hcν
  have hcn' : ‖cν‖ = torsionPointRadius p ν := hcn ν
  have hcpos : 0 < ‖cν‖ := by rw [hcn']; unfold torsionPointRadius; positivity
  have hc0 : cν ≠ 0 := norm_pos_iff.mp hcpos
  have hc1 : ‖cν‖ < 1 := by
    rw [hcn']; unfold torsionPointRadius
    refine Real.rpow_lt_one_of_one_lt_of_neg hp1 ?_
    have : (0 : ℝ) < (p : ℝ) ^ (ν + 1) * ((p : ℝ) - 1) := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    exact div_neg_of_neg_of_pos (by norm_num) this
  have hc : (p : ℝ) ^ (-(1 / (p : ℝ) ^ ν)) ≤ ‖cν‖ := by
    rw [hcn']; unfold torsionPointRadius
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    have hpν : (0 : ℝ) < (p : ℝ) ^ ν := by positivity
    have hle : (p : ℝ) ^ ν ≤ (p : ℝ) ^ (ν + 1) * ((p : ℝ) - 1) := by
      have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      have h1 : (1 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      calc (p : ℝ) ^ ν = (p : ℝ) ^ ν * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) ^ ν * ((p : ℝ) * ((p : ℝ) - 1)) := by gcongr
        _ = (p : ℝ) ^ (ν + 1) * ((p : ℝ) - 1) := by rw [pow_succ]; ring
    rw [neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le hpν hle)
  obtain ⟨d, g, i0, F', hgb, hgc, hfix, hFm, hF'm, hFF', hF'F, hF'n⟩ :=
    projected_frame_fixed_by_level_subgroup hp3 augmentationCoeffBound_holds augmentationCoeffEquivariance_holds TD H hH a ha ha1 haC vb ν hc0 hc (hUn ν) H' hH'o
      hH'H (ν + c) (hF ν)
  have hK : ∀ x b, ‖scaledAugmentationCoeff (p := p) (h := h) ν cν x b‖ ≤ (p : ℝ) ^ h :=
    scaledAugmentationCoeff_le augmentationCoeffBound_holds hc0 hc
  have hph : (0 : ℝ) ≤ (p : ℝ) ^ h := by positivity
  set q : Fin (d + 1) × monomialIndexType h → LatticeModPrimePow p h ν → ℂ_[p] := fun j b => projToFiniteQuotientFun ν cν (g j) b
    with hqdef
  have hqb : ∀ j b, ‖q j b‖ ≤ (p : ℝ) ^ h := by
    intro j b
    have := projToFiniteQuotientFun_le hK hph zero_le_one (hgb j) b
    rwa [one_mul] at this
  set a0 : LatticeModPrimePow p h ν := fun i => (n0 i : ZMod (p ^ ν)) with ha0
  set P0 : padicIntMvPowerSeries p h := ∏ j, onePlusXPadicPow p j (n0 j : ℤ_[p]) with hP0
  set e : monomialIndexType h → ℂ_[p] := fun x => cν ^ x.2.degree * (rankOneBaseCp p).ι (coeff x.2 P0) with hedef
  have he1 : ∀ x, ‖e x‖ ≤ ‖cν‖ ^ x.2.degree := by
    intro x
    rw [hedef, norm_mul, norm_pow, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have he1' : ∀ x, ‖e x‖ ≤ 1 := fun x => (he1 x).trans (pow_le_one₀ (norm_nonneg _) hc1.le)
  have hec : Tendsto e cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := tendsto_pow_degree_sub_cofinite (R := 1) (h := h) (norm_nonneg cν) hc1 0
    simp only [Nat.sub_zero] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) he1 ht
  have hpie : ∀ b, projToFiniteQuotientFun ν cν e b = if b = a0 then 1 else 0 := by
    intro b
    have h1 := ((hasSum_coeff_prod_mul_augmentationMonomialCoeff (p := p) n0 b).map ((rankOneBaseCp p).ι : ℤ_[p] →+* ℂ_[p])
      (rankOneBaseCp p).ι_cont)
    have h2 := (Equiv.hasSum_iff (Equiv.uniqueProd (Fin h →₀ ℕ) (Fin 1))).mpr h1
    unfold projToFiniteQuotientFun
    have key : (fun x : monomialIndexType h => e x * scaledAugmentationCoeff ν cν x b) =
        fun x => (rankOneBaseCp p).ι (coeff x.2 P0 * augmentationMonomialCoeff p ν x.2 b) := by
      funext x
      rw [hedef, scaledAugmentationCoeff, map_mul]
      have hcd : cν ^ x.2.degree ≠ 0 := pow_ne_zero _ hc0
      field_simp
    have h3 : HasSum (fun x : monomialIndexType h => (rankOneBaseCp p).ι (coeff x.2 P0 * augmentationMonomialCoeff p ν x.2 b))
        ((rankOneBaseCp p).ι (if b = a0 then 1 else 0)) := h2
    rw [key, h3.tsum_eq, apply_ite (rankOneBaseCp p).ι, map_one, map_zero]
  set mF : nullColMatrix ℂ_[p] (monomialIndexType h) := ⟨fun i k => g (i0, k) i, hFm⟩ with hmF
  set mF' : nullColMatrix ℂ_[p] (monomialIndexType h) := ⟨F', hF'm⟩ with hmF'
  set i1 : monomialIndexType h := (0, 0) with hi1
  have hEm : isNullColMatrix (fun y z : monomialIndexType h => if z = i1 then e y else 0) := by
    refine ⟨⟨1, fun y z => ?_⟩, fun z => ?_⟩
    · dsimp only
      split_ifs
      · exact he1' y
      · rw [norm_zero]; exact zero_le_one
    · by_cases hz : z = i1
      · simp only [hz, if_true]; exact hec
      · simp only [hz, if_false]; exact tendsto_const_nhds
  set mE : nullColMatrix ℂ_[p] (monomialIndexType h) := ⟨fun y z => if z = i1 then e y else 0, hEm⟩ with hmE
  have hFF'1 : mF * mF' = 1 := Subtype.ext hFF'
  have hsp : mF * (mF' * mE) = mE := by rw [← mul_assoc, hFF'1, one_mul]
  set lam' : monomialIndexType h → ℂ_[p] := fun k => (mF' * mE).1 k i1 with hlam'
  have hl'c : Tendsto lam' cofinite (𝓝 0) := isNullColMatrix_tendsto_column (mF' * mE).2 i1
  have hmEn : ‖mE‖ ≤ 1 := by
    refine nullColMatrix_norm_le_of_forall_le mE 1 zero_le_one (fun y z => ?_)
    show ‖(if z = i1 then e y else 0)‖ ≤ 1
    split_ifs
    · exact he1' y
    · rw [norm_zero]; exact zero_le_one
  have hl'b : ∀ k, ‖lam' k‖ ≤ p := by
    intro k
    calc ‖lam' k‖ ≤ ‖mF' * mE‖ := nullColMatrix_norm_entry_le _ _ _
      _ ≤ ‖mF'‖ * ‖mE‖ := norm_mul_le _ _
      _ ≤ p * 1 := mul_le_mul hF'n hmEn (norm_nonneg _) (by positivity)
      _ = p := mul_one _
  have hrecon : ∀ x, ∑' k, lam' k * g (i0, k) x = e x := by
    intro x
    have h1 := congrFun (congrFun (congrArg Subtype.val hsp) x) i1
    rw [nullColMatrix_val_mul] at h1
    have h2 : mE.1 x i1 = e x := by simp [hmE]
    rw [h2] at h1
    rw [← h1]
    exact tsum_congr (fun k => by rw [mul_comm])
  have hspan : ∀ b, ∑' k, lam' k * q (i0, k) b = if b = a0 then 1 else 0 := by
    intro b
    have h1 := projToFiniteQuotientFun_comb hK hph hl'c (w := fun k => g (i0, k)) (fun k x => hgb _ x)
      (fun k => hgc _) b
    rw [← hpie b, ← h1]
    congr 1
    exact funext hrecon
  set Gs := levelSubgroupOf H' (ν + c) with hGs
  have hGsH : ∀ σ ∈ Gs, σ ∈ H := fun σ hσ => hH'H (levelSubgroupOf_mem.mp hσ).1
  letI inst : MulAction Gs (LatticeModPrimePow p h ν) :=
    { smul := fun σ b => matrixActZMod p ν (a σ) b
      one_smul := fun b => by
        show matrixActZMod p ν (a ((1 : Gs) : padicInertiaSubgroup p)) b = b
        rw [Subgroup.coe_one, ha1, matrixActZMod_one]
      mul_smul := fun σ τ b => by
        show matrixActZMod p ν (a ((σ * τ : Gs) : padicInertiaSubgroup p)) b =
          matrixActZMod p ν (a σ) (matrixActZMod p ν (a τ) b)
        rw [Subgroup.coe_mul, ha σ (hGsH σ σ.2) τ (hGsH τ τ.2), matrixActZMod_mul] }
  have hsmul : ∀ (σ : Gs) (b : LatticeModPrimePow p h ν), σ • b = matrixActZMod p ν (a σ) b := fun _ _ => rfl
  obtain ⟨eI, heI⟩ := Countable.exists_injective_nat (monomialIndexType h)
  set lamN : ℕ → ℂ_[p] := Function.extend eI lam' 0 with hlamN
  set qN : ℕ → LatticeModPrimePow p h ν → ℂ_[p] := Function.extend eI (fun k b => q (i0, k) b) 0 with hqN
  have hlamN_e : ∀ k, lamN (eI k) = lam' k := fun k => heI.extend_apply _ _ k
  have hqN_e : ∀ k, qN (eI k) = fun b => q (i0, k) b := fun k => heI.extend_apply _ _ k
  have hlamN_n : ∀ m, (¬ ∃ k, eI k = m) → lamN m = 0 := fun m hm => by
    rw [hlamN, Function.extend_apply' _ _ _ hm]; rfl
  have hqN_n : ∀ m, (¬ ∃ k, eI k = m) → qN m = 0 := fun m hm => by
    rw [hqN, Function.extend_apply' _ _ _ hm]; rfl
  have hprod : ∀ (f : ℂ_[p] → ℂ_[p]), f 0 = 0 → ∀ b,
      (fun m => lamN m * f (qN m b)) = Function.extend eI (fun k => lam' k * f (q (i0, k) b)) 0 := by
    intro f hf0 b
    funext m
    by_cases hm : ∃ k, eI k = m
    · obtain ⟨k, rfl⟩ := hm
      rw [heI.extend_apply, hlamN_e, hqN_e]
    · rw [Function.extend_apply' _ _ _ hm, hlamN_n m hm, zero_mul]; rfl
  have hsumN : ∀ (f : ℂ_[p] → ℂ_[p]), f 0 = 0 → (∀ z, ‖f z‖ ≤ ‖z‖) → ∀ b,
      Summable (fun m => lamN m * f (qN m b)) := by
    intro f hf0 hf b
    rw [hprod f hf0 b, summable_extend_zero heI]
    exact summable_mul_of_tendsto_zero_of_bounded hl'c (fun k => (hf _).trans (hqb _ b))
  have htsN : ∀ (f : ℂ_[p] → ℂ_[p]), f 0 = 0 → ∀ b,
      ∑' m, lamN m * f (qN m b) = ∑' k, lam' k * f (q (i0, k) b) := by
    intro f hf0 b
    rw [hprod f hf0 b, tsum_extend_zero heI]
  have hqeq : ∀ m (τ : Gs) b, qN m (τ • b) = (τ : padicInertiaSubgroup p) • qN m b := by
    intro m τ b
    by_cases hm : ∃ k, eI k = m
    · obtain ⟨k, rfl⟩ := hm
      rw [hqN_e, hsmul]
      exact hfix τ τ.2 (i0, k) b
    · rw [hqN_n m hm]
      exact (smul_zero _).symm
  have hcoef := identityOfEquivariantVectors_holds (p := p) Gs (LatticeModPrimePow p h ν) a0 lamN qN hqeq
    (fun b => by simpa using hsumN id rfl (fun z => le_rfl) b)
    (fun b => by
      have := htsN id rfl b
      simp only [id] at this
      rw [this, hspan b]
      by_cases hb : b = a0 <;> simp [hb])
  refine ⟨lamN, fun m => qN m a0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.cofinite_eq_atTop, Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_cofinite]
    have hfin : {k | ¬ dist (lam' k) 0 < ε}.Finite := eventually_cofinite.mp
      (Metric.tendsto_nhds.mp hl'c ε hε)
    refine (hfin.image eI).subset ?_
    intro m hm
    by_cases hk : ∃ k, eI k = m
    · obtain ⟨k, rfl⟩ := hk
      refine ⟨k, ?_, rfl⟩
      simpa [hlamN_e] using hm
    · exfalso
      apply hm
      rw [hlamN_n m hk, dist_self]; exact hε
  · intro m
    by_cases hk : ∃ k, eI k = m
    · obtain ⟨k, rfl⟩ := hk
      rw [hlamN_e]
      exact (hl'b k).trans (by linarith [pow_nonneg hp0.le h])
    · rw [hlamN_n m hk, norm_zero]; positivity
  · intro m
    by_cases hk : ∃ k, eI k = m
    · obtain ⟨k, rfl⟩ := hk
      show ‖qN (eI k) a0‖ ≤ _
      rw [hqN_e]
      exact (hqb _ a0).trans (by linarith)
    · show ‖qN m a0‖ ≤ _
      rw [hqN_n m hk]; simp only [Pi.zero_apply, norm_zero]; positivity
  · intro m σ hσ hcl hst
    have hσG : σ ∈ Gs := levelSubgroupOf_mem.mpr ⟨hσ, hcl⟩
    have := hqeq m ⟨σ, hσG⟩ a0
    rw [hsmul] at this
    simp only at this
    rw [hst] at this
    exact this.symm
  · intro τ hτ hcl
    have hτG : τ ∈ Gs := levelSubgroupOf_mem.mpr ⟨hτ, hcl⟩
    have hsτ := hsumN (fun z => τ • z) (smul_zero _) (fun z => le_of_eq (norm_baseGaloisGroup_smul p τ z)) a0
    have := hcoef ⟨τ, hτG⟩ hsτ
    rw [hsmul] at this
    convert this using 2

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
