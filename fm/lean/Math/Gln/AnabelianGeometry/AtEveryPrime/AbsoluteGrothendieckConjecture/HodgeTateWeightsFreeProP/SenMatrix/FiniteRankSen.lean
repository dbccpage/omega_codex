import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.FiniteRankSen
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Claim Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finite_rank_sen_derivative_atEveryPrime : finiteRankSenDerivativeAtEveryPrime p := by
  classical
  intro hp3 R H V Th u _hH hu hDu v w hDv
  have hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p :=
    AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen_atEveryPrime hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)
  set F : Matrix (Fin R) (Fin R) ℂ_[p] := (Matrix.of u)ᵀ with hFdef
  have hFu : IsUnit F :=
    (Matrix.isUnit_transpose _).2 (Matrix.linearIndependent_rows_iff_isUnit.1 hu)
  have hdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).1 hFu
  have hFinv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F hdet
  have hinvF : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hdet
  set a : Fin R → ℂ_[p] := F⁻¹ *ᵥ v with ha
  have hva : v = F *ᵥ a := by rw [ha, Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec]
  obtain ⟨-, Hv, hHvo, -, hvfix, hvlim⟩ := hDv
  choose Hu hHuo _hHuH hufix hulim using fun l => (hDu l).2
  let Hc : Subgroup (padicInertiaSubgroup p) := Hv ⊓ ⨅ l, Hu l
  have hHco : IsOpen (Hc : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hHvo.inter (isOpen_iInter_of_finite hHuo)
  have hHcv : ∀ σ ∈ Hc, σ ∈ Hv := fun σ h => h.1
  have hHcu : ∀ σ ∈ Hc, ∀ l, σ ∈ Hu l := fun σ h l => Subgroup.mem_iInf.1 h.2 l
  set S : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hc ∧ inertiaCyclotomicChar p σ ≠ 1} with hS
  let W : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) ℂ_[p] :=
    fun σ => Matrix.of (V σ) * F.map (fun x => σ • x)
  have hWcol : ∀ σ l i, W σ i l = semilinearMatrixAction p V σ (u l) i := by
    intro σ l i
    simp [W, semilinearMatrixAction, Matrix.mul_apply, tsum_fintype, hFdef]
  have hrhov : ∀ σ, semilinearMatrixAction p V σ v = W σ *ᵥ (fun j => σ • a j) := by
    intro σ
    rw [semilinearMatrixAction_eq_mulVec]
    conv_lhs => rw [hva]
    rw [inertia_smul_mulVec₂, Matrix.mulVec_mulVec]
  have hafix : ∀ σ ∈ Hc, inertiaCyclotomicChar p σ = 1 → (fun j => σ • a j) = a := by
    intro σ hσ h1
    have hW : W σ = F := by
      ext i l
      rw [hWcol, hufix l σ (hHcu σ hσ l) h1]
      rfl
    have e : F *ᵥ (fun j => σ • a j) = F *ᵥ a := by
      have e0 : W σ *ᵥ (fun j => σ • a j) = F *ᵥ a := by
        rw [← hrhov, hvfix σ (hHcv σ hσ) h1, ← hva]
      rwa [hW] at e0
    have e2 := congrArg (fun x => F⁻¹ *ᵥ x) e
    simpa only [Matrix.mulVec_mulVec, hinvF, Matrix.one_mulVec] using e2
  have tv : Tendsto (fun σ => fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ v i - v i))
      (𝓝[S] 1) (𝓝 w) :=
    tendsto_of_vnorm (hvlim.mono_left (nhdsWithin_mono _ fun σ h => ⟨hHcv σ h.1, h.2⟩))
  have tu : ∀ l, Tendsto (fun σ => fun i =>
      (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ (u l) i - u l i))
      (𝓝[S] 1) (𝓝 (infiniteMatrixMulVec p Th (u l))) := fun l =>
    tendsto_of_vnorm
      ((hulim l).mono_left (nhdsWithin_mono _ fun σ h => ⟨hHcu σ h.1 l, h.2⟩))
  set G : Matrix (Fin R) (Fin R) ℂ_[p] := Matrix.of fun i l => infiniteMatrixMulVec p Th (u l) i with hGdef
  let M : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) ℂ_[p] :=
    fun σ => Matrix.of fun i l => (cyclotomicCharCp p σ - 1)⁻¹ * (W σ i l - F i l)
  have tM : Tendsto M (𝓝[S] 1) (𝓝 G) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => ?_
    refine ((tendsto_pi_nhds.1 (tu l)) i).congr fun σ => ?_
    simp only [M, Matrix.of_apply, hWcol]
    rfl
  have tsa : Tendsto (fun σ : padicInertiaSubgroup p => fun j => σ • a j) (𝓝[S] 1) (𝓝 a) := by
    have h0 : Tendsto (fun σ : padicInertiaSubgroup p => fun j => σ • a j) (𝓝 1)
        (𝓝 (fun j => (1 : padicInertiaSubgroup p) • a j)) :=
      (continuous_pi fun j => continuous_baseGaloisGroup_orbit (a j)).tendsto 1
    have e1 : (fun j => (1 : padicInertiaSubgroup p) • a j) = a := funext fun j => one_smul _ _
    rw [e1] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hkey : ∀ σ, (fun l => (cyclotomicCharCp p σ - 1)⁻¹ * (σ • a l - a l)) =
      F⁻¹ *ᵥ ((fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ v i - v i)) -
        M σ *ᵥ (fun j => σ • a j)) := by
    intro σ
    set c := (cyclotomicCharCp p σ - 1)⁻¹ with hc
    have hM : M σ = c • (W σ - F) := by
      ext i l
      simp [M, hc, smul_eq_mul]
    have e1 : (fun i => c * (semilinearMatrixAction p V σ v i - v i)) =
        c • (W σ *ᵥ (fun j => σ • a j) - F *ᵥ a) := by
      funext i
      rw [hrhov]
      conv_lhs => rw [hva]
      simp
    have e2 : (fun l => c * (σ • a l - a l)) = c • ((fun j => σ • a j) - a) := by
      funext l; simp
    rw [e1, hM, Matrix.smul_mulVec, Matrix.sub_mulVec, e2, ← smul_sub, Matrix.mulVec_smul,
      sub_sub_sub_cancel_left, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hinvF, Matrix.one_mulVec]
  have tlim : Tendsto (fun σ => fun l => (cyclotomicCharCp p σ - 1)⁻¹ * (σ • a l - a l)) (𝓝[S] 1)
      (𝓝 (F⁻¹ *ᵥ (w - G *ᵥ a))) := by
    have hc : Continuous fun x : Matrix (Fin R) (Fin R) ℂ_[p] × (Fin R → ℂ_[p]) => x.1 *ᵥ x.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    have t1 := (hc.tendsto (G, a)).comp (tM.prodMk_nhds tsa)
    have t2 := tv.sub t1
    have hc2 : Continuous fun x : Fin R → ℂ_[p] => F⁻¹ *ᵥ x :=
      continuous_const.matrix_mulVec continuous_id
    exact ((hc2.tendsto _).comp t2).congr fun σ => (hkey σ).symm
  have hZ : F⁻¹ *ᵥ (w - G *ᵥ a) = 0 := by
    funext l
    refine hD0 Hc (a l) _ hHco ?_ ?_
    · intro σ hσ h1
      exact congrFun (hafix σ hσ (Units.val_eq_one.mp h1)) l
    · have hset : {σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1} = S := by
        ext σ
        simp only [Set.mem_ofPred_eq, inertiaCyclotomicCharVal_ne_one_iff, hS]
      rw [hset]
      refine (tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_pi_nhds.1 tlim) l)).congr fun σ => ?_
      rw [iota_chi]
  have hw : w = G *ᵥ a := by
    have e := congrArg (fun x => F *ᵥ x) hZ
    simp only [Matrix.mulVec_mulVec, hFinv, Matrix.one_mulVec, Matrix.mulVec_zero] at e
    exact sub_eq_zero.1 e
  have hG : G = Matrix.of Th * F := by
    ext i l
    simp [hGdef, infiniteMatrixMulVec, tsum_fintype, Matrix.mul_apply, hFdef]
  rw [hw, hG, ← Matrix.mulVec_mulVec, ← hva, infiniteMatrixMulVec_eq_mulVec]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
