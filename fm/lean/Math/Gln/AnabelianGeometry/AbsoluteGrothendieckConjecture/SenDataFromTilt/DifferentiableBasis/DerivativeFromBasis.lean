import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.ColumnMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem iota_chi (σ : baseGaloisGroup p) :
    (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) = cyclotomicCharCp p σ - 1 := by
  rw [map_sub, map_one]; rfl

theorem inertiaCyclotomicCharVal_ne_one_iff (σ : baseGaloisGroup p) : inertiaCyclotomicCharVal p σ ≠ 1 ↔ inertiaCyclotomicChar p σ ≠ 1 := by
  simp only [inertiaCyclotomicCharVal, ne_eq, Units.val_eq_one]

theorem norm_sub3 {M : Type} [NormedRing M] [IsUltrametricDist M] (a b c : M) :
    ‖a - b - c‖ ≤ max ‖a‖ (max ‖b‖ ‖c‖) := by
  have h1 := IsUltrametricDist.norm_add_le_max (a - b) (-c)
  have h2 := IsUltrametricDist.norm_add_le_max a (-b)
  rw [← sub_eq_add_neg, norm_neg] at h1 h2
  refine h1.trans (max_le (h2.trans (max_le (le_max_left _ _) ?_)) ?_)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem derivativeFromDiffBasis_holds : derivativeFromDiffBasis p := by
  intro hD0 I _ H H'' V F F' G _hH hV hle hDB
  obtain ⟨hH''o, hF, hF', hG, hFF', hF'F, hfix, hlim⟩ := hDB
  let mF : nullColMatrix ℂ_[p] I := ⟨F, hF⟩
  let mF' : nullColMatrix ℂ_[p] I := ⟨F', hF'⟩
  let mG : nullColMatrix ℂ_[p] I := ⟨G, hG⟩
  have hinv1 : mF * mF' = 1 := Subtype.ext (by rw [nullColMatrix_val_mul, nullColMatrix_val_one]; exact hFF')
  have hinv2 : mF' * mF = 1 := Subtype.ext (by rw [nullColMatrix_val_mul, nullColMatrix_val_one]; exact hF'F)
  have hcancel : ∀ X : nullColMatrix ℂ_[p] I, mF' * (mF * X) = X := fun X => by
    rw [← mul_assoc, hinv2, one_mul]
  have hVectorFieldMatrix : ∀ σ ∈ H, isNullColMatrix (V σ) := fun σ hσ => (hV.1 σ hσ).1
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  refine ⟨isMat_mul hG hF', ?_, ?_⟩
  · intro v w hv hDiff
    obtain ⟨hw, Hv, hHvo, hHvH, hvfix, hvlim⟩ := hDiff
    let mv : nullColMatrix ℂ_[p] I := ⟨equalColumnsMatrix₂ v, isMat_col hv⟩
    let mw : nullColMatrix ℂ_[p] I := ⟨equalColumnsMatrix₂ w, isMat_col hw⟩
    set mA : nullColMatrix ℂ_[p] I := mF' * mv with hmA
    set mZ : nullColMatrix ℂ_[p] I := mF' * (mw - mG * mA) with hmZ
    have hvA : mv = mF * mA := by rw [hmA, ← mul_assoc, hinv1, one_mul]
    let Hc : Subgroup (baseGaloisGroup p) := Hv ⊓ H''
    have hHco : IsOpen (Hc : Set (baseGaloisGroup p)) := hHvo.inter hH''o
    have hkey : ∀ σ ∈ Hc, ∀ k j,
        ‖(cyclotomicCharCp p σ - 1)⁻¹ * (σ • mA.1 k j - mA.1 k j) - mZ.1 k j‖ ≤
        ‖mF'‖ * max (vectorSupNorm p (fun i =>
            (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ v i - v i) - w i))
          (max (matrixSupNorm (fun i k => (cyclotomicCharCp p σ - 1)⁻¹ *
              (tsumMatrixMul (V σ) (fun i k => σ • F i k) i k - F i k) - G i k) * ‖mA‖)
            (‖mG‖ * ‖czeroMatrixGaloisHom σ mA - mA‖)) := by
      intro σ hσ k j
      have hσH : σ ∈ H := hle hσ.2
      set c := (cyclotomicCharCp p σ - 1)⁻¹ with hc
      set s : nullColMatrix ℂ_[p] I := nullColScalarMatrix c with hs
      set mVσ : nullColMatrix ℂ_[p] I := ⟨V σ, hVectorFieldMatrix σ hσH⟩ with hmVσ
      set φA := czeroMatrixGaloisHom σ mA with hφA
      set mW : nullColMatrix ℂ_[p] I := mVσ * czeroMatrixGaloisHom σ mF with hmW
      set mρ : nullColMatrix ℂ_[p] I := mVσ * czeroMatrixGaloisHom σ mv with hmρ
      have hρW : mρ = mW * φA := by
        rw [hmρ, hmW, hφA, hvA, map_mul, mul_assoc]
      have hsc : ∀ X : nullColMatrix ℂ_[p] I, mF' * (s * X) = s * (mF' * X) := fun X => by
        rw [← mul_assoc, nullColScalarMatrix_comm, mul_assoc]
      have hX : s * (φA - mA) - mZ = mF' * (s * (mρ - mv) - mw) -
          mF' * ((s * (mW - mF) - mG) * φA) - mF' * (mG * (φA - mA)) := by
        rw [hρW, hmZ]
        simp only [mul_sub, sub_mul, mul_assoc, hsc, hcancel]
        rw [← hmA]
        abel
      have hentry : (s * (φA - mA) - mZ).1 k j = c * (σ • mA.1 k j - mA.1 k j) - mZ.1 k j := by
        rw [nullColMatrix_val_sub, Pi.sub_apply, Pi.sub_apply, scal_mul_val, nullColMatrix_val_sub,
          Pi.sub_apply, Pi.sub_apply, czeroMatrixGaloisHom_val]
      have h1 : ‖s * (mρ - mv) - mw‖ = vectorSupNorm p (fun i =>
          c * (semilinearMatrixAction p V σ v i - v i) - w i) := by
        rw [nullColMatrix_norm_eq, ← matrixSupNorm_equalColumnsMatrix]
        congr 1
        funext i j'
        rw [nullColMatrix_val_sub, Pi.sub_apply, Pi.sub_apply, scal_mul_val, nullColMatrix_val_sub,
          Pi.sub_apply, Pi.sub_apply]
        rfl
      have h2 : ‖s * (mW - mF) - mG‖ = matrixSupNorm (fun i k => c *
          (tsumMatrixMul (V σ) (fun i k => σ • F i k) i k - F i k) - G i k) := by
        rw [nullColMatrix_norm_eq]
        congr 1
        funext i k'
        rw [nullColMatrix_val_sub, Pi.sub_apply, Pi.sub_apply, scal_mul_val, nullColMatrix_val_sub,
          Pi.sub_apply, Pi.sub_apply]
        rfl
      rw [← hentry]
      refine (nullColMatrix_norm_entry_le _ k j).trans ?_
      rw [hX]
      refine (norm_sub3 _ _ _).trans ?_
      have e1 := norm_mul_le mF' (s * (mρ - mv) - mw)
      have e2 := norm_mul_le mF' ((s * (mW - mF) - mG) * φA)
      have e3 := norm_mul_le mF' (mG * (φA - mA))
      have e4 := norm_mul_le (s * (mW - mF) - mG) φA
      have e5 := norm_mul_le mG (φA - mA)
      have hφn : ‖φA‖ = ‖mA‖ := czeroMatrixGaloisHom_norm σ mA
      rw [h1] at e1
      rw [h2, hφn] at e4
      have hF'0 : 0 ≤ ‖mF'‖ := norm_nonneg _
      refine max_le (e1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hF'0))
        (max_le ?_ ?_)
      · refine e2.trans (mul_le_mul_of_nonneg_left (e4.trans ?_) hF'0)
        exact (le_max_left _ _).trans (le_max_right _ _)
      · refine e3.trans (mul_le_mul_of_nonneg_left (e5.trans ?_) hF'0)
        exact (le_max_right _ _).trans (le_max_right _ _)
    set S := {σ | σ ∈ Hc ∧ inertiaCyclotomicChar p σ ≠ 1} with hS
    have hSv : S ⊆ {σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1} := fun σ hσ => ⟨hσ.1.1, hσ.2⟩
    have hS'' : S ⊆ {σ | σ ∈ H'' ∧ inertiaCyclotomicChar p σ ≠ 1} := fun σ hσ => ⟨hσ.1.2, hσ.2⟩
    have t1 := hvlim.mono_left (nhdsWithin_mono _ hSv)
    have t2 := (hlim.mono_left (nhdsWithin_mono _ hS'')).mul_const ‖mA‖
    rw [zero_mul] at t2
    have hAcol : tendstoZeroCofinite p (fun k => mA.1 k i0) := mA.2.2 i0
    have hAconst : ∀ k j, mA.1 k j = mA.1 k i0 := fun k j => rfl
    have t3 : Tendsto (fun σ => ‖mG‖ * ‖czeroMatrixGaloisHom σ mA - mA‖) (𝓝[S] 1) (𝓝 0) := by
      have h0 := (orbit_c0 hAcol).mono_left (nhdsWithin_le_nhds (s := S))
      have := h0.const_mul ‖mG‖
      rw [mul_zero] at this
      refine this.congr (fun σ => ?_)
      congr 1
      rw [nullColMatrix_norm_eq, ← matrixSupNorm_equalColumnsMatrix]
      congr 1
    have tB := ((t1.max (t2.max t3)).const_mul ‖mF'‖)
    rw [max_self, max_self, mul_zero] at tB
    have hZ0 : ∀ k j, mZ.1 k j = 0 := by
      intro k j
      refine hD0 Hc (mA.1 k j) (mZ.1 k j) hHco ?_ ?_
      · intro σ hσ hχ
        have hχ' : inertiaCyclotomicChar p σ = 1 := Units.val_eq_one.mp hχ
        have hσH : σ ∈ H := hle hσ.2
        have hρv : semilinearMatrixAction p V σ v = v := hvfix σ hσ.1 hχ'
        let mVσ : nullColMatrix ℂ_[p] I := ⟨V σ, hVectorFieldMatrix σ hσH⟩
        have hFfix : mVσ * czeroMatrixGaloisHom σ mF = mF := Subtype.ext (hfix σ hσ.2 hχ')
        have hvfix' : mVσ * czeroMatrixGaloisHom σ mv = mv := by
          apply Subtype.ext; funext i j'
          exact congrFun hρv i
        have hAf : czeroMatrixGaloisHom σ mA = mA := by
          have : mF * czeroMatrixGaloisHom σ mA = mF * mA := by
            calc mF * czeroMatrixGaloisHom σ mA
                = (mVσ * czeroMatrixGaloisHom σ mF) * czeroMatrixGaloisHom σ mA := by
                  rw [hFfix]
              _ = mVσ * czeroMatrixGaloisHom σ mv := by
                  rw [mul_assoc, ← map_mul, ← hvA]
              _ = mF * mA := by rw [hvfix', hvA]
          have h2 := congrArg (fun X => mF' * X) this
          simpa only [hcancel] using h2
        exact congrFun (congrFun (congrArg Subtype.val hAf) k) j
      · have hset : {σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1} = S := by
          ext σ; simp only [Set.mem_ofPred_eq, inertiaCyclotomicCharVal_ne_one_iff, hS]
        rw [hset]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tB
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        rw [iota_chi]
        exact hkey σ hσ.1 k j
    have hmZ0 : mZ = 0 := Subtype.ext (funext fun k => funext fun j => hZ0 k j)
    have hwG : mw = mG * mF' * mv := by
      have : mw - mG * mA = 0 := by
        have h := congrArg (fun X => mF * X) hmZ0
        simp only [hmZ, ← mul_assoc, hinv1, one_mul, mul_zero] at h
        exact h
      rw [mul_assoc, ← hmA]
      exact sub_eq_zero.mp this
    funext i
    have := congrFun (congrFun (congrArg Subtype.val hwG) i) i0
    exact this
  · classical
    intro v hv ε hε
    let mv : nullColMatrix ℂ_[p] I := ⟨equalColumnsMatrix₂ v, isMat_col hv⟩
    set mA : nullColMatrix ℂ_[p] I := mF' * mv with hmA
    have hvA : mv = mF * mA := by rw [hmA, ← mul_assoc, hinv1, one_mul]
    set a : I → ℂ_[p] := fun k => mA.1 k i0 with ha
    have ha0 : Tendsto a cofinite (𝓝 0) := mA.2.2 i0
    set CF := ‖mF‖ with hCF
    have hCF0 : 0 ≤ CF := norm_nonneg _
    set δ := ε / (2 * (CF + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hSf : {k | ¬ ‖a k‖ < δ}.Finite := by
      simpa only [dist_zero_right] using eventually_cofinite.1 (Metric.tendsto_nhds.1 ha0 δ hδ0)
    set s := hSf.toFinset with hs
    let e : Fin s.card ≃ {x // x ∈ s} := s.equivFin.symm
    refine ⟨s.card, fun l => a (e l), fun l => fun i => F i (e l), fun l => ⟨hF.2 (e l), ?_⟩, ?_⟩
    · refine ⟨fun i => G i (e l), hG.2 (e l), H'', hH''o, hle, ?_, ?_⟩
      · intro σ hσ h1; funext i; exact congrFun (congrFun (hfix σ hσ h1) i) (e l)
      · refine squeeze_zero' (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => norm_nonneg _)
          ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        have hσH : σ ∈ H := hle hσ.1
        let mVσ : nullColMatrix ℂ_[p] I := ⟨V σ, hVectorFieldMatrix σ hσH⟩
        let mW : nullColMatrix ℂ_[p] I := mVσ * czeroMatrixGaloisHom σ mF
        let X : nullColMatrix ℂ_[p] I := nullColScalarMatrix (cyclotomicCharCp p σ - 1)⁻¹ * (mW - mF) - mG
        have hXv : X.1 = fun i k => (cyclotomicCharCp p σ - 1)⁻¹ *
            (tsumMatrixMul (V σ) (fun i k => σ • F i k) i k - F i k) - G i k := by
          funext i k
          show (nullColScalarMatrix (cyclotomicCharCp p σ - 1)⁻¹ * (mW - mF) - mG).1 i k = _
          rw [nullColMatrix_val_sub, Pi.sub_apply, Pi.sub_apply, scal_mul_val, nullColMatrix_val_sub,
            Pi.sub_apply, Pi.sub_apply]
          rfl
        have : matrixSupNorm (fun i k => (cyclotomicCharCp p σ - 1)⁻¹ *
            (tsumMatrixMul (V σ) (fun i k => σ • F i k) i k - F i k) - G i k) = ‖X‖ := by
          rw [nullColMatrix_norm_eq, hXv]
        rw [this]
        refine vnorm_le (fun i => ?_)
        have h := nullColMatrix_norm_entry_le X i (e l)
        rw [hXv] at h
        exact h
    ·
      have hterm : ∀ i, v i - ∑ l, (fun l => a (e l)) l • (fun l => fun i => F i (e l)) l i =
          ∑' k, F i k * (a k - if k ∈ s then a k else 0) := by
        intro i
        have hv_i : v i = ∑' k, F i k * a k := by
          have := congrFun (congrFun (congrArg Subtype.val hvA) i) i0
          exact this
        have hsum1 : Summable (fun k => F i k * a k) := by
          refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
          obtain ⟨C, hC0, hC⟩ := isNullColMatrix_exists_bound hF
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have ha0' := ha0
          rw [tendsto_zero_iff_norm_tendsto_zero] at ha0'
          have := ha0'.const_mul C
          rw [mul_zero] at this
          refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) this
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC i k) (norm_nonneg _)
        have hfin : ∑' k, F i k * (if k ∈ s then a k else 0) = ∑ k ∈ s, a k * F i k := by
          rw [tsum_eq_sum (s := s) (fun k hk => by simp [hk])]
          refine Finset.sum_congr rfl (fun k hk => by simp [hk, mul_comm])
        have hsum2 : Summable (fun k => F i k * (if k ∈ s then a k else 0)) :=
          summable_of_ne_finset_zero (s := s) (fun k hk => by simp [hk])
        have hsl : ∑ l, (fun l => a (e l)) l • (fun l => fun i => F i (e l)) l i =
            ∑ k ∈ s, a k * F i k := by
          simp only [smul_eq_mul]
          rw [← Finset.sum_coe_sort s (fun k => a k * F i k)]
          exact Equiv.sum_comp e (fun x : {x // x ∈ s} => a x * F i x)
        rw [hsl, hv_i, ← hfin, ← hsum1.tsum_sub hsum2]
        exact tsum_congr (fun k => by ring)
      have hfun : (v - ∑ l, (fun l => a (e l)) l • (fun l => fun i => F i (e l)) l) =
          fun i => ∑' k, F i k * (a k - if k ∈ s then a k else 0) := by
        funext i; rw [Pi.sub_apply, Finset.sum_apply]; exact hterm i
      rw [hfun]
      have hbd : ∀ i, ‖∑' k, F i k * (a k - if k ∈ s then a k else 0)‖ ≤ CF * δ := by
        intro i
        refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun k => ?_)
        rw [norm_mul]
        refine mul_le_mul (nullColMatrix_norm_entry_le mF i k) ?_ (norm_nonneg _) hCF0
        by_cases hk : k ∈ s
        · simp [hk]; exact hδ0.le
        · simp only [hk, if_false, sub_zero]
          have : ¬ ¬ ‖a k‖ < δ := by simpa [hs] using hk
          exact (not_not.mp this).le
      refine lt_of_le_of_lt (vnorm_le hbd) ?_
      have hlt : CF * δ < ε := by
        rw [hδ]
        have h2 : 0 < 2 * (CF + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ h2]
        nlinarith
      exact hlt

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
