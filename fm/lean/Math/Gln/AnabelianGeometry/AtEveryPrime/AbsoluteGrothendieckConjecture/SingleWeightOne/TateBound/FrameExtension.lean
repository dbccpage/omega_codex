import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.FrameExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.ScalarDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.Continuity

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Claim Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tateBound_frameExtension_atEveryPrime (hp3 : 2 ≤ p) (I : Type) [Nonempty I] (H H' : Subgroup (baseGaloisGroup p))
    (V : baseGaloisGroup p → I → I → ℂ_[p]) (g0 : baseGaloisGroup p) (l d : ℕ) (b : Fin d → ℂ_[p])
    (F0 : I → I → ℂ_[p]) (X Y : (Fin d × I) → (Fin d × I) → ℂ_[p]) [Nonempty (Fin d × I)]
    (hH : IsOpen (H : Set (baseGaloisGroup p))) (hV : isIntegralContinuousCocycle p H V)
    (hH'o : IsOpen (H' : Set (baseGaloisGroup p))) (hH'H : H' ≤ H) (hg0 : g0 ∈ H') (hl : 3 ≤ l)
    (hchi : ‖cyclotomicCharValue p g0 - 1‖ = (p : ℝ) ^ (-(l : ℤ)))
    (hF0 : isNullColMatrix F0) (hF01 : ∀ i k, ‖F0 i k‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hX : isNullColMatrix X) (hXn : matrixSupNorm X ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)))
    (hY : isNullColMatrix Y) (hYn : matrixSupNorm (Y - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)))
    (hYK : ∀ j j', Y j j' ∈ cyclotomicLevelClosure p l)
    (hρ0 : ∀ j, semilinearMatrixAction p V g0 (decompletionFrameVec p b F0 X j) =
      fun i => ∑' j', Y j' j * decompletionFrameVec p b F0 X j' i)
    (hτ : ∀ τ ∈ H' ⊓ cyclotomicCharKer p, ∀ j,
      semilinearMatrixAction p V τ (decompletionFrameVec p b F0 X j) = decompletionFrameVec p b F0 X j) :
    ∃ (lam : ℂ_[p]) (lg : ℤ_[p] → ℤ_[p]) (Λ : nullColMatrix ℂ_[p] (Fin d × I)),
      lam ≠ 0 ∧ Continuous lg ∧ ‖(toCzeroMatrixRing Y hY) ^ p - 1‖ ≤ (p : ℝ)⁻¹ ∧
      (∀ σ : baseGaloisGroup p, inertiaCyclotomicChar p σ = 1 → lg (cyclotomicCharValue p σ) = 0) ∧
      (∀ σ ∈ levelSubgroupOf H' (l + 1), ∀ j i, semilinearMatrixAction p V σ (decompletionFrameVec p b F0 X j) i =
        ∑' j', (matrixPadicPow p ((toCzeroMatrixRing Y hY) ^ p) (lg (cyclotomicCharValue p σ))).1 j' j *
          decompletionFrameVec p b F0 X j' i) ∧
      Tendsto (fun a : ℤ_[p] => ‖nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ *
        (matrixPadicPow p ((toCzeroMatrixRing Y hY) ^ p) a - 1) - Λ‖) (𝓝[≠] 0) (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in 𝓝[{σ | σ ∈ levelSubgroupOf H' (l + 1) ∧ inertiaCyclotomicChar p σ ≠ 1}] 1, ∀ j i,
        ‖(cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ (decompletionFrameVec p b F0 X j) i -
            decompletionFrameVec p b F0 X j i) -
          ∑' j', (nullColScalarMatrix lam⁻¹ * Λ).1 j' j * decompletionFrameVec p b F0 X j' i‖ ≤ ε := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set g : (Fin d × I) → I → ℂ_[p] := decompletionFrameVec p b F0 X with hgdef
  have hX1 : ∀ j j', ‖X j j'‖ ≤ 1 := fun j j' =>
    (norm_entry_le_matrixSupNorm hX j j').trans (hXn.trans
      (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num)))
  obtain ⟨hgb, hgc⟩ := frame_bd hF0 hF01 hb hX hX1
  set mY := toCzeroMatrixRing Y hY with hmYdef
  have hmY : ‖mY - 1‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := hYn
  set Y1 := mY ^ p with hY1def
  have hY1 : ‖Y1 - 1‖ ≤ (p : ℝ)⁻¹ := nullColMatrix_norm_pow_prime_sub_one_le mY hmY
  have hY1' : ‖Y1 - 1‖ < 1 := lt_of_le_of_lt hY1 (inv_lt_one_of_one_lt₀ hp1)
  have hl1 : 1 ≤ l := by omega
  have hchi1 : ‖cyclotomicCharValue p g0 - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ := hchi.trans_le (AbsoluteGrothendieck.Q2.prime_zpow_neg_le_inv_prime_sq (by omega))
  set g1 := g0 ^ p with hyp410
  set u := cyclotomicCharValue p g1 with hudef
  have hu_eq : u = (cyclotomicCharValue p g0) ^ p := by
    show ((inertiaCyclotomicChar p (g0 ^ p) : ℤ_[p]ˣ) : ℤ_[p]) = ((inertiaCyclotomicChar p g0 : ℤ_[p]ˣ) : ℤ_[p]) ^ p
    rw [map_pow, Units.val_pow_eq_pow_val]
  have hu : ‖u - 1‖ = (p : ℝ) ^ (-((l + 1 : ℕ) : ℤ)) := by
    have h := AbsoluteGrothendieck.Q2.lifting_the_exponent_norm_pow_prime_pow_sub_one₂ (cyclotomicCharValue p g0) hchi1 1
    rw [pow_one, pow_one, PadicInt.norm_p] at h
    rw [hu_eq, h, hchi]
    push_cast
    rw [neg_add, zpow_add₀ hp0.ne', zpow_neg_one, mul_comm]
  obtain ⟨hLn, hLadd, hLnorm, lg, hlgc, hlg1, hlg2⟩ := padicIntPowLogProps_holds_atEveryPrime hp3 u (l + 1) (by omega) hu
  obtain ⟨hPn, hPadd, hPc, -, Λ, hΛ, hΛt⟩ := matrixPadicPowProps_holds (Fin d × I) Y1 hY1
  obtain ⟨lam, hlam, hlamt⟩ := exists_padicPow_diff_quotient_limit_atEveryPrime hp3 u (l + 1) (by omega) hu
  set H'' := levelSubgroupOf H' (l + 1) with hH''def
  have hH''o : IsOpen (H'' : Set (baseGaloisGroup p)) := levelSubgroupOf_open hH'o (l + 1)
  have hH''H' : H'' ≤ H' := fun σ hσ => (levelSubgroupOf_mem.mp hσ).1
  have hH''H : ∀ σ ∈ H'', σ ∈ H := fun σ hσ => hH'H (hH''H' hσ)
  have hlev : ∀ σ ∈ H'', ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-((l + 1 : ℕ) : ℤ)) :=
    fun σ hσ => (levelSubgroupOf_mem.mp hσ).2
  have hlevl : ∀ σ ∈ H'', ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)) := fun σ hσ =>
    (hlev σ hσ).trans (zpow_le_zpow_right₀ hp1.le (by push_cast; omega))
  set a : baseGaloisGroup p → ℤ_[p] := fun σ => lg (cyclotomicCharValue p σ) with hadef
  set E : baseGaloisGroup p → nullColMatrix ℂ_[p] (Fin d × I) := fun σ => matrixPadicPow p Y1 (a σ) with hEdef
  have ha_spow : ∀ σ ∈ H'', padicIntBinomialPow p u (a σ) = cyclotomicCharValue p σ := fun σ hσ =>
    hlg1 _ (hlev σ hσ)
  have hspow0 : padicIntBinomialPow p u 0 = 1 := by have := hLn 0; simpa using this
  have hspow1 : padicIntBinomialPow p u 1 = u := by have := hLn 1; simpa using this
  have ha1 : a g1 = 1 := by
    show lg u = 1
    have := hlg2 1; rw [hspow1] at this; exact this
  have hchi_one : ∀ σ : baseGaloisGroup p, inertiaCyclotomicChar p σ = 1 → cyclotomicCharValue p σ = 1 := fun σ h => by
    show ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1
    rw [h, Units.val_one]
  have ha0 : ∀ σ : baseGaloisGroup p, inertiaCyclotomicChar p σ = 1 → a σ = 0 := fun σ h => by
    show lg (cyclotomicCharValue p σ) = 0
    rw [hchi_one σ h]
    have := hlg2 0; rwa [hspow0] at this
  have hmpow0 : matrixPadicPow p Y1 0 = 1 := by have := hPn 0; simpa using this
  have hmpow1 : matrixPadicPow p Y1 1 = Y1 := by have := hPn 1; simpa using this
  have hactY : ∀ σ : baseGaloisGroup p, ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)) →
      czeroMatrixGaloisHom σ Y1 = Y1 := by
    intro σ hσ
    have hm : czeroMatrixGaloisHom σ mY = mY := Subtype.ext (funext fun i => funext fun j => by
      rw [czeroMatrixGaloisHom_val]; exact hYK i j σ hσ)
    rw [hY1def, map_pow, hm]
  have hactE : ∀ σ : baseGaloisGroup p, ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)) →
      ∀ τ, czeroMatrixGaloisHom σ (E τ) = E τ :=
    fun σ hσ τ => czeroMatrixGaloisHom_matrixPadicPow_of_fixed Y1 hY1' σ (hactY σ hσ) (a τ)
  set S : Set (baseGaloisGroup p) := {σ | σ ∈ H'' ∧ ∀ j i,
    semilinearMatrixAction p V σ (g j) i = ∑' j', (E σ).1 j' j * g j' i} with hSdef
  have hSH : S ⊆ (H'' : Set (baseGaloisGroup p)) := fun σ h => h.1
  have hH''cl : IsClosed (H'' : Set (baseGaloisGroup p)) := Subgroup.isClosed_of_isOpen H'' hH''o
  have hSclosed : IsClosed S := by
    have hEc : Continuous E := hPc.comp (hlgc.comp inertiaCyclotomicChar_cont)
    have hrep : S = (H'' : Set (baseGaloisGroup p)) ∩ ⋂ j, ⋂ i, ((H'' : Set (baseGaloisGroup p)) ∩
        (fun σ => semilinearMatrixAction p V σ (g j) i - frameCombinationAddHom g hgb j i (E σ)) ⁻¹' {0}) := by
      ext σ
      simp only [hSdef, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, sub_eq_zero, frameCombinationAddHom_apply, SetLike.mem_coe]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun j i => ⟨h1, h2 j i⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun j i => (h2 j i).2⟩
    rw [hrep]
    refine hH''cl.inter (isClosed_iInter fun j => isClosed_iInter fun i => ?_)
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hH''cl isClosed_singleton
    refine ContinuousOn.sub ?_ ((frameCombinationAddHom_cont g hgb j i).comp hEc).continuousOn
    exact (rho_contOn hV (hgb j) (hgc j) i).mono (fun σ hσ => hH''H σ hσ)
  have hSmul : ∀ σ ∈ S, ∀ τ ∈ S, σ * τ ∈ S := by
    rintro σ ⟨hσ, hσS⟩ τ ⟨hτ, hτS⟩
    refine ⟨H''.mul_mem hσ hτ, fun j i => ?_⟩
    have hσH := hH''H σ hσ
    have hτH := hH''H τ hτ
    have hτf : semilinearMatrixAction p V τ (g j) = fun i => ∑' j', (E τ).1 j' j * g j' i := funext (hτS j)
    have hfixE : ∀ j', σ • (E τ).1 j' j = (E τ).1 j' j := fun j' => by
      have := congrFun (congrFun (congrArg Subtype.val (hactE σ (hlevl σ hσ) τ)) j') j
      rw [czeroMatrixGaloisHom_val] at this
      exact this
    have haστ : a (σ * τ) = a σ + a τ := by
      show lg (cyclotomicCharValue p (σ * τ)) = lg (cyclotomicCharValue p σ) + lg (cyclotomicCharValue p τ)
      rw [cyclotomicCharValue_mul, ← ha_spow σ hσ, ← ha_spow τ hτ, ← hLadd, hlg2, hlg2, hlg2]
    have hEστ : E (σ * τ) = E σ * E τ := by
      show matrixPadicPow p Y1 (a (σ * τ)) = matrixPadicPow p Y1 (a σ) * matrixPadicPow p Y1 (a τ)
      rw [haστ, hPadd]
    rw [semilinearMatrixAction_mul hV hσH hτH (hgc j), hτf,
      semilinearMatrixAction_tsum_mul hV hσH hgb hgc (isNullColMatrix_tendsto_column (E τ).2 j)]
    simp only [hfixE]
    calc ∑' j', (E τ).1 j' j * semilinearMatrixAction p V σ (g j') i
        = ∑' j', (E τ).1 j' j * ∑' j'', (E σ).1 j'' j' * g j'' i :=
          tsum_congr (fun j' => by rw [hσS j' i])
      _ = ∑' j'', (∑' j', (E σ).1 j'' j' * (E τ).1 j' j) * g j'' i :=
          tsum_mul_tsum_mul_eq_tsum_tsum_mul hgb (E σ).2 (isNullColMatrix_tendsto_column (E τ).2 j) i
      _ = ∑' j'', (E (σ * τ)).1 j'' j * g j'' i :=
          tsum_congr (fun j'' => by rw [hEστ, nullColMatrix_val_mul]; rfl)
  have hSker : ∀ σ ∈ H'', inertiaCyclotomicChar p σ = 1 → σ ∈ S := by
    intro σ hσ h1
    refine ⟨hσ, fun j i => ?_⟩
    have hσHH : σ ∈ H' ⊓ cyclotomicCharKer p :=
      Subgroup.mem_inf.mpr ⟨hH''H' hσ, by simp [cyclotomicCharKer, MonoidHom.mem_ker, h1]⟩
    rw [hτ σ hσHH j]
    show g j i = ∑' j', (matrixPadicPow p Y1 (a σ)).1 j' j * g j' i
    rw [ha0 σ h1, hmpow0, nullColMatrix_val_one, tsum_infiniteIdentityMatrix_mul]
  have hg1H'' : g1 ∈ H'' := levelSubgroupOf_mem.mpr ⟨pow_mem hg0 p, by
    show ‖u - 1‖ ≤ _
    rw [hu]⟩
  have hg1S : g1 ∈ S := by
    refine ⟨hg1H'', fun j i => ?_⟩
    have h := semilinearMatrixAction_pow_frame hV (hH'H hg0) hchi hgb hgc hY hYK hρ0 p (Fact.out : p.Prime).one_le j
    rw [h]
    show ∑' j', ((toCzeroMatrixRing Y hY ^ p).1 j' j) * g j' i =
      ∑' j', (matrixPadicPow p Y1 (a g1)).1 j' j * g j' i
    rw [ha1, hmpow1]
  have hupinv : (p : ℝ) ^ (-((l + 1 : ℕ) : ℤ)) ≤ (p : ℝ)⁻¹ := by
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ hp1.le (by push_cast; omega)
  have hall : ∀ σ ∈ H'', σ ∈ S := by
    intro σ hσ
    refine dense_closed_atEveryPrime hp3 hSclosed hSH hSmul hSker hg1S ?_ σ hσ ?_
    · show ‖u - 1‖ ≤ _
      rw [hu]; exact AbsoluteGrothendieck.Q2.prime_zpow_neg_le_inv_prime_sq (by omega)
    · show _ ≤ ‖u - 1‖
      rw [hu]; exact hlev σ hσ
  set Θm : nullColMatrix ℂ_[p] (Fin d × I) := nullColScalarMatrix lam⁻¹ * Λ with hΘm
  have hun0 : ‖u - 1‖ ≠ 0 := by rw [hu]; positivity
  have hlam0 : lam ≠ 0 := by
    intro h; rw [h, norm_zero] at hlam; exact hun0 hlam.symm
  have hpl : ((p : ℝ) ^ (-((l + 1 : ℕ) : ℤ)))⁻¹ = (p : ℝ) ^ ((l : ℝ) + 1) := by
    rw [zpow_neg, inv_inv, ← Real.rpow_intCast]; push_cast; ring_nf
  have hlaminv : ‖lam⁻¹‖ = (p : ℝ) ^ ((l : ℝ) + 1) := by
    rw [norm_inv, hlam, hu, hpl]
  refine ⟨lam, lg, Λ, hlam0, hlgc, hY1, fun σ h => ha0 σ h, fun σ hσ j i => (hall σ hσ).2 j i, hΛt, ?_⟩
  · intro ε hε
    set q : ℤ_[p] → ℂ_[p] := fun x => (((x : ℚ_[p]) : ℂ_[p]))⁻¹ *
      ((((padicIntBinomialPow p u x : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - 1) with hq
    set m : ℤ_[p] → nullColMatrix ℂ_[p] (Fin d × I) := fun x =>
      nullColScalarMatrix (((((padicIntBinomialPow p u x : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - 1))⁻¹ *
        (matrixPadicPow p Y1 x - 1) - Θm with hm
    have hcoe0 : ∀ x : ℤ_[p], x ≠ 0 → (((x : ℚ_[p]) : ℂ_[p])) ≠ 0 := by
      intro x hx h0
      have := norm_padicInt_coe_padicComplex₂ x
      rw [h0, norm_zero] at this
      exact hx (norm_eq_zero.mp this.symm)
    have hsub1 : ∀ x : ℤ_[p], ((((padicIntBinomialPow p u x : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - 1) =
        (((padicIntBinomialPow p u x - 1 : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
      intro x; push_cast; rfl
    have hqn : ∀ x : ℤ_[p], x ≠ 0 → ‖q x‖ = ‖u - 1‖ := by
      intro x hx
      rw [hq]
      simp only
      rw [norm_mul, norm_inv, hsub1, norm_padicInt_coe_padicComplex₂, norm_padicInt_coe_padicComplex₂, hLnorm]
      have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      field_simp
    have hqa : ∀ x : ℤ_[p], x ≠ 0 → ((((padicIntBinomialPow p u x : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - 1) =
        (((x : ℚ_[p]) : ℂ_[p])) * q x := by
      intro x hx
      rw [hq]; simp only
      rw [← mul_assoc, mul_inv_cancel₀ (hcoe0 x hx), one_mul]
    have hmT : Tendsto (fun x => ‖m x‖) (𝓝[≠] 0) (𝓝 0) := by
      have hqt : Tendsto q (𝓝[≠] 0) (𝓝 lam) := tendsto_iff_norm_sub_tendsto_zero.mpr hlamt
      have hqinv : Tendsto (fun x => (q x)⁻¹) (𝓝[≠] 0) (𝓝 lam⁻¹) := hqt.inv₀ hlam0
      have h1 : Tendsto (fun x => ‖(q x)⁻¹ - lam⁻¹‖ * ‖Λ‖) (𝓝[≠] 0) (𝓝 0) := by
        have := (tendsto_iff_norm_sub_tendsto_zero.mp hqinv).mul_const ‖Λ‖
        rwa [zero_mul] at this
      have h2 : Tendsto (fun x : ℤ_[p] => (p : ℝ) ^ ((l : ℝ) + 1) *
          ‖nullColScalarMatrix (((x : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y1 x - 1) - Λ‖) (𝓝[≠] 0) (𝓝 0) := by
        have := hΛt.const_mul ((p : ℝ) ^ ((l : ℝ) + 1))
        rwa [mul_zero] at this
      have h3 := h2.add h1
      rw [add_zero] at h3
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≠ 0 := hx
      have hid : m x = nullColScalarMatrix (q x)⁻¹ * (nullColScalarMatrix (((x : ℚ_[p]) : ℂ_[p]))⁻¹ *
          (matrixPadicPow p Y1 x - 1) - Λ) + nullColScalarMatrix ((q x)⁻¹ - lam⁻¹) * Λ := by
        rw [hm]; simp only
        rw [hqa x hx', mul_inv_rev, nullColScalarMatrix_mul, hΘm, nullColScalarMatrix_sub]
        noncomm_ring
      rw [hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_nullColScalarMatrix_le _).trans (le_of_eq ?_)
        rw [norm_inv, hqn x hx', hu, hpl]
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_nullColScalarMatrix_le _)
          (norm_nonneg _))
    have hA : Tendsto a (𝓝[{σ | σ ∈ H'' ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous a := hlgc.comp inertiaCyclotomicChar_cont
        have h1 : a 1 = 0 := ha0 1 (map_one _)
        have := hc.tendsto 1
        rw [h1] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        show a σ ≠ 0
        intro h0
        apply hσ.2
        have := ha_spow σ hσ.1
        rw [h0, hspow0] at this
        exact Units.val_eq_one.mp this.symm
    have hev := (hmT.comp hA).eventually (ge_mem_nhds hε)
    filter_upwards [hev, self_mem_nhdsWithin] with σ hmσ hσ
    intro j i
    have hρ := (hall σ hσ.1).2 j i
    have hchiC : cyclotomicCharCp p σ = (((padicIntBinomialPow p u (a σ) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
      rw [ha_spow σ hσ.1]; rfl
    rw [hρ, hchiC]
    have e1 : ∑' j', (E σ).1 j' j * g j' i = frameCombinationAddHom g hgb j i (E σ) := rfl
    have e2 : g j i = frameCombinationAddHom g hgb j i 1 := by
      rw [frameCombinationAddHom_apply, nullColMatrix_val_one, tsum_infiniteIdentityMatrix_mul]
    have e3 : ∑' j', Θm.1 j' j * g j' i = frameCombinationAddHom g hgb j i Θm := rfl
    have key : frameCombinationAddHom g hgb j i (m (a σ)) =
        ((((padicIntBinomialPow p u (a σ) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - 1)⁻¹ *
          (frameCombinationAddHom g hgb j i (E σ) - frameCombinationAddHom g hgb j i 1) - frameCombinationAddHom g hgb j i Θm := by
      rw [hm]; simp only
      rw [map_sub, frameCombinationAddHom_scal, map_sub]
    rw [e1, e2, e3, ← key]
    exact (frameCombinationAddHom_le g hgb j i _).trans hmσ

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
