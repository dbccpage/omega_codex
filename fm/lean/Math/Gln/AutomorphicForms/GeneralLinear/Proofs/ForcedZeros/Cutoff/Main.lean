import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.Cutoff.WhittakerFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RayPlaceCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization GeneralLinearForms.Proofs₂.LocalCutoffOperators

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → WhittakerRays.St_cut → ForcedZeros.CutoffAtRayPlace := by
  intro hlc hb hC hpsi hm h1 h2 hrt hsp hcut k _ _ _ n l v α S a D t η M₁ Mv Mb φ h2n hl1 hln hv hD hMb htv hP
  obtain ⟨hPS, _, _⟩ := hlc k v
  have hc := hC k n
  have hn0 : 0 < n := by omega
  have Mt := hm (v.adicCompletion k) n
  obtain ⟨J, iJ, c, y, hyOn, ⟨M₀', hM₀'Md, hLev0⟩, hmean⟩ := mean12 hb hC hpsi hm h1 h2 v h2n D hD Mv φ hP.mem.1.1 hP.lev.2
  obtain ⟨hIn0, hLc0, hSm0⟩ := Top_keep hc (hrt k n) hsp Finset.univ c y v (fun j _ => hyOn j) η S hv a M₁ φ hP.mem hP.lev.1 hP.sm
  set φ₀ : AdelicBoundedContinuous k n := Top Finset.univ c y φ with hφ₀
  set M₀ : (Ad k)ˣ := M₀' * Mb with hM₀
  have hM₀Md : IsModulus₂ {v} M₀ := L_c69.isModulus_mul hM₀'Md hMb
  have hLevφ₀ : Lev {v} M₀ φ₀ := ZerosFromWhittaker.lev_mono' hLev0 (ForcedZeros_Lib_g2.nmul_le_left _ _ hMb.2.1)
  have hM₀b : ‖pv v M₀.val‖ ≤ ‖pv v Mb.val‖ := ForcedZeros_Lib_g2.nmul_le_right _ _ hM₀'Md.2.1 v
  obtain ⟨μ, M, Uad, hMMd, hμ, hUad, hdec, hact⟩ := hcut k n 1 {v} M₀ 1 l one_ne_zero hl1 hln (Finset.singleton_nonempty v) (by rw [Finset.coe_singleton]; exact hM₀Md)
  rw [Finset.coe_singleton] at hMMd
  simp only [Finset.coe_singleton] at hUad hdec hact
  obtain ⟨hIn1, hLc1, hSm1⟩ := Top_keep hc (hrt k n) hsp μ.support (fun y => μ y) id v (fun y hy => (hμ y hy).1) η S hv a M₁ φ₀ hIn0 hLc0 hSm0
  set φ₁ : AdelicBoundedContinuous k n := Top μ.support (fun y => μ y) id φ₀ with hφ₁
  set Λ : G k n → ℂ := co 1 0 φ₀ with hΛ
  have hφ₁f : (φ₁ : G k n → ℂ) = act μ φ₀ := funext fun g => Top_app _ _ _ _ _
  have hW₁ : ∀ g, co 1 0 φ₁ g = act μ Λ g := fun g => Top_co h1 _ _ _ _ _ _
  have hLevΛ : Lev {v} M₀ Λ := PairIntegralUnequalRank.co_lev h1 1 0 hLevφ₀
  have hTy : IsPartialWhittakerType 1 {v} 0 Λ := fun y' g hy' _ =>
    (h2 k n 1 φ₀ hIn0.1.1 0).2.1 y' g (((hm (Ad k) n).z0 y').2.2.1.1 (((hm (Ad k) n).z0 y').2.1.2 hy'))
  have hlam := fun b hb1 y' hy' => whittakerCoeff_mul_mirabolic_one hb hC hm h2 v α φ φ₀ hIn0.1.1 hP.ray hmean b hb1 hn0 y' hy'
  let U : Set (GL (Fin n) (v.adicCompletion k)) := {η' | (finitePlaceEmbedding v η' : G k n) ∈ Uad}
  have hcm : ∀ (g : GL (Fin n) (v.adicCompletion k)) (y' : G k n), gv v y' = 1 → y' * finitePlaceEmbedding v g = finitePlaceEmbedding v g * y' := fun g y' hy' =>
    (GlobalIntegralFactorization.comm_v hC v g y' hy').symm
  have hyes : ∀ g b, ∀ η' ∈ U, IsUnipotentFromRow l g → IsUnipotentFromRow 1 b → g = b * η' → ∀ y', gv v y' = 1 → co 1 0 φ₁ (y' * finitePlaceEmbedding v g) = Λ (y' * finitePlaceEmbedding v b) := by
    intro g b η' hη' hg hb1 hgb y' hy'
    rw [hW₁, hcm g y' hy', hcm b y' hy']
    exact (((hact Λ hLevΛ).2 (finitePlaceEmbedding v g) y' (on_jFin hc v g) (mirabolic_localEmbedding (hb k) hc v l g hg) (fun u hu => by
      rw [Finset.mem_singleton] at hu; subst hu; exact hy')).2 hTy).1 (finitePlaceEmbedding v b) (finitePlaceEmbedding v η') hη' (mirabolic_localEmbedding (hb k) hc v 1 b hb1) (by rw [hgb, map_mul])
  have hno : ∀ g, IsUnipotentFromRow l g → (∀ b, ∀ η' ∈ U, IsUnipotentFromRow 1 b → g ≠ b * η') → ∀ y', gv v y' = 1 → co 1 0 φ₁ (y' * finitePlaceEmbedding v g) = 0 := by
    intro g hg hnd y' hy'
    rw [hW₁, hcm g y' hy']
    refine (((hact Λ hLevΛ).2 (finitePlaceEmbedding v g) y' (on_jFin hc v g) (mirabolic_localEmbedding (hb k) hc v l g hg) (fun u hu => by
      rw [Finset.mem_singleton] at hu; subst hu; exact hy')).2 hTy).2 fun bA ηA hηA hbA hgA => ?_
    have hηOn : IsTrivialOffPlaces {v} ηA := ⟨Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (hUad ηA hηA).1)), fun u hu => (hUad ηA hηA).2.1 u (by simpa using hu)⟩
    refine hnd (gv v bA) (gv v ηA) (by show (finitePlaceEmbedding v (gv v ηA) : G k n) ∈ Uad; rw [← on_eq hc hηOn]; exact hηA) (mirabolic_localComponent hm v 1 bA hbA) ?_
    have := congrArg (gv v) hgA
    rwa [(hc.jF v g).2.1, map_mul] at this
  obtain ⟨b₁A, η₁A, hη₁A, hb₁Q, hb₁N, h1be⟩ := hdec 1 (L_c69.near_one _ le_rfl _) ((hm (Ad k) n).qs l).1
  have hη₁On : IsTrivialOffPlaces {v} η₁A := ⟨Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (hUad η₁A hη₁A).1)), fun u hu => (hUad η₁A hη₁A).2.1 u (by simpa using hu)⟩
  set b₁ := gv v b₁A with hb₁
  set η₁ := gv v η₁A with hη₁
  have hη₁U : η₁ ∈ U := by show (finitePlaceEmbedding v (gv v η₁A) : G k n) ∈ Uad; rw [← on_eq hc hη₁On]; exact hη₁A
  have hb₁Q' : IsUnipotentFromRow 1 b₁ := mirabolic_localComponent hm v 1 b₁A hb₁Q
  have hb₁K : InPrincipalCongruenceSubgroup₂ v M₀ b₁ := hb₁N.2.2 v
  have hbe : b₁ * η₁ = 1 := by
    have := congrArg (gv v) h1be
    rw [map_one, map_mul] at this; exact this.symm
  have hb₁u : ∀ i : Fin n, i.val = 0 → ‖b₁.val i i‖ = 1 := fun i hi => by
    have a1 := ((hc.ko v b₁).1 hb₁K.1 i i).1
    have a2 : ‖(b₁⁻¹).val i i‖ ≤ 1 := ((hc.ko v b₁).1 hb₁K.1 i i).2
    have a3 : (b₁⁻¹).val i i * b₁.val i i = 1 := by rw [← e00 _ b₁ hb₁Q' i hi, inv_mul_cancel, Units.val_one, one_apply_eq]
    have a4 : ‖(b₁⁻¹).val i i‖ * ‖b₁.val i i‖ = 1 := by rw [← norm_mul, a3, norm_one]
    nlinarith [norm_nonneg (b₁.val i i), norm_nonneg ((b₁⁻¹).val i i)]
  have hsupint : ‖sup 0 b₁‖ ≤ 1 := by
    unfold sup
    refine norm_sum_le_ultrametric₂ _ _ 1 zero_le_one fun a' _ => norm_sum_le_ultrametric₂ _ _ 1 zero_le_one fun c' _ => ?_
    split_ifs
    · exact ((hc.ko v b₁).1 hb₁K.1 a' c').1
    · simp
  have hW₁Λ : ∀ y', gv v y' = 1 → co 1 0 φ₁ y' = Λ y' := fun y' hy' => by
    have e1 := hyes 1 b₁ η₁ hη₁U (Mt.qs l).1 hb₁Q' hbe.symm y' hy'
    rw [map_one, mul_one] at e1
    rw [e1]
    show co 1 0 φ₀ (y' * finitePlaceEmbedding v b₁) = co 1 0 φ₀ y'
    rw [(hlam b₁ hb₁Q' y' hy').2 0 fun i hi => (((hb k).nrm v _).2.1 0).2 (by rw [hb₁u i hi]; simp),
      ZerosFromWhittaker.psi_int (hb k) hD v _ hsupint, pow_zero, one_mul, one_mul]
  have htv' : gv v (dg t : G k n) = 1 := TestFunctionSupport.localComponent_diagonalGL_eq_one hm v t htv
  have hΛ0 : ∀ y', gv v y' = 1 → Λ y' = co 1 0 φ y' := fun y' hy' => by
    have := (hmean y' hy' 1).1 (by simp)
    rwa [partialScalar_one_one, map_one, mul_one] at this
  have hw0 : co 1 0 φ₁ (dg t) ≠ 0 := by rw [hW₁Λ _ htv', hΛ0 _ htv']; exact hP.w0
  let ϑ : GL (Fin n) (v.adicCompletion k) → ℂ := fun g => co 1 0 φ₁ (dg t * finitePlaceEmbedding v g) / co 1 0 φ₁ (dg t)
  have hzero : ∀ g, (∀ y', gv v y' = 1 → co 1 0 φ₁ (y' * finitePlaceEmbedding v g) = 0) → ϑ g = 0 := fun g h => by
    show co 1 0 φ₁ (dg t * finitePlaceEmbedding v g) / _ = 0
    rw [h _ htv', zero_div]
  have hval : ∀ g (z : ℂ), (∀ y', gv v y' = 1 → co 1 0 φ₁ (y' * finitePlaceEmbedding v g) = z * co 1 0 φ₁ y') → ϑ g = z := fun g z h => by
    show co 1 0 φ₁ (dg t * finitePlaceEmbedding v g) / _ = z
    rw [h _ htv', mul_div_assoc, div_self hw0, mul_one]
  have norms_le_uniformBound : ∀ g b, ∀ η' ∈ U, IsUnipotentFromRow l g → IsUnipotentFromRow 1 b → g = b * η' → (∀ i : Fin n, i.val = 0 → 1 < Valued.v (b.val i i)) →
      ∀ y', gv v y' = 1 → co 1 0 φ₁ (y' * finitePlaceEmbedding v g) = 0 := fun g b η' hη' hg hb1 hgb hv1 y' hy' => by
    rw [hyes g b η' hη' hg hb1 hgb y' hy']; exact (hlam b hb1 y' hy').1 hv1
  have hint : ∀ g b, ∀ η' ∈ U, IsUnipotentFromRow l g → IsUnipotentFromRow 1 b → g = b * η' → ∀ j : ℕ, (∀ i : Fin n, i.val = 0 → Valued.v (b.val i i) = WithZero.exp (-(j : ℤ))) →
      ∀ y', gv v y' = 1 → co 1 0 φ₁ (y' * finitePlaceEmbedding v g) = psi (ev v (sup 0 b)) * (α / √(q v) ^ (n - 1)) ^ j * co 1 0 φ₁ y' := fun g b η' hη' hg hb1 hgb j hj y' hy' => by
    rw [hyes g b η' hη' hg hb1 hgb y' hy', hW₁Λ y' hy']
    exact (hlam b hb1 y' hy').2 j hj
  refine ⟨M * Mb, ϑ, φ₁, ⟨U, fun η' hη' => congruenceSubgroup_mono₂ ((KM_iff_near_jFin hc v M₀ η').2 (hUad _ hη')) hM₀b, ⟨b₁, η₁, hη₁U, hb₁Q', congruenceSubgroup_mono₂ hb₁K hM₀b, hbe⟩, fun g hg =>
      ⟨fun hnd => hzero g (hno g hg hnd), fun b η' hη' hb1 hgb => ⟨fun hv1 => hzero g (norms_le_uniformBound g b η' hη' hg hb1 hgb hv1), fun j hj => hval g _ (hint g b η' hη' hg hb1 hgb j hj)⟩⟩⟩,
    L_c69.isModulus_mul hMMd hMb, ForcedZeros_Lib_g2.nmul_le_right _ _ hMMd.2.1 v, hIn1, hSm1, hLc1, ?_, hw0, fun g y' hg hy' => ?_⟩
  · refine ZerosFromWhittaker.lev_mono' ?_ (ForcedZeros_Lib_g2.nmul_le_left _ _ hMb.2.1)
    rw [hφ₁f]; exact (hact φ₀ hLevφ₀).1
  · by_cases hdc : ∃ b, ∃ η' ∈ U, IsUnipotentFromRow 1 b ∧ g = b * η'
    · obtain ⟨b, η', hη', hb1, hgb⟩ := hdc
      have hne : b.val ⟨0, hn0⟩ ⟨0, hn0⟩ ≠ 0 := fun h0 => by
        have h3 : (b⁻¹).val ⟨0, hn0⟩ ⟨0, hn0⟩ * b.val ⟨0, hn0⟩ ⟨0, hn0⟩ = 1 := by rw [← e00 _ b hb1 _ rfl, inv_mul_cancel, Units.val_one, one_apply_eq]
        rw [h0, mul_zero] at h3; exact zero_ne_one h3
      have hv0 : Valued.v (b.val ⟨0, hn0⟩ ⟨0, hn0⟩) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
      have hex := WithZero.exp_log hv0
      by_cases hpos : 0 < WithZero.log (Valued.v (b.val ⟨0, hn0⟩ ⟨0, hn0⟩))
      · have hv1 : ∀ i : Fin n, i.val = 0 → 1 < Valued.v (b.val i i) := fun i hi => by
          have : i = ⟨0, hn0⟩ := Fin.ext hi
          rw [this, ← hex, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 hpos
        rw [norms_le_uniformBound g b η' hη' hg hb1 hgb hv1 y' hy', hzero g (norms_le_uniformBound g b η' hη' hg hb1 hgb hv1), zero_mul]
      · have hj : ∀ i : Fin n, i.val = 0 → Valued.v (b.val i i) = WithZero.exp (-(((-(WithZero.log (Valued.v (b.val ⟨0, hn0⟩ ⟨0, hn0⟩)))).toNat : ℕ) : ℤ)) := fun i hi => by
          have : i = ⟨0, hn0⟩ := Fin.ext hi
          rw [this, Int.toNat_of_nonneg (by omega), neg_neg, hex]
        rw [hint g b η' hη' hg hb1 hgb _ hj y' hy', hval g _ (hint g b η' hη' hg hb1 hgb _ hj)]
    · have hnd : ∀ b, ∀ η' ∈ U, IsUnipotentFromRow 1 b → g ≠ b * η' := fun b η' hη' hb1 hgb => hdc ⟨b, η', hη', hb1, hgb⟩
      rw [hno g hg hnd y' hy', hzero g (hno g hg hnd), zero_mul]

end GeneralLinearForms.Proofs₂.RayPlaceCutoff
