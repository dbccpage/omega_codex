import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.GaloisTransport.Integrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.GaloisTransport.HomTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.InertiaAction

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem distribution_indicator_comp_eq_inv_smul (hTH : SurfaceSenOperatorExists p) (hTr : senOperatorTransport p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hG : GalHypS p H0 F ρ) (j : ℕ)
    (Q : Dist p F) (hQ : IsMomentDistribution p ρ j Q) (τ : H0) (N : Subgroup F) (hNn : N.Normal)
    (hNo : IsOpen (N : Set F)) (d : F) (f f' : LocallyConstant F ℂ_[p])
    (hf : IsInd p f {x | d⁻¹ * x ∈ N}) (hf' : ∀ x, f' x = f (ρ τ x)) :
    Q f' = ((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • Q f := by
  classical
  have hc : ∀ σ : H0, Continuous (ρ σ) := fun σ =>
    hG.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  have hN'n : (preimageSubgroup ρ τ N).Normal := hNn.comap _
  have hN'o : IsOpen ((preimageSubgroup ρ τ N : Subgroup F) : Set F) := hNo.preimage (hc τ)
  obtain ⟨hfd, hTh, -, -, hcc⟩ := hTH H0 F ρ hG N hNn hNo
  obtain ⟨-, hTh', hThu', -, hcc'⟩ := hTH H0 F ρ hG _ hN'n hN'o
  have hf'ind : IsInd p f' {x | (ρ τ⁻¹ d)⁻¹ * x ∈ preimageSubgroup ρ τ N} := by
    intro x
    have key : (ρ τ⁻¹ d)⁻¹ * x ∈ preimageSubgroup ρ τ N ↔ d⁻¹ * ρ τ x ∈ N := by
      rw [mem_preimageSubgroup_iff₃, map_mul (ρ τ), map_inv (ρ τ), action_apply_inv_apply (ρ := ρ) τ]
    rw [hf' x]
    exact ⟨fun h => (hf _).1 (key.mp h), fun h => (hf _).2 (fun h' => h (key.mpr h'))⟩
  rw [hQ _ hN'n hN'o (ρ τ⁻¹ d) f' hf'ind, hQ N hNn hNo d f hf]
  unfold cosetMoment
  have hS : SenOp p ρ (preimageSubgroup ρ τ N) = conjugateEnd τ hc (SenOp p ρ N) :=
    hThu' _ _ (senOp_spec_of_exists₂ p hTh') (hTr ρ hc τ N _ (senOp_spec_of_exists₂ p hTh))
  have hC : ConjOp p (preimageSubgroup ρ τ N) (ρ τ⁻¹ d) = conjugateEnd τ hc (ConjOp p N d) :=
    (hcc' _).2.1 _ _ (conjOp_spec_of_exists₂ p (hcc' _).1)
      (conjPullback_conjugateEnd τ hc hNn d _ (conjOp_spec_of_exists₂ p (hcc d).1))
  rw [hS, hC, ← conjugateEnd_pow, ← conjugateEnd_mul₂]
  have hidx : (preimageSubgroup ρ τ N).index = N.index :=
    Subgroup.index_comap_of_surjective N (ρ τ).surjective
  haveI := hfd
  let S : ContinuousPadicComplexHoms p N →+ ContinuousPadicComplexHoms p (preimageSubgroup ρ τ N) :=
    { toFun := transportHom τ hc
      map_zero' := by
        have h := transportHom_smul₂ τ hc (0 : ℂ_[p]) (0 : ContinuousPadicComplexHoms p N)
        rwa [zero_smul, padicInertia_smul_zero, zero_smul] at h
      map_add' := transportHom_add₂ τ hc }
  let S' : ContinuousPadicComplexHoms p (preimageSubgroup ρ τ N) →+ ContinuousPadicComplexHoms p N :=
    { toFun := transportHomInv τ hc
      map_zero' := by
        have h := lkS'_smul τ hc (0 : ℂ_[p]) (0 : ContinuousPadicComplexHoms p (preimageSubgroup ρ τ N))
        rwa [zero_smul, padicInertia_smul_zero, zero_smul] at h
      map_add' := lkS'_add τ hc }
  obtain ⟨-, htr⟩ := trace_conj_semilinear_bijection
    (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    (fun a => inertia_inv_smul_smul _ a) (fun a => padicInertia_smul_inv_smul _ a) S S' (transportHom_transportHomInv₂ τ hc) (lkS'_S τ hc)
    (fun a v => transportHom_smul₂ τ hc a v) (SenOp p ρ N ^ j * ConjOp p N d)
    (conjugateEnd τ hc (SenOp p ρ N ^ j * ConjOp p N d)) (fun w => rfl)
  have hfixidx : ((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • ((N.index : ℂ_[p])⁻¹) = (N.index : ℂ_[p])⁻¹ := by
    have : ((N.index : ℂ_[p]))⁻¹ = algebraMap ℚ_[p] ℂ_[p] ((N.index : ℚ_[p])⁻¹) := by simp
    rw [this]
    exact padicAbsGalois_smul_algebraMap _ _
  rw [htr, hidx, padicInertia_smul_mul, hfixidx]
  rfl

theorem locallyConstant_sum_smul_apply₄ {F ι : Type} [TopologicalSpace F] [Fintype ι] (c : ι → ℂ_[p])
    (u : ι → LocallyConstant F ℂ_[p]) (x : F) : (∑ g, c g • u g) x = ∑ g, c g * u g x := by
  have := map_sum (LocallyConstant.evalₗ ℂ_[p] x) (fun g => c g • u g) Finset.univ
  simp only [LocallyConstant.evalₗ_apply, LocallyConstant.smul_apply, smul_eq_mul] at this
  exact this

theorem distribution_char_comp_eq_distribution_pow (hTH : SurfaceSenOperatorExists p) (hTr : senOperatorTransport p) (hcharTransformInt : SurfaceCharacterTransformIntegral p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type}
    [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hG : GalHypS p H0 F ρ) (j : ℕ)
    (Q : Dist p F) (hQ : IsMomentDistribution p ρ j Q) (τ : H0) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (n b : ℕ) (ψ ψ' : LocallyConstant F ℂ_[p]) (hψ : IsChr p V ψ)
    (hpow : ∀ x ∈ V, ψ x ^ p ^ n = 1) (hb1 : 1 ≤ b)
    (hdiv : (p : ℤ_[p]) ^ n ∣ cyclotomicCharPadicInt₃ p τ - (b : ℤ_[p])) (hψ' : ∀ x, ψ' x = ψ (ρ τ x)) :
    Q ψ' = Q (ψ ^ b) := by
  classical
  have hKo : IsOpen ((characterKernelSubgroup₂ p V ψ hψ : Subgroup F) : Set F) :=
    hV.inter (ψ.isLocallyConstant.isOpen_fiber 1)
  obtain ⟨hNo, hNn, hNK⟩ := normalCore_isOpen_normal_le (characterKernelSubgroup₂ p V ψ hψ) hKo
  set N := (characterKernelSubgroup₂ p V ψ hψ).normalCore with hNdef
  have hNV : N ≤ V := fun x hx => (hNK hx).1
  have hN1 : ∀ m ∈ N, ψ m = 1 := fun x hx => (hNK hx).2
  have hcont : Continuous (ρ τ) :=
    hG.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  obtain ⟨r, hmk⟩ : ∃ r : F ⧸ N → F, ∀ g, ((r g : F) : F ⧸ N) = g :=
    ⟨fun g => Quotient.out g, fun g => QuotientGroup.out_eq' g⟩
  have hNc : IsClopen (N : Set F) := ⟨Subgroup.isClosed_of_isOpen N hNo, hNo⟩
  have hS' : ∀ a : F, IsClopen {x | a⁻¹ * x ∈ N} := fun a =>
    hNc.preimage (continuous_const.mul continuous_id)
  have hS'' : ∀ a : F, IsClopen {x | a⁻¹ * ρ τ x ∈ N} := fun a =>
    hNc.preimage (continuous_const.mul hcont)
  let f : F → LocallyConstant F ℂ_[p] := fun a => LocallyConstant.charFn ℂ_[p] (hS' a)
  let f' : F → LocallyConstant F ℂ_[p] := fun a => LocallyConstant.charFn ℂ_[p] (hS'' a)
  have hfx : ∀ a x, f a x = if a⁻¹ * x ∈ N then 1 else 0 := by
    intro a x
    simp only [f, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hf'x : ∀ a x, f' a x = f a (ρ τ x) := by
    intro a x
    rw [hfx]
    simp only [f', LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hInd : ∀ a, IsInd p (f a) {x | a⁻¹ * x ∈ N} := by
    intro a x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hfx]; exact if_pos hx
    · rw [hfx]; exact if_neg hx
  have hdec : ∀ χ : LocallyConstant F ℂ_[p], IsChr p V χ → (∀ m ∈ N, χ m = 1) →
      χ = ∑ g, χ (r g) • f (r g) := by
    intro χ hχ hχ1
    ext x
    rw [locallyConstant_sum_smul_apply₄, Finset.sum_eq_single ((x : F ⧸ N))]
    · have hmem : (r (x : F ⧸ N))⁻¹ * x ∈ N := QuotientGroup.eq.mp (hmk _)
      rw [hfx, if_pos hmem, mul_one]
      exact character_eq_of_inv_mul_mem₂ p hχ hNV hχ1 hmem
    · intro g _ hg
      rw [hfx, if_neg, mul_zero]
      intro hmem
      exact hg ((hmk g).symm.trans (QuotientGroup.eq.mpr hmem))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpw : ∀ x, (ψ ^ b) x = ψ x ^ b := fun x => rfl
  have hb0 : b ≠ 0 := by omega
  have hchr : IsChr p V (ψ ^ b) := by
    refine ⟨fun x hx => ?_, ?_, fun x hx y hy => ?_⟩
    · rw [hpw, hψ.1 x hx, zero_pow hb0]
    · rw [hpw, hψ.2.1, one_pow]
    · rw [hpw, hpw, hpw, hψ.2.2 x hx y hy, mul_pow]
  have hchr1 : ∀ m ∈ N, (ψ ^ b) m = 1 := fun m hm => by rw [hpw, hN1 m hm, one_pow]
  have hroot : ∀ x, (τ : padicInertiaSubgroup p) • ψ x = ψ x ^ b := by
    intro x
    by_cases hx : x ∈ V
    · have h1 : inertiaCyclotomicCharVal p (1 : padicInertiaSubgroup p) = 1 := by
        show ((padicCyclotomicChar ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) = 1
        simp
      have h2 : (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p) - (b : ℤ_[p]) * inertiaCyclotomicCharVal p 1 := by
        rw [h1, mul_one]; exact hdiv
      have := smul_root_pow_eq_smul_of_cyclotomicChar_congr p (hpow x hx) 1 (τ : padicInertiaSubgroup p) h2
      have e1 : (τ : padicInertiaSubgroup p) • ψ x = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ψ x := rfl
      rw [e1, ← this]
      congr 1
      exact one_smul (padicAbsGaloisGroup p) (ψ x)
    · rw [hψ.1 x hx, zero_pow hb0]
      exact padicInertia_smul_zero _
  have hdec' : ψ' = ∑ g, ψ (r g) • f' (r g) := by
    ext x
    rw [locallyConstant_sum_smul_apply₄, hψ' x]
    have := congrArg (fun χ : LocallyConstant F ℂ_[p] => χ (ρ τ x)) (hdec ψ hψ hN1)
    simp only [locallyConstant_sum_smul_apply₄] at this
    rw [this]
    exact Finset.sum_congr rfl fun g _ => by rw [hf'x]
  have hQ' : Q ψ' = ((τ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • Q (ψ ^ b) := by
    rw [hdec', map_sum]
    conv_rhs => rw [hdec (ψ ^ b) hchr hchr1, map_sum]
    rw [padicInertia_smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      distribution_indicator_comp_eq_inv_smul p hTH hTr ρ hG j Q hQ τ N hNn hNo (r g) (f (r g)) (f' (r g)) (hInd _) (hf'x _),
      padicInertia_smul_mul, hpw, ← hroot, inertia_inv_smul_smul]
  obtain ⟨z, hz⟩ := hcharTransformInt H0 F ρ hG j Q hQ V hV (ψ ^ b) hchr
  haveI : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hVi : (V.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have hfix : Q (ψ ^ b) = algebraMap ℚ_[p] ℂ_[p] ((V.index : ℚ_[p])⁻¹ * (z : ℚ_[p])) := by
    rw [map_mul, map_inv₀, map_natCast, ← hz]
    field_simp
  rw [hQ', hfix]
  exact padicAbsGalois_smul_algebraMap _ _

theorem e_main_of (hTH : SurfaceSenOperatorExists p) (hTr : senOperatorTransport p) (hcharTransformInt : SurfaceCharacterTransformIntegral p) : SurfaceCyclotomicEquivariance p := by
  intro H0 F _ _ _ _ _ _ ρ hG j Q hQ σ V hV i n b ψ ψ' _ hψ hpow hb1 hnorm hψ'
  refine distribution_char_comp_eq_distribution_pow p hTH hTr hcharTransformInt ρ hG j Q hQ (σ ^ p ^ i) V hV n b ψ ψ' hψ hpow hb1 ?_ ?_
  · have hc : cyclotomicCharPadicInt₃ p (σ ^ p ^ i) = cyclotomicCharPadicInt₃ p σ ^ p ^ i := by
      simp only [cyclotomicCharPadicInt₃, SubgroupClass.coe_pow, map_pow, Units.val_pow_eq_pow_val]
    rw [hc]
    have := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp hnorm)
    exact dvd_sub_comm.mp this
  · intro x
    rw [hψ' x, map_pow]
end
end AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
