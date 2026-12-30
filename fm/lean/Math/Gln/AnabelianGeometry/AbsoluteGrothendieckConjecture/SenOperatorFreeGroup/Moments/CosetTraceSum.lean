import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Moments.Restriction

namespace AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def restrictContinuousHoms {N N' : Subgroup F} (h : N' ≤ N) : ContinuousPadicComplexHoms p N →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p N' where
  toFun lam := ⟨fun x => (lam : N → ℂ_[p]) (Subgroup.inclusion h x),
    mem_continuousPadicComplexHoms p _ ((continuousPadicComplexHoms_continuous p N lam).comp
      (show Continuous (Subgroup.inclusion h) from continuous_induced_rng.2 continuous_subtype_val))
    (fun x y => by
      show (lam : N → ℂ_[p]) (Subgroup.inclusion h (x * y)) = _
      rw [map_mul]
      exact continuousPadicComplexHoms_map_mul p N lam _ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictContinuousHoms_apply {N N' : Subgroup F} (h : N' ≤ N) (lam : ContinuousPadicComplexHoms p N) (x : N') :
    ((restrictContinuousHoms p h lam : ContinuousPadicComplexHoms p N') : N' → ℂ_[p]) x =
      (lam : N → ℂ_[p]) (Subgroup.inclusion h x) := rfl

theorem conjPullback_eq_one_of_mem (N : Subgroup F) (d : F) (hdN : d ∈ N) (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hc : CSpecC p N d c) : c = 1 := by
  refine LinearMap.ext fun lam => Subtype.ext (funext fun x => ?_)
  rw [Module.End.one_apply]
  have hm : d * x * d⁻¹ ∈ N := N.mul_mem (N.mul_mem hdN x.2) (N.inv_mem hdN)
  rw [hc lam x ⟨_, hm⟩ rfl]
  have : (⟨d * x * d⁻¹, hm⟩ : N) = ⟨d, hdN⟩ * x * (⟨d, hdN⟩ : N)⁻¹ := rfl
  rw [this, continuousPadicComplexHoms_map_mul, continuousPadicComplexHoms_map_mul, continuousPadicComplexHoms_map_inv]
  ring

theorem conjPullback_mul_conjPullback (N : Subgroup F) (hN : N.Normal) (a b : F)
    (ca cb cba : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (ha : CSpecC p N a ca) (hb : CSpecC p N b cb)
    (hba : CSpecC p N (b * a) cba) : ca * cb = cba := by
  refine LinearMap.ext fun lam => Subtype.ext (funext fun z => ?_)
  rw [Module.End.mul_apply, ha (cb lam) z ⟨a * z * a⁻¹, hN.conj_mem _ z.2 a⟩ rfl,
    hb lam ⟨a * z * a⁻¹, hN.conj_mem _ z.2 a⟩
      ⟨b * (a * z * a⁻¹) * b⁻¹, hN.conj_mem _ (hN.conj_mem _ z.2 a) b⟩ rfl,
    hba lam z ⟨b * a * z * (b * a)⁻¹, hN.conj_mem _ z.2 (b * a)⟩ rfl]
  exact congrArg _ (Subtype.ext (by simp only; group))

theorem conjPullback_eq_of_inv_mul_mem (N : Subgroup F) (hN : N.Normal) (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hc' : ∀ x, CSpecC p N x (c' x)) (x x' : F) (hx : x⁻¹ * x' ∈ N) : c' x = c' x' := by
  have h1 := conjPullback_mul_conjPullback p N hN (x⁻¹ * x') x _ _ (c' x') (hc' _) (hc' x)
    (by rw [mul_inv_cancel_left]; exact hc' x')
  rw [conjPullback_eq_one_of_mem p N _ hx _ (hc' _), one_mul] at h1
  exact h1

end Group

theorem trace_eq_trace_of_mem_range_of_intertwines {V V' : Type} [AddCommGroup V] [Module ℂ_[p] V] [AddCommGroup V']
    [Module ℂ_[p] V'] [FiniteDimensional ℂ_[p] V] [FiniteDimensional ℂ_[p] V']
    (R : V →ₗ[ℂ_[p]] V') (hR : Function.Injective R) (X : Module.End ℂ_[p] V')
    (Y : Module.End ℂ_[p] V) (hX : ∀ v, X v ∈ LinearMap.range R)
    (hXY : ∀ v, X (R v) = R (Y v)) :
    LinearMap.trace ℂ_[p] V' X = LinearMap.trace ℂ_[p] V Y := by
  rw [← LinearMap.trace_restrict_eq_of_forall_mem (LinearMap.range R) X hX,
    ← LinearMap.trace_conj' Y (LinearEquiv.ofInjective R hR)]
  congr 1
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  obtain ⟨v, rfl⟩ : ∃ v, LinearEquiv.ofInjective R hR v = y :=
    ⟨(LinearEquiv.ofInjective R hR).symm y, (LinearEquiv.ofInjective R hR).apply_symm_apply y⟩
  rw [LinearMap.coe_restrict_apply, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.ofInjective_apply, LinearEquiv.ofInjective_apply, hXY]

theorem restrictContinuousHoms_injective {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F]
    (N N' : Subgroup F) (h : N' ≤ N) (hN : IsOpen (N : Set F)) (hN' : IsOpen (N' : Set F))
    (hnorm : N'.Normal) : Function.Injective (restrictContinuousHoms p h) := by
  intro a b hab
  have h0 := (exists_extension_of_conj_invariant p N N' h hN hN' hnorm).1 (a - b) (fun x => by
    have := congrArg (fun μ : ContinuousPadicComplexHoms p N' => (μ : N' → ℂ_[p]) x) hab
    simp only [restrictContinuousHoms_apply] at this
    simp [this])
  exact sub_eq_zero.1 h0

theorem sum_trace_cosets_eq_relIndex_mul_trace {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (N N' : Subgroup F) (hN : IsOpen (N : Set F)) (hN' : IsOpen (N' : Set F)) (hn : N.Normal)
    (hnorm : N'.Normal) (h : N' ≤ N) [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N)]
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N')] (d : F) (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hc : CSpecC p N d c) (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p N')) (hc' : ∀ x, CSpecC p N' x (c' x))
    (A : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N')) (A0 : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hAR : ∀ μ, A (restrictContinuousHoms p h μ) = restrictContinuousHoms p h (A0 μ)) (hcomA : ∀ n, Commute A (c' n)) :
    ∑ᶠ q ∈ {q : F ⧸ N' | d⁻¹ * Quotient.out q ∈ N},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N') (A * c' (Quotient.out q)) =
      (N'.relIndex N : ℂ_[p]) * LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (A0 * c) := by
  classical
  have hd : d ∈ Subgroup.normalizer (N : Set F) := Subgroup.mem_normalizer_iff.2 fun x =>
    ⟨fun hx => hn.conj_mem x hx d, fun hx => by simpa [mul_assoc] using hn.conj_mem _ hx d⁻¹⟩
  have : Finite (N ⧸ N'.subgroupOf N) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ N N' hN hN'
  let _ : Fintype (N ⧸ N'.subgroupOf N) := Fintype.ofFinite _
  have : (N'.subgroupOf N).Normal := hnorm.subgroupOf N
  have hdN : ∀ z ∈ N, d * z * d⁻¹ ∈ N := fun z hz => (Subgroup.mem_normalizer_iff.mp hd z).mp hz
  have hRinj := restrictContinuousHoms_injective p N N' h hN hN' hnorm
  obtain ⟨f, hfdef⟩ : ∃ f : N ⧸ N'.subgroupOf N → F ⧸ N',
      ∀ x, f x = ((d * ((Quotient.out x : N) : F) : F) : F ⧸ N') := ⟨_, fun _ => rfl⟩
  have hf : Function.Injective f := by
    intro x1 x2 hx
    rw [hfdef, hfdef] at hx
    have h1 := QuotientGroup.eq.1 hx
    rw [← QuotientGroup.out_eq' x1, ← QuotientGroup.out_eq' x2]
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using h1
  have hfout : ∀ x, (Quotient.out (f x))⁻¹ * (d * ((Quotient.out x : N) : F)) ∈ N' := fun x =>
    QuotientGroup.eq.1 ((QuotientGroup.out_eq' (f x)).trans (hfdef x))
  have hrange : Set.range f = {q : F ⧸ N' | d⁻¹ * Quotient.out q ∈ N} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      show d⁻¹ * Quotient.out (f x) ∈ N
      have : d⁻¹ * Quotient.out (f x) = ((Quotient.out x : N) : F) *
          ((Quotient.out (f x))⁻¹ * (d * ((Quotient.out x : N) : F)))⁻¹ := by group
      rw [this]
      exact N.mul_mem (Quotient.out x).2 (N.inv_mem (h (hfout x)))
    · intro hq
      refine ⟨QuotientGroup.mk (⟨d⁻¹ * Quotient.out q, hq⟩ : N), ?_⟩
      rw [hfdef]
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.2
      have hk2 := QuotientGroup.eq.1 (QuotientGroup.out_eq'
        (QuotientGroup.mk (⟨d⁻¹ * Quotient.out q, hq⟩ : N) : N ⧸ N'.subgroupOf N))
      rw [Subgroup.mem_subgroupOf] at hk2
      simpa [mul_assoc] using hk2
  have hterm : ∀ x, c' (Quotient.out (f x)) = c' (d * ((Quotient.out x : N) : F)) := fun x =>
    conjPullback_eq_of_inv_mul_mem p N' hnorm c' hc' _ _ (hfout x)
  rw [← hrange, finsum_mem_range hf, finsum_eq_sum_of_fintype]
  simp only [hterm]
  rw [← map_sum (LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N')), ← Finset.mul_sum]
  set B : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N') := ∑ x : N ⧸ N'.subgroupOf N, c' (d * ((Quotient.out x : N) : F)) with hB
  have hBinv : ∀ n ∈ N, c' n * B = B := by
    intro n hn
    rw [hB, Finset.mul_sum]
    have hcomp : ∀ x : N ⧸ N'.subgroupOf N, c' n * c' (d * ((Quotient.out x : N) : F)) =
        c' (d * ((Quotient.out (x * (QuotientGroup.mk (⟨n, hn⟩ : N) : N ⧸ N'.subgroupOf N)) : N) : F)) := by
      intro x
      rw [conjPullback_mul_conjPullback p N' hnorm n (d * ((Quotient.out x : N) : F)) (c' n) (c' _)
        (c' (d * ((Quotient.out x : N) : F) * n)) (hc' n) (hc' _) (hc' _)]
      apply conjPullback_eq_of_inv_mul_mem p N' hnorm c' hc'
      have e1 : (QuotientGroup.mk (Quotient.out x * (⟨n, hn⟩ : N)) : N ⧸ N'.subgroupOf N) =
          Quotient.out (x * (QuotientGroup.mk (⟨n, hn⟩ : N) : N ⧸ N'.subgroupOf N)) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
      have e2 := QuotientGroup.eq.1 e1
      rw [Subgroup.mem_subgroupOf] at e2
      simpa [mul_assoc] using e2
    rw [Finset.sum_congr rfl fun x _ => hcomp x]
    exact Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk (⟨n, hn⟩ : N) : N ⧸ N'.subgroupOf N)) _ _ (fun _ => rfl)
  have hX : ∀ μ, (A * B) μ ∈ LinearMap.range (restrictContinuousHoms p h) := by
    intro μ
    obtain ⟨lam, hlam⟩ := (exists_extension_of_conj_invariant p N N' h hN hN' hnorm).2 ((A * B) μ) (by
      intro n hn x y hxy
      rw [← hc' n ((A * B) μ) x y hxy]
      have key : c' n * (A * B) = A * B := by
        rw [← mul_assoc, ← (hcomA n).eq, mul_assoc, hBinv n hn]
      have := congrArg (fun T : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N') => ((T μ : ContinuousPadicComplexHoms p N') : N' → ℂ_[p]) x) key
      simp only [Module.End.mul_apply] at this
      exact this)
    exact ⟨lam, Subtype.ext (funext hlam)⟩
  have hcard : (Fintype.card (N ⧸ N'.subgroupOf N) : ℂ_[p]) = (N'.relIndex N : ℂ_[p]) := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  have hBR : ∀ lam : ContinuousPadicComplexHoms p N, B (restrictContinuousHoms p h lam) =
      (Fintype.card (N ⧸ N'.subgroupOf N) : ℂ_[p]) • restrictContinuousHoms p h (c lam) := by
    intro lam
    have h1 : ∀ x : N ⧸ N'.subgroupOf N,
        c' (d * ((Quotient.out x : N) : F)) (restrictContinuousHoms p h lam) = restrictContinuousHoms p h (c lam) := by
      intro x
      apply Subtype.ext
      funext z
      have ha : d * ((Quotient.out x : N) : F) * d⁻¹ ∈ N := hdN _ (Quotient.out x).2
      rw [hc' _ (restrictContinuousHoms p h lam) z ⟨d * ((Quotient.out x : N) : F) * z *
        (d * ((Quotient.out x : N) : F))⁻¹, hnorm.conj_mem _ z.2 _⟩ rfl]
      rw [restrictContinuousHoms_apply, restrictContinuousHoms_apply,
        hc lam (Subgroup.inclusion h z) ⟨d * z * d⁻¹, hdN _ (h z.2)⟩ rfl]
      rw [show Subgroup.inclusion h ⟨d * ((Quotient.out x : N) : F) * z *
          (d * ((Quotient.out x : N) : F))⁻¹, hnorm.conj_mem _ z.2 _⟩ =
          (⟨_, ha⟩ : N) * ⟨d * z * d⁻¹, hdN _ (h z.2)⟩ * (⟨_, ha⟩ : N)⁻¹ from
        Subtype.ext (by simp only [Subgroup.coe_inclusion, Subgroup.coe_mul, Subgroup.coe_inv]; group)]
      rw [continuousPadicComplexHoms_map_mul, continuousPadicComplexHoms_map_mul, continuousPadicComplexHoms_map_inv]
      ring
    rw [hB, LinearMap.sum_apply, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hXY : ∀ lam, (A * B) (restrictContinuousHoms p h lam) = restrictContinuousHoms p h
      (((N'.relIndex N : ℂ_[p]) • (A0 * c)) lam) := by
    intro lam
    rw [Module.End.mul_apply, hBR, map_smul, hAR, LinearMap.smul_apply, Module.End.mul_apply,
      map_smul, hcard]
  rw [trace_eq_trace_of_mem_range_of_intertwines p (restrictContinuousHoms p h) hRinj (A * B) _ hX hXY, map_smul, smul_eq_mul]

end
end AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments
