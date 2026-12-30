import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.ConjugationCommutes

namespace AbsoluteGrothendieck.SecondMomentModules.T1
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem conjugationEndomorphism_mul_eq (N : Subgroup F) (hN : N.Normal) (a b : F)
    (ca cb cba : Module.End ℚ_[p] (ContinuousPadicHoms p N)) (ha : IsConjugationEndomorphism p N a ca) (hb : IsConjugationEndomorphism p N b cb)
    (hba : IsConjugationEndomorphism p N (b * a) cba) : ca * cb = cba := by
  refine LinearMap.ext fun lam => Subtype.ext (funext fun z => ?_)
  rw [Module.End.mul_apply, ha (cb lam) z ⟨a * z * a⁻¹, hN.conj_mem _ z.2 a⟩ rfl,
    hb lam ⟨a * z * a⁻¹, hN.conj_mem _ z.2 a⟩
      ⟨b * (a * z * a⁻¹) * b⁻¹, hN.conj_mem _ (hN.conj_mem _ z.2 a) b⟩ rfl,
    hba lam z ⟨b * a * z * (b * a)⁻¹, hN.conj_mem _ z.2 (b * a)⟩ rfl]
  exact congrArg _ (Subtype.ext (by simp only; group))

theorem conjugationEndomorphism_eq_of_inv_mul_mem (N : Subgroup F) (hN : N.Normal) (c' : F → Module.End ℚ_[p] (ContinuousPadicHoms p N))
    (hc' : ∀ x, IsConjugationEndomorphism p N x (c' x)) (x x' : F) (hx : x⁻¹ * x' ∈ N) : c' x = c' x' := by
  have h1 := conjugationEndomorphism_mul_eq p N hN (x⁻¹ * x') x _ _ (c' x') (hc' _) (hc' x)
    (by rw [mul_inv_cancel_left]; exact hc' x')
  rw [eq_one_of_isConjugationEndomorphism_of_mem p N _ hx _ (hc' _), one_mul] at h1
  exact h1

end Group

theorem trace_eq_trace_of_mem_range_of_intertwine {V V' : Type} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup V']
    [Module ℚ_[p] V'] [FiniteDimensional ℚ_[p] V] [FiniteDimensional ℚ_[p] V']
    (R : V →ₗ[ℚ_[p]] V') (hR : Function.Injective R) (X : Module.End ℚ_[p] V')
    (Y : Module.End ℚ_[p] V) (hX : ∀ v, X v ∈ LinearMap.range R)
    (hXY : ∀ v, X (R v) = R (Y v)) :
    LinearMap.trace ℚ_[p] V' X = LinearMap.trace ℚ_[p] V Y := by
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

theorem padicHomsRestrict_injective (hres : restrictInjectiveOntoInvariants p) {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (N N' : Subgroup F) (h : N' ≤ N) (hN : IsOpen (N : Set F)) (hN' : IsOpen (N' : Set F))
    (hnorm : N'.Normal) : Function.Injective (padicHomsRestrict p h) := by
  intro a b hab
  have h0 := (hres F N N' h hN hN' hnorm).1 (a - b) (fun x => by
    have := congrArg (fun μ : ContinuousPadicHoms p N' => (μ : N' → ℚ_[p]) x) hab
    simp only [padicHomsRestrict_apply] at this
    simp [this])
  exact sub_eq_zero.1 h0

theorem traceCosetSumFormula_of_restrict (hD1j : WeightEndomorphismLevelIndependent p) (hHQ1 : PadicHomsFiniteDimensional p) (hres : restrictInjectiveOntoInvariants p)
    (hcomm : weightCommutesConjAndRestrict p) : traceCosetSumFormula p := by
  classical
  intro F _ _ _ _ _ _ φ E m hCA N N' hN hN' hnorm h d hd j j' W W' D c D' c' hK hD hc hK' hD' hc'
  obtain ⟨⟨hφ, -, hE, hPro, -⟩, hAb⟩ := id hCA
  obtain ⟨j0, hT0⟩ := hPro N' hN' hnorm
  have hKJ : Kills p φ E N (j + j' + j0) W := by
    rw [add_assoc]
    exact kills_level_add p φ hφ E hE N j W hK (j' + j0)
  have hKJ' : Kills p φ E N' (j + j' + j0) W' := by
    rw [show j + j' + j0 = j' + (j + j0) by omega]
    exact kills_level_add p φ hφ E hE N' j' W' hK' (j + j0)
  have hTJ : Triv (φ ^ p ^ (j + j' + j0) : MulAut F) N' := by
    rw [show j + j' + j0 = j0 + (j + j') by omega]
    exact triv_pow_prime_pow_add p φ N' j0 (j + j') hT0
  have hDJ := hD1j F φ E hCA N hN j (j + j' + j0) W W D hK hKJ hD
  have hDJ' := hD1j F φ E hCA N' hN' j' (j + j' + j0) W' W' D' hK' hKJ' hD'
  obtain ⟨hc1, hc2⟩ := hcomm F φ E hCA N N' h hN hN' hnorm _ W W' D D' hKJ hKJ' hTJ hDJ hDJ'
  have : FiniteDimensional ℚ_[p] (ContinuousPadicHoms p N') := hHQ1 F N' hN' (hAb N' hN')
  have : FiniteDimensional ℚ_[p] (ContinuousPadicHoms p N) := hHQ1 F N hN (hAb N hN)
  have : Finite (N ⧸ N'.subgroupOf N) := finite_quotient_subgroupOf_of_isOpen₂ N N' hN hN'
  let _ : Fintype (N ⧸ N'.subgroupOf N) := Fintype.ofFinite _
  have : (N'.subgroupOf N).Normal := hnorm.subgroupOf N
  have hdN : ∀ z ∈ N, d * z * d⁻¹ ∈ N := fun z hz => (Subgroup.mem_normalizer_iff.mp hd z).mp hz
  have hRinj := padicHomsRestrict_injective p hres N N' h hN hN' hnorm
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
    conjugationEndomorphism_eq_of_inv_mul_mem p N' hnorm c' hc' _ _ (hfout x)
  rw [← hrange, finsum_mem_range hf, finsum_eq_sum_of_fintype]
  simp only [hterm]
  rw [← map_sum (LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N')), ← Finset.mul_sum]
  set A : Module.End ℚ_[p] (ContinuousPadicHoms p N') := D' * (D' - (m : ℚ_[p]) • 1) with hA
  set B : Module.End ℚ_[p] (ContinuousPadicHoms p N') := ∑ x : N ⧸ N'.subgroupOf N, c' (d * ((Quotient.out x : N) : F)) with hB
  have hRD : ∀ μ, D' (padicHomsRestrict p h μ) = padicHomsRestrict p h (D μ) := fun μ =>
    Subtype.ext (funext (hc2 μ (padicHomsRestrict p h μ) (fun _ => rfl)))
  have hAR : ∀ μ, A (padicHomsRestrict p h μ) = padicHomsRestrict p h ((D * (D - (m : ℚ_[p]) • 1)) μ) := by
    intro μ
    simp only [hA, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, hRD, map_sub, map_smul]
  have hcomA : ∀ n, Commute A (c' n) := fun n => by
    have h1 : Commute D' (c' n) := hc1 n (c' n) (hc' n)
    exact h1.mul_left (h1.sub_left ((Commute.one_left _).smul_left _))
  have hBinv : ∀ n ∈ N, c' n * B = B := by
    intro n hn
    rw [hB, Finset.mul_sum]
    have hcomp : ∀ x : N ⧸ N'.subgroupOf N, c' n * c' (d * ((Quotient.out x : N) : F)) =
        c' (d * ((Quotient.out (x * (QuotientGroup.mk (⟨n, hn⟩ : N) : N ⧸ N'.subgroupOf N)) : N) : F)) := by
      intro x
      rw [conjugationEndomorphism_mul_eq p N' hnorm n (d * ((Quotient.out x : N) : F)) (c' n) (c' _)
        (c' (d * ((Quotient.out x : N) : F) * n)) (hc' n) (hc' _) (hc' _)]
      apply conjugationEndomorphism_eq_of_inv_mul_mem p N' hnorm c' hc'
      have e1 : (QuotientGroup.mk (Quotient.out x * (⟨n, hn⟩ : N)) : N ⧸ N'.subgroupOf N) =
          Quotient.out (x * (QuotientGroup.mk (⟨n, hn⟩ : N) : N ⧸ N'.subgroupOf N)) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
      have e2 := QuotientGroup.eq.1 e1
      rw [Subgroup.mem_subgroupOf] at e2
      simpa [mul_assoc] using e2
    rw [Finset.sum_congr rfl fun x _ => hcomp x]
    exact Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk (⟨n, hn⟩ : N) : N ⧸ N'.subgroupOf N)) _ _ (fun _ => rfl)
  have hX : ∀ μ, (A * B) μ ∈ LinearMap.range (padicHomsRestrict p h) := by
    intro μ
    obtain ⟨lam, hlam⟩ := (hres F N N' h hN hN' hnorm).2 ((A * B) μ) (by
      intro n hn x y hxy
      rw [← hc' n ((A * B) μ) x y hxy]
      have key : c' n * (A * B) = A * B := by
        rw [← mul_assoc, ← (hcomA n).eq, mul_assoc, hBinv n hn]
      have := congrArg (fun T : Module.End ℚ_[p] (ContinuousPadicHoms p N') => ((T μ : ContinuousPadicHoms p N') : N' → ℚ_[p]) x) key
      simp only [Module.End.mul_apply] at this
      exact this)
    exact ⟨lam, Subtype.ext (funext hlam)⟩
  have hcard : (Fintype.card (N ⧸ N'.subgroupOf N) : ℚ_[p]) = (N'.relIndex N : ℚ_[p]) := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  have hBR : ∀ lam : ContinuousPadicHoms p N, B (padicHomsRestrict p h lam) =
      (Fintype.card (N ⧸ N'.subgroupOf N) : ℚ_[p]) • padicHomsRestrict p h (c lam) := by
    intro lam
    have h1 : ∀ x : N ⧸ N'.subgroupOf N,
        c' (d * ((Quotient.out x : N) : F)) (padicHomsRestrict p h lam) = padicHomsRestrict p h (c lam) := by
      intro x
      apply Subtype.ext
      funext z
      have ha : d * ((Quotient.out x : N) : F) * d⁻¹ ∈ N := hdN _ (Quotient.out x).2
      rw [hc' _ (padicHomsRestrict p h lam) z ⟨d * ((Quotient.out x : N) : F) * z *
        (d * ((Quotient.out x : N) : F))⁻¹, hnorm.conj_mem _ z.2 _⟩ rfl]
      rw [padicHomsRestrict_apply, padicHomsRestrict_apply,
        hc lam (Subgroup.inclusion h z) ⟨d * z * d⁻¹, hdN _ (h z.2)⟩ rfl]
      rw [show Subgroup.inclusion h ⟨d * ((Quotient.out x : N) : F) * z *
          (d * ((Quotient.out x : N) : F))⁻¹, hnorm.conj_mem _ z.2 _⟩ =
          (⟨_, ha⟩ : N) * ⟨d * z * d⁻¹, hdN _ (h z.2)⟩ * (⟨_, ha⟩ : N)⁻¹ from
        Subtype.ext (by simp only [Subgroup.coe_inclusion, Subgroup.coe_mul, Subgroup.coe_inv]; group)]
      rw [continuousPadicHoms_map_mul, continuousPadicHoms_map_mul, continuousPadicHoms_apply_inv]
      ring
    rw [hB, LinearMap.sum_apply, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hXY : ∀ lam, (A * B) (padicHomsRestrict p h lam) = padicHomsRestrict p h
      (((N'.relIndex N : ℚ_[p]) • (D * (D - (m : ℚ_[p]) • 1) * c)) lam) := by
    intro lam
    rw [Module.End.mul_apply, hBR, map_smul, hAR, LinearMap.smul_apply, Module.End.mul_apply,
      map_smul, hcard]
    rfl
  rw [trace_eq_trace_of_mem_range_of_intertwine p (padicHomsRestrict p h) hRinj (A * B) _ hX hXY, map_smul, smul_eq_mul]

end
end AbsoluteGrothendieck.SecondMomentModules.T1
