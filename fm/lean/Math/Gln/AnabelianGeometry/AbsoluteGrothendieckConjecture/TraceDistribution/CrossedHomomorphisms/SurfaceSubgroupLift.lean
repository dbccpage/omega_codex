import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.SurfaceTwistRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.AugmentationIdealSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.IteratedSemilinearLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LevelReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LiftConstant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.PowerOnClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.BinomialEstimate

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Aut
variable {F : Type} [Group F] [TopologicalSpace F]

theorem mulAut_pow_apply_eq_iterate (T : MulAut F) : ∀ (k : ℕ) (x : F), (T ^ k) x = (⇑T)^[k] x
  | 0, x => rfl
  | k + 1, x => by
    rw [pow_succ, MulAut.mul_apply, mulAut_pow_apply_eq_iterate T k, Function.iterate_succ_apply]

theorem continuous_mulAut_pow_forall (T : MulAut F) (hT : Continuous T) :
    ∀ k : ℕ, Continuous (T ^ k : MulAut F)
  | 0 => by
    have e : (⇑(T ^ 0) : F → F) = id := by funext x; rw [pow_zero, MulAut.one_apply]; rfl
    rw [e]; exact continuous_id
  | k + 1 => by
    have e : (⇑(T ^ (k + 1)) : F → F) = ⇑(T ^ k) ∘ ⇑T := by
      funext x; rw [pow_succ, MulAut.mul_apply]; rfl
    rw [e]; exact (continuous_mulAut_pow_forall T hT k).comp hT

theorem keeps_mulAut_pow_forall {T : MulAut F} {V : Subgroup F} (hK : Keeps T V) :
    ∀ k : ℕ, Keeps (T ^ k : MulAut F) V
  | 0 => fun x => by rw [pow_zero, MulAut.one_apply]
  | k + 1 => fun x => by rw [pow_succ, MulAut.mul_apply, keeps_mulAut_pow_forall hK k, hK x]

theorem groupRingTwist_refl_symm {h n : ℕ} (r : levelGroupRing p h n) :
    groupRingTwist₂ p (AddEquiv.refl (levelQuotientGroup₂ p h n)).symm r = r := by
  ext q
  rw [coeff_groupRingTwist]
  rfl

theorem exists_hom_dual_surfaceGenerators {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b)
    (j : Fin (g + g)) : ∃ l : F → ℤ_[p], IsHom p V l ∧
      ∀ k, l (surfaceGenerators a b k) = if k = j then 1 else 0 := by
  classical
  obtain ⟨l, hl, hle⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS)
    (Sum.elim (fun i => if Fin.castAdd g i = j then (1 : ℤ_[p]) else 0)
      (fun i => if Fin.natAdd g i = j then (1 : ℤ_[p]) else 0))
  refine ⟨l, hl, fun k => ?_⟩
  induction k using Fin.addCases with
  | left i =>
    have := hle (.inl i)
    simp only [Sum.elim_inl] at this
    simp only [surfaceGenerators, Fin.append_left]
    exact this
  | right i =>
    have := hle (.inr i)
    simp only [Sum.elim_inr] at this
    simp only [surfaceGenerators, Fin.append_right]
    exact this

end Aut

theorem modulePresentationSurfaceCase_of_liftPrimePowLinear (hUN : liftPrimePowLinearCongrOne p) (_hR1S : surfaceCoordsBijOnKer p) : modulePresentationSurfaceCase p := by
  intro F _ _ _ _ _ _ φ E m hCA V hV hH2
  classical
  obtain ⟨g, a, b, hS, hω⟩ := hH2
  obtain ⟨⟨h, π, hπ1, hπ2, hπ3⟩, -⟩ := hCA.2 V hV
  have hc : isAbelianizationCoords p V h π := ⟨hπ1, hπ2, hπ3⟩
  obtain ⟨c0, hK0, hN1, hAll⟩ := e_L0 p φ E hCA V hV hc
  obtain ⟨c', hc'⟩ := hUN h (g + g)
  have hT0V : ∀ x ∈ V, (φ ^ p ^ c0 : MulAut F) x ∈ V := fun x hx => (hK0 x).2 hx
  have hT0m : ∀ x ∈ V, ∀ y ∈ V, (φ ^ p ^ c0 : MulAut F) (x * y) =
      (φ ^ p ^ c0 : MulAut F) x * (φ ^ p ^ c0 : MulAut F) y := fun x _ y _ => map_mul _ x y
  have hautPowCont : Continuous (φ ^ p ^ c0 : MulAut F) := continuous_mulAut_pow_forall φ hCA.1.1 _
  have hT0c : ContinuousOn (φ ^ p ^ c0 : MulAut F) (V : Set F) := hautPowCont.continuousOn
  refine ⟨h, π, g + g, surfaceGenerators a b, hc, surfaceGenerators_mem, c0 + c', fun n => ?_⟩
  obtain ⟨A, hA, hA1, hAs⟩ := hAll n
  obtain ⟨A', hA', -, -⟩ := hAll (n * h + n)
  obtain ⟨U', y', hU', hy'⟩ := exists_rows_twist_surfaceRelatorRow p hc hS (φ ^ p ^ c0 : MulAut F) hT0V hT0m hT0c
    (n * h + n) A' hA' (s2_gen p hc hS (n * h + n))
  have haug := groupRingAug_liftConstant_congr p hc hS (φ ^ p ^ c0 : MulAut F) hT0V (n * h + n) A'
    (fun x hx => (hA' x hx).symm) U' hU' y' hy' (E ((p : ℤ_[p]) ^ c0 * m)) (hω c0 hK0)
  obtain ⟨U, y, hU, hy, hyy⟩ := s3_down p hc a b (φ ^ p ^ c0 : MulAut F) hT0V
    (Nat.le_add_left n (n * h)) A A' hA hA' U' hU' y' hy'
  have hE : PadicInt.toZModPow (n * h) (groupRingAug p y) =
      PadicInt.toZModPow (n * h) (E ((p : ℤ_[p]) ^ c0 * m)) := by
    rw [hyy, ← PadicInt.cast_toZModPow (n * h) (n * h + n) (Nat.le_add_right _ _), haug,
      PadicInt.cast_toZModPow (n * h) (n * h + n) (Nat.le_add_right _ _)]
  obtain ⟨l, hl⟩ := b_fix p A (surfaceRelatorRow p π n a b) (fun i => s2_aug_rho p n i)
    (s2_gen p hc hS n) U y hy _ hE
  let Up : Fin (g + g) → Fin (g + g) → levelGroupRing p h n := fun i j => U i j + l i * surfaceRelatorRow p π n a b j
  have hdotUp : ∀ i v, groupRingDot₂ p (Up i) v = groupRingDot₂ p (U i) v + l i * groupRingDot₂ p (surfaceRelatorRow p π n a b) v := by
    intro i v
    simp only [Up, groupRingDot₂, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hRows : ∀ c, isContinuousCrossedHom p V π n c → ∀ i, c ((φ ^ p ^ c0 : MulAut F) (surfaceGenerators a b i)) =
      groupRingDot₂ p (Up i) (crossedHomCoords p (surfaceGenerators a b) c) := by
    intro c hcr i
    rw [hdotUp, r1s_fwd p hc.1 hS n c hcr, mul_zero, add_zero, hU c hcr i]
  have hUp2 : ∀ i j, ∃ s t : levelGroupRing p h n, Up i j - (if i = j then 1 else 0) =
      (p : ℤ_[p]) • s + t ∧ groupRingAug p t = 0 := by
    intro i j
    obtain ⟨lj, hlj, hljv⟩ := exists_hom_dual_surfaceGenerators p hS j
    have h1 := s2_augU p (φ ^ p ^ c0 : MulAut F) n Up hRows hlj i
    simp only [hljv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1
    have hxi : surfaceGenerators a b i ∈ V := surfaceGenerators_mem i
    have hdiff : lj ((surfaceGenerators a b i)⁻¹ * (φ ^ p ^ c0 : MulAut F) (surfaceGenerators a b i)) =
        lj ((φ ^ p ^ c0 : MulAut F) (surfaceGenerators a b i)) - lj (surfaceGenerators a b i) := by
      rw [hlj.2 _ (V.inv_mem hxi) _ (hT0V _ hxi), lev_hom_inv p V lj hlj _ hxi]
      ring
    have hnorm := (hN1 _ hxi).2 lj hlj
    obtain ⟨s0, hs0⟩ := Ideal.mem_span_singleton.mp
      ((PadicInt.norm_le_pow_iff_mem_span_pow _ 1).mp hnorm)
    rw [hdiff, h1, hljv i, pow_one] at hs0
    refine ⟨s0 • 1, Up i j - groupRingAug p (Up i j) • 1, ?_, ?_⟩
    · have e : groupRingAug p (Up i j) = (if i = j then (1 : ℤ_[p]) else 0) + (p : ℤ_[p]) * s0 := by
        rw [← hs0]; ring
      rw [e]
      by_cases hij : i = j
      · simp only [hij, if_true, add_smul, one_smul, mul_smul]
        abel
      · simp only [hij, if_false, zero_add, mul_smul]
        abel
    · rw [s2_aug_sub, s2_aug_smul, s2_aug_one, mul_one, sub_self]
  obtain ⟨hlin, hadd, hcong⟩ := hc' n A Up hA1 hUp2
  have hTK : (φ ^ p ^ (n + (c0 + c')) : MulAut F) = (φ ^ p ^ c0 : MulAut F) ^ p ^ (n + c') := by
    rw [← pow_mul, ← pow_add, show n + (c0 + c') = c0 + (n + c') by omega]
  have hKV : ∀ x ∈ V, (φ ^ p ^ (n + (c0 + c')) : MulAut F) x ∈ V := fun x hx => by
    rw [hTK]; exact (keeps_mulAut_pow_forall hK0 _ x).2 hx
  have hbarK : ∀ x ∈ V, levelClass₂ p π n ((φ ^ p ^ (n + (c0 + c')) : MulAut F) x) = levelClass₂ p π n x := by
    intro x hx
    have := hAs (n + c') (by omega) x hx
    rwa [show c0 + (n + c') = n + (c0 + c') by omega] at this
  have hAK : ∀ q, (⇑A)^[p ^ (n + c')] q = q := by
    intro q
    obtain ⟨x, hx, rfl⟩ := lev_bar_surj p hc n q
    have hit : ∀ k, (⇑A)^[k] (levelClass₂ p π n x) =
        levelClass₂ p π n ((⇑(φ ^ p ^ c0 : MulAut F))^[k] x) ∧
        (⇑(φ ^ p ^ c0 : MulAut F))^[k] x ∈ V := by
      intro k
      induction k with
      | zero => exact ⟨rfl, hx⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply' (⇑A), Function.iterate_succ_apply'
          (⇑(φ ^ p ^ c0 : MulAut F)), ih.1, hA _ ih.2]
        exact ⟨rfl, hT0V _ ih.2⟩
    rw [(hit _).1, ← mulAut_pow_apply_eq_iterate, ← hTK, hbarK x hx]
  have hstep : ∀ c, isContinuousCrossedHom p V π n c → semilinearLift p A Up (crossedHomCoords p (surfaceGenerators a b) c) =
      crossedHomCoords p (surfaceGenerators a b) (fun x => groupRingTwist₂ p A.symm (c ((φ ^ p ^ c0 : MulAut F) x))) := by
    intro c hcr
    funext i
    simp only [semilinearLift, crossedHomCoords]
    rw [hRows c hcr i]
    rfl
  have hiter : ∀ (k : ℕ) (c : F → levelGroupRing p h n), isContinuousCrossedHom p V π n c →
      (semilinearLift p A Up)^[k] (crossedHomCoords p (surfaceGenerators a b) c) = crossedHomCoords p (surfaceGenerators a b)
        (fun x => (groupRingTwist₂ p A.symm)^[k] (c ((⇑(φ ^ p ^ c0 : MulAut F))^[k] x))) := by
    intro k
    induction k with
    | zero => intro c _; rfl
    | succ k ih =>
      intro c hcr
      rw [Function.iterate_succ_apply, hstep c hcr, ih _ (levelCrossedHom_twist p _ hT0V hT0m hT0c A
        (fun x hx => (hA x hx).symm) hcr)]
      funext i
      simp only [crossedHomCoords]
      rw [Function.iterate_succ_apply' (⇑(φ ^ p ^ c0 : MulAut F)),
        Function.iterate_succ_apply (groupRingTwist₂ p A.symm)]
  let Ψ : (Fin (g + g) → levelGroupRing p h n) →ₗ[levelGroupRing p h n] (Fin (g + g) → levelGroupRing p h n) :=
    { toFun := (semilinearLift p A Up)^[p ^ (n + c')]
      map_add' := hadd
      map_smul' := fun s v => hlin s v }
  have hΨ : ∀ v, Ψ v = (semilinearLift p A Up)^[p ^ (n + c')] v := fun v => rfl
  have hmem : ∀ v, v ∈ LinearMap.ker (groupRingDotLinear p (surfaceRelatorRow p π n a b)) ↔
      groupRingDot₂ p (surfaceRelatorRow p π n a b) v = 0 := fun v => LinearMap.mem_ker
  have hEK : E ((p : ℤ_[p]) ^ c0 * m) ^ p ^ (n + c') = E ((p : ℤ_[p]) ^ (n + (c0 + c')) * m) := by
    rw [← (AbsoluteGrothendieck.SecondMomentModules.Pure.E1_thm p E hCA.1.2.2.1).2.1]
    congr 1
    push_cast
    ring
  refine ⟨by rw [hTK]; exact keeps_mulAut_pow_forall hK0 _, fun y hy => ?_,
    LinearMap.ker (groupRingDotLinear p (surfaceRelatorRow p π n a b)), Ψ, fun c hcr => ?_, fun z hz => ?_,
    fun c c' hcr hcr' he => r1s_uniq p hc.1 hS n c c' hcr hcr' he, fun v hv => ?_,
    fun c hcr => ?_, fun c hcr => ?_, fun v => ?_, fun i v => ?_⟩
  · rw [lev_mem_NN p hc n]
    refine ⟨V.mul_mem (V.inv_mem hy) (hKV y hy), ?_⟩
    rw [lev_bar_mul p hc.1 n _ (V.inv_mem hy) _ (hKV y hy), lev_bar_inv p hc.1 n _ hy,
      hbarK y hy, neg_add_cancel]
  · exact (hmem _).2 (r1s_fwd p hc.1 hS n c hcr)
  · exact r1s_exists p hc hS n z ((hmem z).1 hz)
  · rw [hmem] at hv ⊢
    have e : groupRingDot₂ p (surfaceRelatorRow p π n a b) ((p : ℤ_[p]) • v) =
        (p : ℤ_[p]) • groupRingDot₂ p (surfaceRelatorRow p π n a b) v := by
      simp only [groupRingDot₂, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
    rw [e] at hv
    ext q
    have h2 := congrArg (fun r : levelGroupRing p h n => r.coeff q) hv
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    · simpa using h3
  · have htw := levelCrossedHom_twist p (φ ^ p ^ (n + (c0 + c')) : MulAut F) hKV
      (fun x _ y _ => map_mul _ x y) (continuous_mulAut_pow_forall φ hCA.1.1 _).continuousOn
      (AddEquiv.refl _) (fun x hx => hbarK x hx) hcr
    have e : (fun y => c ((φ ^ p ^ (n + (c0 + c')) : MulAut F) y)) =
        fun y => groupRingTwist₂ p (AddEquiv.refl (levelQuotientGroup₂ p h n)).symm
          (c ((φ ^ p ^ (n + (c0 + c')) : MulAut F) y)) :=
      funext fun y => (groupRingTwist_refl_symm p _).symm
    rw [e]
    exact htw
  · rw [hΨ, hiter _ c hcr]
    congr 1
    funext x
    rw [groupRingTwist_symm_iterate_eq_self p A _ hAK, ← mulAut_pow_apply_eq_iterate, ← hTK]
  · rw [hmem]
    have e1 := map_sub (groupRingDotLinear p (surfaceRelatorRow p π n a b)) (Ψ v)
      (E ((p : ℤ_[p]) ^ (n + (c0 + c')) * m) • v)
    have e2 := LinearMap.map_smul_of_tower (groupRingDotLinear p (surfaceRelatorRow p π n a b))
      (E ((p : ℤ_[p]) ^ (n + (c0 + c')) * m)) v
    change (groupRingDotLinear p (surfaceRelatorRow p π n a b)) _ = 0
    rw [e1, e2]
    show groupRingDot₂ p (surfaceRelatorRow p π n a b) (Ψ v) - _ • groupRingDot₂ p (surfaceRelatorRow p π n a b) v = 0
    rw [hΨ, s2_lift_iter p A Up (surfaceRelatorRow p π n a b) _ hl _ hAK v, hEK, sub_self]
  · obtain ⟨w, hw⟩ := hcong i v
    refine ⟨w, ?_⟩
    rw [Module.End.pow_apply]
    have e : (⇑Ψ)^[p ^ i] v = (semilinearLift p A Up)^[p ^ (n + c' + i)] v := by
      show ((semilinearLift p A Up)^[p ^ (n + c')])^[p ^ i] v = _
      rw [← Function.iterate_mul, ← pow_add]
    rw [e]
    exact hw

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
