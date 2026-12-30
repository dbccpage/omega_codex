import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Moments.RestrictionCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.IdempotentTraces

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.U1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

theorem u1_sum {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (N N' : Subgroup F) (hN : IsOpen (N : Set F)) (hN' : IsOpen (N' : Set F))
    (hnorm : N'.Normal) (h : N' ≤ N) [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N)]
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N')] (d : F) (hdN : ∀ z ∈ N, d * z * d⁻¹ ∈ N)
    (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hc : CSpecC p N d c) (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p N')) (hc' : ∀ x, CSpecC p N' x (c' x))
    (A : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N')) (A0 : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hAR : ∀ μ, A (restrictContinuousHoms p h μ) = restrictContinuousHoms p h (A0 μ)) (hcomA : ∀ n, Commute A (c' n)) :
    ∑ᶠ q ∈ {q : F ⧸ N' | d⁻¹ * Quotient.out q ∈ N},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N') (A * c' (Quotient.out q)) =
      (N'.relIndex N : ℂ_[p]) * LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (A0 * c) := by
  classical
  have : Finite (N ⧸ N'.subgroupOf N) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ N N' hN hN'
  let _ : Fintype (N ⧸ N'.subgroupOf N) := Fintype.ofFinite _
  have : (N'.subgroupOf N).Normal := hnorm.subgroupOf N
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


theorem u1_comm_aeval {W : Type} [AddCommGroup W] [Module ℂ_[p] W] (A c : Module.End ℂ_[p] W)
    (h : Commute A c) (P : ℂ_[p][X]) : Commute (aeval A P) c := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact hP.add_left hQ
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a c).mul_left (h.pow_left n)

theorem u1_aeval_res {W W' : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W']
    [Module ℂ_[p] W'] (R : W →ₗ[ℂ_[p]] W') (A : Module.End ℂ_[p] W') (B : Module.End ℂ_[p] W)
    (h : ∀ x, A (R x) = R (B x)) (P : ℂ_[p][X]) (x : W) :
    aeval A P (R x) = R (aeval B P x) := by
  have hpow : ∀ (n : ℕ) (x : W), (A ^ n) (R x) = R ((B ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ih, h, pow_succ', Module.End.mul_apply]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply, hP, hQ, map_add, LinearMap.add_apply, map_add]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply, hpow,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]

theorem u1_kill {W : Type} [AddCommGroup W] [Module ℂ_[p] W] (A : Module.End ℂ_[p] W)
    (S S' : Finset ℤ) (hS : S ⊆ S') (hA : aeval A (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0) :
    aeval A (∏ j ∈ S', (X - C (j : ℂ_[p]))) = 0 := by
  obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_subset S S' (fun j : ℤ => (X - C (j : ℂ_[p]))) hS
  rw [hq, map_mul, hA, zero_mul]

def u1_P (S : Finset ℤ) (k : ℤ) : ℂ_[p][X] :=
  Lagrange.basis (insert (k : ℂ_[p]) (S.image fun j : ℤ => (j : ℂ_[p]))) id (k : ℂ_[p])

theorem u1_nodal {W : Type} [AddCommGroup W] [Module ℂ_[p] W] (A : Module.End ℂ_[p] W)
    (S : Finset ℤ) (k : ℤ) (hA : aeval A (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0) :
    aeval A (Lagrange.nodal (insert (k : ℂ_[p]) (S.image fun j : ℤ => (j : ℂ_[p]))) id) = 0 := by
  classical
  have h1 : ∏ j ∈ S, (X - C (j : ℂ_[p])) =
      ∏ x ∈ S.image (fun j : ℤ => (j : ℂ_[p])), (X - C x) :=
    (Finset.prod_image (f := fun x : ℂ_[p] => X - C x)
      (fun a _ b _ hab => Int.cast_injective hab)).symm
  obtain ⟨q, hq⟩ : ∏ x ∈ S.image (fun j : ℤ => (j : ℂ_[p])), (X - C x) ∣
      Lagrange.nodal (insert (k : ℂ_[p]) (S.image fun j : ℤ => (j : ℂ_[p]))) id := by
    rw [Lagrange.nodal_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun x => X - C x) (Finset.subset_insert _ _)
  rw [hq, map_mul, ← h1, hA, zero_mul]

theorem u1_proj {W : Type} [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W]
    (A : Module.End ℂ_[p] W) (S : Finset ℤ) (k : ℤ)
    (hA : aeval A (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0) :
    (∀ φ, A φ = (k : ℂ_[p]) • φ → aeval A (u1_P p S k) φ = φ) ∧
    (∀ (k' : ℂ_[p]) φ, k' ≠ (k : ℂ_[p]) → A φ = k' • φ → aeval A (u1_P p S k) φ = 0) ∧
    LinearMap.trace ℂ_[p] W (aeval A (u1_P p S k)) =
      (Module.finrank ℂ_[p] (Module.End.eigenspace A (k : ℂ_[p])) : ℂ_[p]) := by
  classical
  set s := insert (k : ℂ_[p]) (S.image fun j : ℤ => (j : ℂ_[p])) with hs
  have hks : (k : ℂ_[p]) ∈ s := Finset.mem_insert_self _ _
  have hN := u1_nodal p A S k hA
  have h1 : ∀ φ, A φ = (k : ℂ_[p]) • φ → aeval A (u1_P p S k) φ = φ := by
    intro φ hφ
    rw [u1_P, GaloisTransport.aeval_apply_eq_eval_smul_of_eigenvector₄ A _ φ hφ]
    have := Lagrange.eval_basis_self (s := s) (v := id) (Set.injOn_id _) hks
    simp only [id] at this
    rw [this, one_smul]
  have h2 : ∀ (k' : ℂ_[p]) φ, k' ≠ (k : ℂ_[p]) → A φ = k' • φ →
      aeval A (u1_P p S k) φ = 0 := by
    intro k' φ hne hφ
    rw [u1_P, GaloisTransport.aeval_apply_eq_eval_smul_of_eigenvector₄ A _ φ hφ]
    by_cases hk' : k' ∈ s
    · have := Lagrange.eval_basis_of_ne (s := s) (v := id) (i := (k : ℂ_[p])) (j := k')
        (Ne.symm hne) hk'
      simp only [id] at this
      rw [this, zero_smul]
    · have hz := congrArg (fun T : Module.End ℂ_[p] W => T φ) hN
      simp only [GaloisTransport.aeval_apply_eq_eval_smul_of_eigenvector₄ A _ φ hφ, LinearMap.zero_apply] at hz
      have hne0 : (Lagrange.nodal s id).eval k' ≠ 0 :=
        Lagrange.eval_nodal_not_at_node fun i hi h => hk' (h ▸ hi)
      rcases smul_eq_zero.1 hz with h | h
      · exact absurd h hne0
      · rw [h, smul_zero]
  refine ⟨h1, h2, ?_⟩
  have hproj : LinearMap.IsProj (Module.End.eigenspace A (k : ℂ_[p])) (aeval A (u1_P p S k)) :=
    ⟨fun x => Module.End.mem_eigenspace_iff.2 (GaloisTransport.apply_aeval_lagrange_basis A s id hN hks x),
      fun x hx => h1 x (Module.End.mem_eigenspace_iff.1 hx)⟩
  exact hproj.trace

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {ρ : H0 →* MulAut F}

theorem u1_th (hyp : GalHyp p H0 F ρ) (L : Subgroup F) (hL : IsOpen (L : Set F)) :
    FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p L) ∧
      (∀ T T', ThSpec p ρ L T → ThSpec p ρ L T' → T = T') ∧
      ∃ S : Finset ℤ, ∀ T, ThSpec p ρ L T → aeval T (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0 := by
  classical
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p L) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp L hL
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hyp.2.2.2.2.2 L hL
  exact ⟨hfd, fun T T' h1 h2 => AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_unique ρ L bs w H hH hHH0 hK hw T T' h1 h2,
    ⟨Finset.univ.image w, fun T hT => AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_poly ρ L bs w H hH hHH0 hK hw T hT⟩⟩

theorem u1_side (hyp : GalHyp p H0 F ρ) (M L : Subgroup F) (hMo : IsOpen (M : Set F))
    (hMn : M.Normal) (hLo : IsOpen (L : Set F)) (hML : M ≤ L)
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)] [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p L)]
    (ThM : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (ThL : Module.End ℂ_[p] (ContinuousPadicComplexHoms p L))
    (hThM : ThSpec p ρ M ThM) (hThL : ThSpec p ρ L ThL)
    (huL : ∀ T, ThSpec p ρ L T → T = ThL)
    (S : Finset ℤ) (hSL : aeval ThL (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0) (k : ℤ)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hc' : ∀ x, CSpecC p M x (c' x))
    (hcom : ∀ x, Commute ThM (c' x)) :
    ∑ᶠ q ∈ {q : F ⧸ M | Quotient.out q ∈ L},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval ThM (u1_P p S k) * c' (Quotient.out q)) =
      (M.relIndex L : ℂ_[p]) *
        (Module.finrank ℂ_[p] (Module.End.eigenspace ThL (k : ℂ_[p])) : ℂ_[p]) := by
  have hcomm := sen_operator_comp_restriction p ρ hyp.2.2.2.2.2 L M hML hMo ThL ThM hThL huL hThM
  have hpt : ∀ x, ThM (restrictContinuousHoms p hML x) = restrictContinuousHoms p hML (ThL x) := fun x =>
    LinearMap.congr_fun hcomm x
  have hc1 : CSpecC p L 1 1 := by
    intro φ x y hxy
    have : y = x := Subtype.ext (by rw [hxy]; group)
    rw [this]
    rfl
  have h := u1_sum p L M hLo hMo hMn hML 1 (fun z hz => by simpa using hz) 1 hc1 c' hc'
    (aeval ThM (u1_P p S k)) (aeval ThL (u1_P p S k))
    (fun μ => u1_aeval_res p (restrictContinuousHoms p hML) ThM ThL hpt _ μ)
    (fun n => u1_comm_aeval p ThM (c' n) (hcom n) _)
  simp only [inv_one, one_mul, mul_one] at h
  rw [h, (u1_proj p ThL S k hSL).2.2]

end

theorem u1_main : UniformNonzeroWeights p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp V N hVo hNo hNV hZ ThV ThN hThV hThN k hk
  have hNc : IsClosed (N : Set F) := N.isClosed_of_isOpen hNo
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hNo
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hMo : IsOpen (N.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (N.normalCore_isClosed hNc)
  have hMn : N.normalCore.Normal := Subgroup.normalCore_normal N
  have hMN : N.normalCore ≤ N := N.normalCore_le
  have hMV : N.normalCore ≤ V := hMN.trans hNV
  obtain ⟨hfdM, ⟨ThM, hThM⟩, -, ⟨SM, hSM⟩, hC⟩ :=
    AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p H0 F ρ hyp N.normalCore hMn hMo
  obtain ⟨hfdV, huV, SV, hSV⟩ := u1_th p hyp V hVo
  obtain ⟨hfdN, huN, SN, hSN⟩ := u1_th p hyp N hNo
  choose c' hc' using fun x => (hC x).1
  have hcom : ∀ x, Commute ThM (c' x) := fun x => (hC x).2.2 ThM (c' x) hThM (hc' x)
  have kM := u1_kill p ThM SM (SM ∪ SV ∪ SN) (by intro x hx; simp [hx]) (hSM ThM hThM)
  have kV := u1_kill p ThV SV (SM ∪ SV ∪ SN) (by intro x hx; simp [hx]) (hSV ThV hThV)
  have kN := u1_kill p ThN SN (SM ∪ SV ∪ SN) (by intro x hx; simp [hx]) (hSN ThN hThN)
  have eV := u1_side p hyp N.normalCore V hMo hMn hVo hMV ThM ThV hThM hThV
    (fun T hT => huV T ThV hT hThV) _ kV k c' hc' hcom
  have eN := u1_side p hyp N.normalCore N hMo hMn hNo hMN ThM ThN hThM hThN
    (fun T hT => huN T ThN hT hThN) _ kN k c' hc' hcom
  obtain ⟨h1, h2, -⟩ := u1_proj p ThM (SM ∪ SV ∪ SN) k kM
  have hsame : ∑ᶠ q ∈ {q : F ⧸ N.normalCore | Quotient.out q ∈ V},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N.normalCore)
          (aeval ThM (u1_P p (SM ∪ SV ∪ SN) k) * c' (Quotient.out q)) =
      ∑ᶠ q ∈ {q : F ⧸ N.normalCore | Quotient.out q ∈ N},
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N.normalCore)
          (aeval ThM (u1_P p (SM ∪ SV ∪ SN) k) * c' (Quotient.out q)) := by
    apply finsum_mem_inter_support_eq'
    intro q hq
    refine ⟨fun hqV => ?_, fun hqN => hNV hqN⟩
    by_contra hqN
    apply hq
    refine AbsoluteGrothendieck.SenOperatorFreeProP.Top.galois_weightSpaceTraceVanishing_holds p H0 F ρ hyp N.normalCore hMn hMo k (Quotient.out q) ThM
      (c' _) _ hk hThM (hc' _) h1 h2 ?_
    intro m hm hZm
    apply hqN
    have h3 := hZ _ hZm (V.mul_mem hqV (hMV hm))
    simpa using N.mul_mem h3 (N.inv_mem (hMN hm))
  rw [hsame, eN] at eV
  have hidx := Subgroup.relIndex_mul_relIndex N.normalCore N V hMN hNV
  have hne : N.normalCore.relIndex N ≠ 0 := by
    have : Finite (N ⧸ N.normalCore.subgroupOf N) :=
      AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ N N.normalCore hNo hMo
    exact Subgroup.index_ne_zero_of_finite
  have e2 : N.normalCore.relIndex N * Module.finrank ℂ_[p] (Module.End.eigenspace ThN (k : ℂ_[p])) =
      N.normalCore.relIndex V * Module.finrank ℂ_[p] (Module.End.eigenspace ThV (k : ℂ_[p])) := by
    exact_mod_cast eV
  rw [← hidx, mul_assoc] at e2
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) e2

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.U1
