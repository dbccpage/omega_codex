import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.IdempotentTraces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Moments.RestrictionCompatibility

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CharacterAverageTrace
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem trace_inf {W : Type} [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W]
    (E P : Module.End ℂ_[p] W) (U Y : Submodule ℂ_[p] W) (hE : LinearMap.IsProj U E)
    (hP : LinearMap.IsProj Y P) (hc : Commute E P) :
    LinearMap.trace ℂ_[p] W (E * P) = (Module.finrank ℂ_[p] (U ⊓ Y : Submodule ℂ_[p] W) : ℂ_[p]) := by
  have h : LinearMap.IsProj (U ⊓ Y) (E * P) := by
    refine ⟨fun x => ⟨hE.map_mem _, ?_⟩, fun x hx => ?_⟩
    · rw [hc.eq, Module.End.mul_apply]
      exact hP.map_mem _
    · rw [Module.End.mul_apply, hP.map_id x hx.2, hE.map_id x hx.1]
  exact h.trace

theorem commute_aeval_end_of_commute {W : Type} [AddCommGroup W] [Module ℂ_[p] W] (A c : Module.End ℂ_[p] W)
    (h : Commute A c) (q : ℂ_[p][X]) : Commute (aeval A q) c := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add]; exact hq.add_left hr
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a c).mul_left (h.pow_left n)

theorem trace_pow_mul_proj_eq_sum_finrank_eigenspace {W : Type} [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W]
    (A P : Module.End ℂ_[p] W) (Y : Submodule ℂ_[p] W) (S : Finset ℤ)
    (hA : aeval A (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0) (hP : LinearMap.IsProj Y P)
    (hc : Commute A P) (j : ℕ) :
    LinearMap.trace ℂ_[p] W (A ^ j * P) = ∑ᶠ k : ℤ, (k : ℂ_[p]) ^ j *
      (Module.finrank ℂ_[p] (Module.End.eigenspace A (k : ℂ_[p]) ⊓ Y : Submodule ℂ_[p] W) : ℂ_[p]) := by
  classical
  obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_subset S (insert 0 S)
    (fun k : ℤ => (X - C (k : ℂ_[p]))) (Finset.subset_insert _ _)
  have hA' : aeval A (∏ k ∈ insert 0 S, (X - C (k : ℂ_[p]))) = 0 := by
    rw [hq, map_mul, hA, zero_mul]
  set T : Finset ℤ := insert 0 S with hTdef
  have hTne : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hv : Set.InjOn (fun k : ℤ => (k : ℂ_[p])) T := fun a _ b _ h => Int.cast_injective h
  have hN : aeval A (Lagrange.nodal T (fun k : ℤ => (k : ℂ_[p]))) = 0 := by
    rw [Lagrange.nodal_eq]; exact hA'
  have hsum : ∑ k ∈ T, aeval A (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k) = 1 := by
    rw [← map_sum, Lagrange.sum_basis hv hTne, map_one]
  have hAE : ∀ k ∈ T, A * aeval A (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k) =
      (k : ℂ_[p]) • aeval A (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k) := by
    intro k hk
    apply LinearMap.ext
    intro x
    rw [Module.End.mul_apply, LinearMap.smul_apply]
    exact GaloisTransport.apply_aeval_lagrange_basis A T _ hN hk x
  have hApE : ∀ k ∈ T, A ^ j * aeval A (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k) =
      ((k : ℂ_[p]) ^ j) • aeval A (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k) := by
    intro k hk
    induction j with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, hAE k hk, smul_smul, pow_succ]
  have hproj : ∀ k ∈ T, LinearMap.IsProj (Module.End.eigenspace A (k : ℂ_[p]))
      (aeval A (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k)) := by
    intro k hk
    refine ⟨fun x => Module.End.mem_eigenspace_iff.2 (GaloisTransport.apply_aeval_lagrange_basis A T _ hN hk x), fun x hx => ?_⟩
    have h1 : (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k).eval (k : ℂ_[p]) = 1 :=
      Lagrange.eval_basis_self hv hk
    rw [GaloisTransport.aeval_apply_eq_eval_smul_of_eigenvector₄ A _ x (Module.End.mem_eigenspace_iff.1 hx), h1, one_smul]
  have step : A ^ j * P = ∑ k ∈ T, ((k : ℂ_[p]) ^ j) •
      (aeval A (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k) * P) := by
    calc A ^ j * P = A ^ j * (∑ k ∈ T, aeval A (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k)) * P := by
          rw [hsum, mul_one]
      _ = ∑ k ∈ T, A ^ j * aeval A (Lagrange.basis T (fun k : ℤ => (k : ℂ_[p])) k) * P := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := Finset.sum_congr rfl fun k hk => by rw [hApE k hk, smul_mul_assoc]
  have hsupp : Function.support (fun k : ℤ => (k : ℂ_[p]) ^ j * (Module.finrank ℂ_[p]
      (Module.End.eigenspace A (k : ℂ_[p]) ⊓ Y : Submodule ℂ_[p] W) : ℂ_[p])) ⊆ (T : Set ℤ) := by
    intro k hk
    by_contra hkT
    apply hk
    have hbot : Module.End.eigenspace A (k : ℂ_[p]) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      have h1 := LinearMap.congr_fun hA' x
      rw [GaloisTransport.aeval_apply_eq_eval_smul_of_eigenvector₄ A _ x (Module.End.mem_eigenspace_iff.1 hx), LinearMap.zero_apply] at h1
      refine (smul_eq_zero.1 h1).resolve_left ?_
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
      simp only [eval_sub, eval_X, eval_C]
      refine sub_ne_zero.2 fun h => hkT ?_
      have h2 : k = i := Int.cast_injective h
      subst h2
      exact Finset.mem_coe.2 hi
    simp [hbot]
  rw [finsum_eq_sum_of_support_subset _ hsupp, step, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_smul, smul_eq_mul, trace_inf p _ _ _ _ (hproj k hk) hP
    (commute_aeval_end_of_commute p A P hc _)]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def isotypicAverage (M V : Subgroup F) [Fintype (V ⧸ M.subgroupOf V)] (ψ : V →* ℂ_[p]ˣ)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M) :=
  (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹ •
    ∑ x : V ⧸ M.subgroupOf V, (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) •
      c' ((Quotient.out x : V) : F)

theorem chi_coset (M V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1)
    (a b : V) (hab : a⁻¹ * b ∈ M.subgroupOf V) : ψ a = ψ b := by
  have h1 := hψ _ (Subgroup.mem_subgroupOf.1 hab)
  rw [map_mul, map_inv] at h1
  exact inv_mul_eq_one.1 h1

theorem conjEnd_apply_eq_apply_conj (M : Subgroup F) (hM : M.Normal) (v : F) (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M))
    (hc : CSpecC p M v c) (φ : ContinuousPadicComplexHoms p M) (x : M) :
    (c φ : M → ℂ_[p]) x = (φ : M → ℂ_[p]) ⟨v * x * v⁻¹, hM.conj_mem _ x.2 v⟩ :=
  hc φ x _ rfl

theorem isotypicAverage_c (M V : Subgroup F) (hM : M.Normal) [Fintype (V ⧸ M.subgroupOf V)]
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hc' : ∀ x, CSpecC p M x (c' x)) (w : V) :
    c' (w : F) * isotypicAverage p M V ψ c' = (ψ w : ℂ_[p]) • isotypicAverage p M V ψ c' := by
  unfold isotypicAverage
  rw [mul_smul_comm, smul_comm ((ψ w : ℂ_[p])) ((Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹)]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  have hcomp : ∀ x : V ⧸ M.subgroupOf V, c' (w : F) * c' ((Quotient.out x : V) : F) =
      c' ((Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V)) : V) : F) := by
    intro x
    rw [SenMoments.conjPullback_mul_conjPullback p M hM (w : F) ((Quotient.out x : V) : F) _ _
      (c' (((Quotient.out x : V) : F) * (w : F))) (hc' _) (hc' _) (hc' _)]
    apply SenMoments.conjPullback_eq_of_inv_mul_mem p M hM c' hc'
    have e1 : (QuotientGroup.mk (Quotient.out x * w) : V ⧸ M.subgroupOf V) =
        Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    have e2 := QuotientGroup.eq.1 e1
    rw [Subgroup.mem_subgroupOf] at e2
    simpa [mul_assoc] using e2
  have hchi : ∀ x : V ⧸ M.subgroupOf V,
      ψ (Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V))) = ψ (Quotient.out x) * ψ w := by
    intro x
    rw [← map_mul]
    symm
    apply chi_coset p M V ψ hψ
    have e1 : (QuotientGroup.mk (Quotient.out x * w) : V ⧸ M.subgroupOf V) =
        Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    exact QuotientGroup.eq.1 e1
  apply Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk w : V ⧸ M.subgroupOf V))
  intro x
  rw [mul_smul_comm, hcomp x, Equiv.coe_mulRight, hchi x, smul_smul]
  congr 1
  rw [mul_inv, Units.val_mul, mul_comm (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]), ← mul_assoc,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem isotypicAverage_proj (M V : Subgroup F) (hM : M.Normal) [Fintype (V ⧸ M.subgroupOf V)]
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hc' : ∀ x, CSpecC p M x (c' x)) :
    LinearMap.IsProj (Iso p M V ψ) (isotypicAverage p M V ψ c') := by
  refine ⟨fun φ => ?_, fun φ hφ => ?_⟩
  · intro v x y hxy
    rw [← hc' v (isotypicAverage p M V ψ c' φ) x y hxy]
    have := congrArg (fun T : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M) => ((T φ : ContinuousPadicComplexHoms p M) : M → ℂ_[p]) x)
      (isotypicAverage_c p M V hM ψ hψ c' hc' v)
    simpa using this
  · have hcv : ∀ v : V, c' (v : F) φ = (ψ v : ℂ_[p]) • φ := by
      intro v
      apply Subtype.ext
      funext x
      rw [conjEnd_apply_eq_apply_conj p M hM _ _ (hc' _)]
      exact hφ v x _ rfl
    have hne : (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    unfold isotypicAverage
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hcv, smul_smul]
    have h1 : ∀ x : V ⧸ M.subgroupOf V,
        (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * (ψ (Quotient.out x) : ℂ_[p]) = 1 := by
      intro x
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [h1, one_smul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem trace_avg (M V : Subgroup F) [Fintype (V ⧸ M.subgroupOf V)] (ψ : V →* ℂ_[p]ˣ)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (A : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) :
    LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (A * isotypicAverage p M V ψ c') =
      (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹ * ∑ x : V ⧸ M.subgroupOf V,
        (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
          LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (A * c' ((Quotient.out x : V) : F)) := by
  unfold isotypicAverage
  rw [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul]

theorem isotypic_projector_eq_sum_cosets {H0 : Subgroup (padicInertiaSubgroup p)} [IsTopologicalGroup F] (ρ : H0 →* MulAut F) (j : ℕ)
    (Q : Dist p F) (hQ : IsMomentDistribution p ρ j Q) (V M : Subgroup F) (hMo : IsOpen (M : Set F))
    (hMn : M.Normal) (hMV : M ≤ V) [Fintype (V ⧸ M.subgroupOf V)]
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) (f : LocallyConstant F ℂ_[p])
    (hfV : ∀ z (hz : z ∈ V), f z = (((ψ ⟨z, hz⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))
    (hfn : ∀ z, z ∉ V → f z = 0) :
    Q f = ∑ x : V ⧸ M.subgroupOf V, (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
      cosetMoment p ρ j M ((Quotient.out x : V) : F) := by
  classical
  have hcl : ∀ d : F, IsClopen {z : F | d⁻¹ * z ∈ M} := fun d => by
    have hc : Continuous fun z : F => d⁻¹ * z := continuous_const.mul continuous_id
    exact ⟨(Subgroup.isClosed_of_isOpen M hMo).preimage hc, hMo.preimage hc⟩
  have hind : ∀ d : F, IsInd p (LocallyConstant.charFn ℂ_[p] (hcl d)) {z | d⁻¹ * z ∈ M} :=
    fun d z => ⟨fun hz => (LocallyConstant.charFn_eq_one ℂ_[p] z _).2 hz,
      fun hz => (LocallyConstant.charFn_eq_zero ℂ_[p] z _).2 hz⟩
  have hdec : f = ∑ x : V ⧸ M.subgroupOf V, (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) •
      LocallyConstant.charFn ℂ_[p] (hcl ((Quotient.out x : V) : F)) := by
    ext z
    have hev := map_sum (LocallyConstant.evalAddMonoidHom (X := F) (Y := ℂ_[p]) z)
      (fun x : V ⧸ M.subgroupOf V => (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) •
        LocallyConstant.charFn ℂ_[p] (hcl ((Quotient.out x : V) : F))) Finset.univ
    change _ = LocallyConstant.evalAddMonoidHom (X := F) (Y := ℂ_[p]) z _
    rw [hev]
    change _ = ∑ x : V ⧸ M.subgroupOf V, ((((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) •
        LocallyConstant.charFn ℂ_[p] (hcl ((Quotient.out x : V) : F))) z
    simp only [LocallyConstant.smul_apply, smul_eq_mul]
    by_cases hz : z ∈ V
    · rw [hfV z hz]
      rw [Finset.sum_eq_single (QuotientGroup.mk (⟨z, hz⟩ : V) : V ⧸ M.subgroupOf V)]
      · have hm : (Quotient.out (QuotientGroup.mk (⟨z, hz⟩ : V) : V ⧸ M.subgroupOf V))⁻¹ *
            (⟨z, hz⟩ : V) ∈ M.subgroupOf V := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
        have hm' : ((Quotient.out (QuotientGroup.mk (⟨z, hz⟩ : V) : V ⧸ M.subgroupOf V) : V) : F)⁻¹ * z ∈ M := by
          simpa using Subgroup.mem_subgroupOf.1 hm
        rw [(LocallyConstant.charFn_eq_one ℂ_[p] z _).2 hm', mul_one,
          chi_coset p M V ψ hψ _ _ hm]
      · intro x _ hx
        rw [(LocallyConstant.charFn_eq_zero ℂ_[p] z _).2 ?_, mul_zero]
        intro hxz
        apply hx
        rw [← QuotientGroup.out_eq' x]
        apply QuotientGroup.eq.2
        rw [Subgroup.mem_subgroupOf]
        simpa using hxz
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hfn z hz]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [(LocallyConstant.charFn_eq_zero ℂ_[p] z _).2 ?_, mul_zero]
      intro hxz
      apply hz
      have h1 := V.mul_mem (Quotient.out x).2 (hMV hxz)
      simpa using h1
  rw [hdec, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_eq_mul, hQ M hMn hMo _ _ (hind _)]

theorem index_mul_inv_index_mul_eq_inv_card_quotient (V M : Subgroup F) (hVo : IsOpen (V : Set F)) (hMV : M ≤ V)
    [CompactSpace F] [IsTopologicalGroup F] [Fintype (V ⧸ M.subgroupOf V)] (a : ℂ_[p]) :
    (V.index : ℂ_[p]) * ((M.index : ℂ_[p])⁻¹ * a) =
      (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹ * a := by
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hVo
  have hV : V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hV' : (V.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hV
  have hc : (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) = (M.relIndex V : ℂ_[p]) := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  have hi : (M.index : ℂ_[p]) = (M.relIndex V : ℂ_[p]) * V.index := by
    rw [← Subgroup.relIndex_mul_index hMV, Nat.cast_mul]
  rw [hc, hi, mul_inv]
  calc (V.index : ℂ_[p]) * ((M.relIndex V : ℂ_[p])⁻¹ * (V.index : ℂ_[p])⁻¹ * a)
      = ((V.index : ℂ_[p]) * (V.index : ℂ_[p])⁻¹) * ((M.relIndex V : ℂ_[p])⁻¹ * a) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hV', one_mul]
end

theorem momentEqIndexMulDistribution_holds : MomentEqIndexMulDistribution p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp j Q hQ V M hVo hMo hMn hMV ψ hψ Th hTh f hf
  obtain ⟨hfdM, hex, huniq, ⟨S, hS⟩, hC⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p H0 F ρ hyp M hMn hMo
  choose c' hc' using fun x => (hC x).1
  have hcom : ∀ x, Commute Th (c' x) := fun x => (hC x).2.2 Th (c' x) hTh (hc' x)
  have : Finite (V ⧸ M.subgroupOf V) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ V M hVo hMo
  let _ : Fintype (V ⧸ M.subgroupOf V) := Fintype.ofFinite _
  have hP := isotypicAverage_proj p M V hMn ψ hψ c' hc'
  have hcP : Commute Th (isotypicAverage p M V ψ c') := by
    unfold isotypicAverage
    exact (Commute.sum_right _ _ _ fun x _ => (hcom _).smul_right _).smul_right _
  have e1 := trace_pow_mul_proj_eq_sum_finrank_eigenspace p Th _ _ S (hS Th hTh) hP hcP j
  have hSen : SenOp p ρ M = Th := by
    unfold SenOp
    rw [dif_pos hex]
    exact huniq _ _ hex.choose_spec hTh
  have hConj : ∀ d, ConjOp p M d = c' d := by
    intro d
    unfold ConjOp
    rw [dif_pos (hC d).1]
    exact (hC d).2.1 _ _ (hC d).1.choose_spec (hc' d)
  have e2 := isotypic_projector_eq_sum_cosets p ρ j Q hQ V M hMo hMn hMV ψ hψ f
    (fun z hz => by rw [hf z, dif_pos hz]) (fun z hz => by rw [hf z, dif_neg hz])
  simp only [cosetMoment, hSen, hConj] at e2
  rw [e2, pj, ← e1, trace_avg, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm, index_mul_inv_index_mul_eq_inv_card_quotient p V M hVo hMV]
  ring

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CharacterAverageTrace
