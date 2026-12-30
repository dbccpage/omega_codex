import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Invariance.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers

namespace AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
open scoped Pointwise
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem mem_continuousPadicHoms_of_continuous {N : Subgroup F} (l : N → ℚ_[p]) (hc : Continuous l)
    (ha : ∀ x y, l (x * y) = l x + l y) : l ∈ ContinuousPadicHoms p N := ⟨hc, ha⟩

theorem continuous_coe_continuousPadicHoms {N : Subgroup F} (lam : ContinuousPadicHoms p N) : Continuous (lam : N → ℚ_[p]) := lam.2.1

theorem continuousPadicHoms_mul_eq_add {N : Subgroup F} (lam : ContinuousPadicHoms p N) (x y : N) :
    (lam : N → ℚ_[p]) (x * y) = (lam : N → ℚ_[p]) x + (lam : N → ℚ_[p]) y := lam.2.2 x y

theorem continuousPadicHoms_apply_conj {N : Subgroup F} (lam : ContinuousPadicHoms p N) (a y : N) :
    (lam : N → ℚ_[p]) (a * y * a⁻¹) = (lam : N → ℚ_[p]) y := by
  have h1 : (lam : N → ℚ_[p]) 1 = 0 := by
    have := continuousPadicHoms_mul_eq_add p lam 1 1
    rw [mul_one] at this
    linear_combination -this
  have h2 := continuousPadicHoms_mul_eq_add p lam a a⁻¹
  rw [mul_inv_cancel, h1] at h2
  rw [continuousPadicHoms_mul_eq_add, continuousPadicHoms_mul_eq_add]
  linear_combination -h2

def padicHomsPullback (N : Subgroup F) (σ : MulAut F) (hσ : Continuous σ) (hN : Keeps σ N) :
    ContinuousPadicHoms p N →ₗ[ℚ_[p]] ContinuousPadicHoms p N where
  toFun lam := ⟨fun x => (lam : N → ℚ_[p]) ⟨σ x, (hN x).2 x.2⟩,
    mem_continuousPadicHoms_of_continuous p _ ((continuous_coe_continuousPadicHoms p lam).comp ((hσ.comp continuous_subtype_val).subtype_mk _))
      (fun x y => by
        have e : (⟨σ ((x * y : N) : F), (hN _).2 (x * y).2⟩ : N) =
            ⟨σ x, (hN x).2 x.2⟩ * ⟨σ y, (hN y).2 y.2⟩ :=
          Subtype.ext (by simp [map_mul])
        simp only [e, continuousPadicHoms_mul_eq_add])⟩
  map_add' l l' := rfl
  map_smul' a l := rfl

theorem keeps_mulAut_symm (σ : MulAut F) (N : Subgroup F) (hN : Keeps σ N) : Keeps σ.symm N := by
  intro x
  rw [← hN (σ.symm x), MulEquiv.apply_symm_apply]

def padicHomsPullbackEquiv (N : Subgroup F) (σ : MulAut F) (hσ : Continuous σ) (hσ' : Continuous σ.symm)
    (hN : Keeps σ N) : ContinuousPadicHoms p N ≃ₗ[ℚ_[p]] ContinuousPadicHoms p N :=
  LinearEquiv.ofLinear (padicHomsPullback p N σ hσ hN) (padicHomsPullback p N σ.symm hσ' (keeps_mulAut_symm σ N hN))
    (LinearMap.ext fun lam => Subtype.ext (funext fun x =>
      congrArg (lam : N → ℚ_[p]) (Subtype.ext (MulEquiv.symm_apply_apply σ (x : F)) :
        (⟨σ.symm (σ x), (keeps_mulAut_symm σ N hN _).2 ((hN x).2 x.2)⟩ : N) = x)))
    (LinearMap.ext fun lam => Subtype.ext (funext fun x =>
      congrArg (lam : N → ℚ_[p]) (Subtype.ext (MulEquiv.apply_symm_apply σ (x : F)) :
        (⟨σ (σ.symm x), (hN _).2 ((keeps_mulAut_symm σ N hN x).2 x.2)⟩ : N) = x)))

theorem padicHomsPullbackEquiv_apply (N : Subgroup F) (σ : MulAut F) (hσ : Continuous σ)
    (hσ' : Continuous σ.symm) (hN : Keeps σ N) (lam : ContinuousPadicHoms p N) (x : N) :
    (padicHomsPullbackEquiv p N σ hσ hσ' hN lam : N → ℚ_[p]) x = (lam : N → ℚ_[p]) ⟨σ x, (hN x).2 x.2⟩ := rfl

theorem tracePullbackInvariant_holds : tracePullbackInvariant p := by
  intro F _ _ φ E m N j σ hσ hσ' hN hK hcomm D hD hDu d hd c c' hc hc'
  obtain ⟨b, hbv⟩ : ∃ b : ContinuousPadicHoms p N ≃ₗ[ℚ_[p]] ContinuousPadicHoms p N, ∀ (lam : ContinuousPadicHoms p N) (x : N),
      (b lam : N → ℚ_[p]) x = (lam : N → ℚ_[p]) ⟨σ x, (hN x).2 x.2⟩ :=
    ⟨padicHomsPullbackEquiv p N σ hσ hσ' hN, padicHomsPullbackEquiv_apply p N σ hσ hσ' hN⟩
  have h1 : ∀ lam, b (c' lam) = c (b lam) := by
    intro lam
    apply Subtype.ext
    funext x
    rw [hbv, hc (b lam) x ⟨d * x * d⁻¹, hd x x.2⟩ rfl, hbv]
    exact hc' lam ⟨σ x, (hN x).2 x.2⟩ ⟨σ (d * x * d⁻¹), (hN _).2 (hd x x.2)⟩
      (by show σ (d * x * d⁻¹) = σ d * σ x * (σ d)⁻¹; rw [map_mul, map_mul, map_inv])
  have hDb : ∀ μ, D (b.symm μ) = b.symm (D μ) := by
    have hS : IsWeightEndomorphism p φ E N j
        ((b.symm : ContinuousPadicHoms p N →ₗ[ℚ_[p]] ContinuousPadicHoms p N) ∘ₗ D ∘ₗ (b : ContinuousPadicHoms p N →ₗ[ℚ_[p]] ContinuousPadicHoms p N)) := by
      intro w lam hlam
      have hbl : ∀ x y : N, (y : F) = (φ ^ p ^ j : MulAut F) x →
          (b lam : N → ℚ_[p]) y =
            ((E ((p : ℤ_[p]) ^ j * w) : ℤ_[p]) : ℚ_[p]) * (b lam : N → ℚ_[p]) x := by
        intro x y hy
        have hm : (φ ^ p ^ j : MulAut F) (σ x) ∈ N := (hK _).2 ((hN x).2 x.2)
        rw [hbv, hbv, hcomm lam x ⟨σ y, (hN y).2 y.2⟩ ⟨_, hm⟩
          (by show σ (y : F) = _; rw [hy]) rfl]
        exact hlam ⟨σ x, (hN x).2 x.2⟩ ⟨_, hm⟩ rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        hD w (b lam) hbl, map_smul, LinearEquiv.symm_apply_apply]
    intro μ
    have := congrArg (fun X : Module.End ℚ_[p] (ContinuousPadicHoms p N) => X (b.symm μ)) (hDu _ hS)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have hA : ∀ μ, b ((D * (D - (m : ℚ_[p]) • 1)) (b.symm μ)) = (D * (D - (m : ℚ_[p]) • 1)) μ := by
    intro μ
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    rw [hDb, ← map_smul b.symm ((m : ℚ_[p])) μ, ← map_sub b.symm (D μ) ((m : ℚ_[p]) • μ), hDb,
      LinearEquiv.apply_symm_apply]
  have key : ∀ A : Module.End ℚ_[p] (ContinuousPadicHoms p N), (∀ μ, b (A (b.symm μ)) = A μ) →
      A * c = b.conj (A * c') := by
    intro A hA'
    apply LinearMap.ext
    intro lam
    rw [LinearEquiv.conj_apply_apply]
    show A (c lam) = b (A (c' (b.symm lam)))
    have h2 : c' (b.symm lam) = b.symm (c lam) := by
      apply b.injective
      rw [h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [h2, hA']
  rw [key _ hA, LinearMap.trace_conj']

end Group

section Red
variable {F : Type} [Group F] [TopologicalSpace F]

def forwardStableCore (φ : MulAut F) (N0 : Subgroup F) : Subgroup F where
  carrier := {x | ∀ i : ℕ, (φ ^ i : MulAut F) x ∈ N0}
  mul_mem' := by
    intro a b ha hb i
    rw [map_mul]
    exact N0.mul_mem (ha i) (hb i)
  one_mem' := by
    intro i
    rw [map_one]
    exact N0.one_mem
  inv_mem' := by
    intro a ha i
    rw [map_inv]
    exact N0.inv_mem (ha i)

theorem mem_forwardStableCore (φ : MulAut F) (N0 : Subgroup F) (x : F) :
    x ∈ forwardStableCore φ N0 ↔ ∀ i : ℕ, (φ ^ i : MulAut F) x ∈ N0 := Iff.rfl

theorem mulAut_pow_succ_apply₂ (φ : MulAut F) (i : ℕ) (x : F) :
    (φ ^ (i + 1) : MulAut F) x = (φ ^ i : MulAut F) (φ x) := by
  rw [pow_succ, MulAut.mul_apply]

theorem existsStableOpenNormalSubgroup_holds : existsStableOpenNormalSubgroup := by
  intro F _ _ _ φ hφ N0 hN0 hN0n k hk hKe
  refine ⟨forwardStableCore φ N0, ?_, ?_, fun x hx => ?_, ?_⟩
  · set S : Set F := ⋂ i ∈ Finset.range k, (⇑(φ ^ i : MulAut F)) ⁻¹' (N0 : Set F) with hSdef
    have hS : IsOpen S := isOpen_biInter_finset fun i _ => hN0.preimage (continuous_mulAut_pow₄ φ hφ i)
    have h1 : (1 : F) ∈ S := by
      rw [hSdef, Set.mem_iInter₂]
      intro i _
      simp only [Set.mem_preimage, map_one, SetLike.mem_coe]
      exact N0.one_mem
    have hSN : S ⊆ (forwardStableCore φ N0 : Set F) := by
      intro x hx
      rw [SetLike.mem_coe, mem_forwardStableCore]
      have hx' : ∀ i < k, (φ ^ i : MulAut F) x ∈ N0 := fun i hi => by
        have := Set.mem_iInter₂.1 hx i (Finset.mem_range.2 hi)
        exact this
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        by_cases hi : i < k
        · exact hx' i hi
        · have e : i = k + (i - k) := by omega
          rw [e, pow_add, MulAut.mul_apply, hKe]
          exact ih (i - k) (by omega)
    exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hS.mem_nhds h1) hSN)
  · refine ⟨fun n hn g => ?_⟩
    rw [mem_forwardStableCore] at hn ⊢
    intro i
    rw [map_mul, map_mul, map_inv]
    exact hN0n.conj_mem _ (hn i) _
  · have := (mem_forwardStableCore φ N0 x).1 hx 0
    simpa using this
  · intro x
    rw [mem_forwardStableCore, mem_forwardStableCore]
    constructor
    · intro h i
      cases i with
      | zero =>
        have e : k = (k - 1) + 1 := by omega
        have h2 := h (k - 1)
        rw [← mulAut_pow_succ_apply₂, ← e, hKe] at h2
        simpa using h2
      | succ i => rw [mulAut_pow_succ_apply₂]; exact h i
    · intro h i
      rw [← mulAut_pow_succ_apply₂]
      exact h (i + 1)

theorem exists_openNormalSubgroup_mul_right_invariant [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] {Y : Type}
    (f : LocallyConstant F Y) :
    ∃ N : OpenNormalSubgroup F, ∀ x, ∀ k ∈ (N : Subgroup F), f (x * k) = f x := by
  classical
  have hW : ∀ y : Y, ∃ W ∈ nhds (1 : F), f ⁻¹' {y} * W ⊆ f ⁻¹' {y} := by
    intro y
    have hc := f.isLocallyConstant.isClopen_fiber y
    exact compact_open_separated_mul_right hc.isClosed.isCompact hc.isOpen le_rfl
  choose W hW1 hW2 using hW
  set T := f.range_finite.toFinset with hT
  have hmem : (⋂ y ∈ T, W y) ∈ nhds (1 : F) :=
    (Filter.biInter_finset_mem T).mpr fun y _ => hW1 y
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_interior (s := ⋂ y ∈ T, W y)) (mem_interior_iff_mem_nhds.mpr hmem)
  refine ⟨N, fun x k hk => ?_⟩
  have hk' := interior_subset (hN hk)
  rw [Set.mem_iInter₂] at hk'
  have hk2 := hk' (f x) (by rw [hT, Set.Finite.mem_toFinset]; exact ⟨x, rfl⟩)
  have := hW2 (f x) (Set.mul_mem_mul (show x ∈ f ⁻¹' {f x} from rfl) hk2)
  exact this

def openCosetIndicator [IsTopologicalGroup F] (K : Subgroup F) (hK : IsOpen (K : Set F)) (a : F) :
    LocallyConstant F ℂ_[p] :=
  LocallyConstant.charFn ℂ_[p]
    (show IsClopen {x | a⁻¹ * x ∈ K} from
      IsClopen.preimage (show IsClopen (K : Set F) from ⟨K.isClosed_of_isOpen hK, hK⟩)
        (continuous_const.mul continuous_id))

theorem isInd_openCosetIndicator [IsTopologicalGroup F] (K : Subgroup F) (hK : IsOpen (K : Set F)) (a : F) :
    IsInd p (openCosetIndicator p K hK a) {x | a⁻¹ * x ∈ K} := by
  classical
  intro x
  simp only [openCosetIndicator, LocallyConstant.coe_charFn, Set.indicator_apply]
  constructor
  · intro hx; rw [if_pos hx]; rfl
  · intro hx; rw [if_neg hx]

theorem isInd_openCosetIndicator_mul [IsTopologicalGroup F] (K : Subgroup F) (hK : IsOpen (K : Set F))
    (a k : F) (hk : k ∈ K) : IsInd p (openCosetIndicator p K hK (a * k)) {x | a⁻¹ * x ∈ K} := by
  have hs : ∀ x, (a * k)⁻¹ * x ∈ K ↔ a⁻¹ * x ∈ K := by
    intro x
    rw [mul_inv_rev, mul_assoc]
    exact ⟨fun h' => by simpa using K.mul_mem hk h', fun h' => K.mul_mem (K.inv_mem hk) h'⟩
  intro x
  have h := isInd_openCosetIndicator p K hK (a * k) x
  simp only [Set.mem_setOf_eq] at h ⊢
  rw [hs] at h
  exact h

theorem distribution_eq_sum_openCosetIndicator [IsTopologicalGroup F] (Q : Dist p F) (K : Subgroup F) (hK : IsOpen (K : Set F))
    [Fintype (F ⧸ K)] (g : LocallyConstant F ℂ_[p]) (hg : ∀ x, ∀ k ∈ K, g (x * k) = g x) :
    Q g = ∑ q : F ⧸ K, g (Quotient.out q) * Q (openCosetIndicator p K hK (Quotient.out q)) := by
  classical
  have hind : ∀ (q : F ⧸ K) x, openCosetIndicator p K hK (Quotient.out q) x =
      if (QuotientGroup.mk x : F ⧸ K) = q then 1 else 0 := by
    intro q x
    simp only [openCosetIndicator, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_setOf_eq,
      Pi.one_apply]
    congr 1
    apply propext
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  have hdec : g = ∑ q : F ⧸ K, g (Quotient.out q) • openCosetIndicator p K hK (Quotient.out q) := by
    apply LocallyConstant.coe_injective
    have := map_sum (LocallyConstant.coeFnAddMonoidHom (X := F) (Y := ℂ_[p]))
      (fun q : F ⧸ K => g (Quotient.out q) • openCosetIndicator p K hK (Quotient.out q)) Finset.univ
    have h3 : (⇑(∑ q : F ⧸ K, g (Quotient.out q) • openCosetIndicator p K hK (Quotient.out q)) : F → ℂ_[p]) =
        ∑ q : F ⧸ K, ⇑(g (Quotient.out q) • openCosetIndicator p K hK (Quotient.out q)) := this
    rw [h3]
    funext x
    simp only [Finset.sum_apply]
    symm
    refine (Fintype.sum_eq_single (QuotientGroup.mk x : F ⧸ K) fun q hq => ?_).trans ?_
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_neg (Ne.symm hq), smul_zero]
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_pos rfl, smul_eq_mul, mul_one]
      have h1 : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk x : F ⧸ K)) : F ⧸ K) =
          QuotientGroup.mk x := QuotientGroup.out_eq' _
      rw [QuotientGroup.eq] at h1
      have h2 := hg x _ (K.inv_mem h1)
      rw [show x * ((Quotient.out (QuotientGroup.mk x : F ⧸ K))⁻¹ * x)⁻¹ =
        Quotient.out (QuotientGroup.mk x : F ⧸ K) by group] at h2
      exact h2
  conv_lhs => rw [hdec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_eq_mul]

theorem invarianceOfCosetIndicators_holds : invarianceOfCosetIndicators p := by
  intro F _ _ _ _ _ _ Q T hT f g hg
  classical
  obtain ⟨N0, hN0⟩ := exists_openNormalSubgroup_mul_right_invariant f
  obtain ⟨N, hNo, hle, hKe, hcos⟩ :=
    hT (N0 : Subgroup F) N0.toOpenSubgroup.isOpen' N0.isNormal'
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  let _ := Fintype.ofFinite (F ⧸ N)
  have hf : ∀ x, ∀ k ∈ N, f (x * k) = f x := fun x k hk => hN0 x k (hle hk)
  have hgN : ∀ x, ∀ k ∈ N, g (x * k) = g x := fun x k hk => by
    rw [hg, hg, map_mul]
    exact hf _ _ ((hKe k).2 hk)
  rw [distribution_eq_sum_openCosetIndicator p Q N hNo g hgN, distribution_eq_sum_openCosetIndicator p Q N hNo f hf]
  let Tb : F ⧸ N → F ⧸ N := fun q => QuotientGroup.mk (T (Quotient.out q))
  have hTb : Function.Bijective Tb := by
    rw [← Finite.injective_iff_bijective]
    intro q1 q2 h
    simp only [Tb] at h
    rw [QuotientGroup.eq, ← map_inv T, ← map_mul T, hKe] at h
    rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2, QuotientGroup.eq]
    exact h
  conv_rhs => rw [← (Equiv.ofBijective Tb hTb).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Equiv.ofBijective_apply]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul N (T (Quotient.out q))
  have e1 : Quotient.out (Tb q) = T (Quotient.out q) * k := hk
  rw [e1, hg, hf _ _ k.2]
  congr 1
  exact (hcos (Quotient.out q) _ _ (isInd_openCosetIndicator p N hNo _)
    (isInd_openCosetIndicator_mul p N hNo _ _ k.2)).symm

end Red

section Cos
variable {F : Type} [Group F] [TopologicalSpace F]

theorem mem_normalizer_set_of_normal (N : Subgroup F) (hN : N.Normal) (e : F) :
    e ∈ Subgroup.normalizer (N : Set F) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  exact ⟨fun hh => hN.conj_mem h hh e, fun hh => by simpa [mul_assoc] using hN.conj_mem _ hh e⁻¹⟩

theorem keeps_conj_of_normal (N : Subgroup F) (hN : N.Normal) (g : F) : Keeps (MulAut.conj g) N := by
  intro x
  rw [MulAut.conj_apply]
  exact ⟨fun h => by simpa [mul_assoc] using hN.conj_mem _ h g⁻¹, fun h => hN.conj_mem x h g⟩

end Cos

theorem cosetInvariantUnderAut_holds : cosetInvariantUnderAut p := by
  intro F _ _ _ _ _ _ φ E m Q hD1 hC1 hCA hPin N hN hNn hKφ d f f' hf hf'
  have hφ : Continuous φ := hCA.1.1
  have hφ' : Continuous φ.symm := by
    have := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) hφ
    exact this
  obtain ⟨j, W, hK⟩ := hCA.1.2.2.2.2 N hN
  obtain ⟨D, hD, hDu⟩ := hD1 F φ E hCA N hN j W hK
  obtain ⟨c, hc, -⟩ := hC1 F N hN d (mem_normalizer_set_of_normal N hNn d)
  obtain ⟨c', hc', -⟩ := hC1 F N hN (φ d) (mem_normalizer_set_of_normal N hNn _)
  have hcomm : ∀ (lam : ContinuousPadicHoms p N) (x y z : N), (y : F) = φ ((φ ^ p ^ j : MulAut F) x) →
      (z : F) = (φ ^ p ^ j : MulAut F) (φ x) → (lam : N → ℚ_[p]) y = (lam : N → ℚ_[p]) z := by
    intro lam x y z hy hz
    have e : y = z := Subtype.ext (by
      rw [hy, hz, ← MulAut.mul_apply, ← MulAut.mul_apply, (Commute.self_pow φ (p ^ j)).eq])
    rw [e]
  rw [hPin N hN (φ d) (mem_normalizer_set_of_normal N hNn _) j W D c' hK hD hc' f' hf',
    hPin N hN d (mem_normalizer_set_of_normal N hNn d) j W D c hK hD hc f hf,
    tracePullbackInvariant_holds p F φ E m N j φ hφ hφ' hKφ hK.1 hcomm D hD hDu d
      (fun x hx => hNn.conj_mem x hx d) c c' hc hc']

theorem cosetInvariantUnderConj_holds : cosetInvariantUnderConj p := by
  intro F _ _ _ _ _ _ φ E m Q hD1 hC1 hCA hPin N hN hNn g d f f' hf hf'
  have hφ : Continuous φ := hCA.1.1
  have hE : IsExp p E := hCA.1.2.2.1
  obtain ⟨j0, hT0⟩ := hCA.1.2.2.2.1 N hN hNn
  obtain ⟨j1, W, hK1⟩ := hCA.1.2.2.2.2 N hN
  have hK : Kills p φ E N (j0 + j1) W := by
    have := kills_level_add p φ hφ E hE N j1 W hK1 j0
    rwa [Nat.add_comm] at this
  have hT : Triv (φ ^ p ^ (j0 + j1) : MulAut F) N := triv_pow_prime_pow_add p φ N j0 j1 hT0
  obtain ⟨D, hD, hDu⟩ := hD1 F φ E hCA N hN (j0 + j1) W hK
  have hσf : ∀ x, MulAut.conj g x = g * x * g⁻¹ := fun x => MulAut.conj_apply g x
  have hσc : Continuous (MulAut.conj g) := by
    have e : (⇑(MulAut.conj g) : F → F) = fun x => g * x * g⁻¹ := funext hσf
    rw [e]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hσc' : Continuous (MulAut.conj g).symm := by
    have e : (⇑(MulAut.conj g).symm : F → F) = fun x => g⁻¹ * x * g :=
      funext fun x => MulAut.conj_symm_apply g x
    rw [e]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have ha : (φ ^ p ^ (j0 + j1) : MulAut F) g * g⁻¹ ∈ N := by
    have h1 := N.inv_mem (hT g⁻¹)
    simp only [map_inv, inv_inv, mul_inv_rev] at h1
    exact h1
  have hcomm : ∀ (lam : ContinuousPadicHoms p N) (x y z : N),
      (y : F) = MulAut.conj g ((φ ^ p ^ (j0 + j1) : MulAut F) x) →
      (z : F) = (φ ^ p ^ (j0 + j1) : MulAut F) (MulAut.conj g x) →
      (lam : N → ℚ_[p]) y = (lam : N → ℚ_[p]) z := by
    intro lam x y z hy hz
    have e : z = (⟨_, ha⟩ : N) * y * (⟨_, ha⟩ : N)⁻¹ := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hz, hy, hσf, hσf, map_mul, map_mul, map_inv]
      group
    rw [e, continuousPadicHoms_apply_conj]
  obtain ⟨c, hc, -⟩ := hC1 F N hN d (mem_normalizer_set_of_normal N hNn d)
  obtain ⟨c', hc', -⟩ := hC1 F N hN (MulAut.conj g d) (mem_normalizer_set_of_normal N hNn _)
  have hf'' : IsInd p f' {x | (MulAut.conj g d)⁻¹ * x ∈ N} := by
    rw [hσf]
    exact hf'
  rw [hPin N hN (MulAut.conj g d) (mem_normalizer_set_of_normal N hNn _) (j0 + j1) W D c' hK hD hc' f' hf'',
    hPin N hN d (mem_normalizer_set_of_normal N hNn d) (j0 + j1) W D c hK hD hc f hf,
    tracePullbackInvariant_holds p F φ E m N (j0 + j1) (MulAut.conj g) hσc hσc' (keeps_conj_of_normal N hNn g) hK.1 hcomm
      D hD hDu d (fun x hx => hNn.conj_mem x hx d) c c' hc hc']

theorem traceDistribution_invariant_of_operators (hD1 : D1_Cut p) (hC1 : C1_Cut p) : T4_Cut p := by
  intro F _ _ _ _ _ _ φ E m Q hCA hPin
  refine ⟨?_, fun g => ?_⟩
  · apply invarianceOfCosetIndicators_holds p F Q φ
    intro N0 hN0 hN0n
    obtain ⟨j, W, hK⟩ := hCA.1.2.2.2.2 N0 hN0
    obtain ⟨N, hNo, hNn, hle, hKe⟩ := existsStableOpenNormalSubgroup_holds F φ hCA.1.1 N0 hN0 hN0n (p ^ j)
      (pow_pos (Fact.out : p.Prime).pos j) hK.1
    exact ⟨N, hNo, hle, hKe, fun d f f' hf hf' =>
      cosetInvariantUnderAut_holds p F φ E m Q hD1 hC1 hCA hPin N hNo hNn hKe d f f' hf hf'⟩
  · have e : (fun x => g * x * g⁻¹) = ⇑(MulAut.conj g) :=
      funext fun x => (MulAut.conj_apply g x).symm
    rw [e]
    apply invarianceOfCosetIndicators_holds p F Q (MulAut.conj g)
    intro N0 hN0 hN0n
    refine ⟨N0, hN0, le_rfl, keeps_conj_of_normal N0 hN0n g, fun d f f' hf hf' => ?_⟩
    rw [MulAut.conj_apply] at hf'
    exact cosetInvariantUnderConj_holds p F φ E m Q hD1 hC1 hCA hPin N0 hN0 hN0n g d f f' hf hf'

end
end AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance
