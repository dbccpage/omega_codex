import Gln.AnabelianGeometry.CoveringTowers.Algebra.Factorial
import Gln.AnabelianGeometry.CoveringTowers.Algebra.PowerSeries
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.PowerSeries

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open IsLocalRing Topology

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]

namespace Iwasawa

variable [IsFree p T]

instance instIsDomain : IsDomain (Iwasawa p T) :=
  have : IsDomain (MvPowerSeries (Fin (IsFree.rank p T)) ℤ_[p]) := NoZeroDivisors.to_isDomain _
  (IsFree.isBasis p T).powerSeriesEquiv.symm.toMulEquiv.isDomain

instance instIsNoetherianRing : IsNoetherianRing (Iwasawa p T) :=
  isNoetherianRing_of_ringEquiv _ (IsFree.isBasis p T).powerSeriesEquiv.toRingEquiv

instance isLocalRing_of_isFree : IsLocalRing (Iwasawa p T) :=
  (IsFree.isBasis p T).powerSeriesEquiv.toRingEquiv.isLocalRing

instance instIsRegularLocalRing : IsRegularLocalRing (Iwasawa p T) :=
  have := RegularLocal.mvPowerSeries ℤ_[p] (Fin (IsFree.rank p T))
  .of_ringEquiv (IsFree.isBasis p T).powerSeriesEquiv.toRingEquiv

instance instIsRegularRing : IsRegularRing (Iwasawa p T) := RegularLocal.isRegularRing _

instance instUniqueFactorizationMonoid : UniqueFactorizationMonoid (Iwasawa p T) := RegularLocal.uniqueFactorizationMonoid _

instance isLocalHom_augmentation_of_isFree : IsLocalHom (augmentation p T) :=
  ⟨(IsLocalHom.of_surjective (augmentation p T).toRingHom augmentation_surjective).1⟩

theorem mem_maximalIdeal_iff_dvd {a : Iwasawa p T} :
    a ∈ maximalIdeal (Iwasawa p T) ↔ (p : ℤ_[p]) ∣ augmentation p T a := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
  exact (isUnit_map_iff (augmentation p T) a).not.symm

variable (p T)

theorem maximalIdeal_eq_span_sup :
    maximalIdeal (Iwasawa p T) = Ideal.span {(p : Iwasawa p T)} ⊔ augmentationIdeal p T := by
  ext a
  rw [mem_maximalIdeal_iff_dvd, Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨algebraMap _ _ c, _, sub_augmentation_mem a, by simp [hc, mul_comm]⟩
  · rintro ⟨c, b, hb, rfl⟩
    simp [mem_augmentationIdeal.1 hb]

theorem p_mem_maximalIdeal : (p : Iwasawa p T) ∈ maximalIdeal (Iwasawa p T) :=
  mem_maximalIdeal_iff_dvd.2 (by simp)

theorem augmentationIdeal_lt_maximalIdeal : augmentationIdeal p T < maximalIdeal (Iwasawa p T) :=
  SetLike.lt_iff_le_and_exists.2 ⟨le_maximalIdeal Ideal.IsPrime.ne_top', _, p_mem_maximalIdeal p T,
    by simp [mem_augmentationIdeal, NeZero.ne p]⟩

instance isPrime_span_p : (Ideal.span {(p : Iwasawa p T)}).IsPrime :=
  have : IsDomain (MvPowerSeries (Fin (IsFree.rank p T)) (ZMod p)) := NoZeroDivisors.to_isDomain _
  (IsFree.isBasis p T).ker_reduction ▸ RingHom.ker_isPrime _

theorem prime_p : Prime (p : Iwasawa p T) :=
  (Ideal.span_singleton_prime (NeZero.ne _)).1 inferInstance

instance charP_quotient : CharP (Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)}) p :=
  .quotient _ p (p_mem_maximalIdeal p T)

instance isRegularLocalRing_quotient :
    IsRegularLocalRing (Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)}) :=
  have := RegularLocal.mvPowerSeries (ZMod p) (Fin (IsFree.rank p T))
  .of_ringEquiv (IsFree.isBasis p T).reductionEquiv.symm

instance uniqueFactorizationMonoid_quotient :
    UniqueFactorizationMonoid (Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)}) :=
  RegularLocal.uniqueFactorizationMonoid _

theorem isOpen_maximalIdeal_pow (n : ℕ) :
    IsOpen ((maximalIdeal (Iwasawa p T) ^ n : Ideal _) : Set (Iwasawa p T)) :=
  Ideal.isOpen_pow_of_isMaximal _ n

theorem isAdic : IsAdic (maximalIdeal (Iwasawa p T)) :=
  have ⟨_, _, _⟩ := IsFree.profinite p T
  isAdic_iff.2 ⟨isOpen_maximalIdeal_pow p T, fun _ hs =>
    (eventually_ideal_pow_subset Ideal.IsPrime.ne_top' hs).exists⟩

theorem hasBasis_nhds_zero_maximalIdeal_pow : (𝓝 (0 : Iwasawa p T)).HasBasis (fun _ : ℕ => True)
    fun n => (maximalIdeal (Iwasawa p T) ^ n : Ideal _) :=
  (isAdic p T).hasBasis_nhds_zero

instance finite_quotient_maximalIdeal_pow (n : ℕ) :
    Finite (Iwasawa p T ⧸ maximalIdeal (Iwasawa p T) ^ n) :=
  isOpen_iff_finite_quotient.1 (isOpen_maximalIdeal_pow p T n)

variable {p T}

theorem isAdicComplete {J : Ideal (Iwasawa p T)} (h : J ≠ ⊤) : IsAdicComplete J (Iwasawa p T) := by
  have := IsHausdorff.of_isLocalRing J (Iwasawa p T) h
  suffices IsPrecomplete J (Iwasawa p T) from {}
  refine ⟨fun f hf => ?_⟩
  let C (n : ℕ) := {a | f n ≡ a [SMOD (J ^ n • ⊤ : Submodule (Iwasawa p T) (Iwasawa p T))]}
  have hC (n : ℕ) : IsClosed (C n) := by
    simp only [C, SModEq.sub_mem]
    exact (IsNoetherianRing.isClosed_ideal _).preimage (continuous_sub_left _)
  refine Set.nonempty_iInter.1 (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n a ha => ?_) (fun n => ⟨f n, .rfl⟩) (hC 0).isCompact hC)
  exact (hf n.le_succ).trans (.mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ)) ha)

instance instIsAdicCompleteMaximalIdeal : IsAdicComplete (maximalIdeal (Iwasawa p T)) (Iwasawa p T) :=
  isAdicComplete Ideal.IsPrime.ne_top'

theorem isClosed_submodule {M : Type*} [AddCommGroup M] [Module (Iwasawa p T) M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul (Iwasawa p T) M] [T2Space M] [Module.Finite (Iwasawa p T) M]
    (N : Submodule (Iwasawa p T) M) : IsClosed (N : Set M) :=
  (Submodule.isCompact_of_fg (IsNoetherian.noetherian N)).isClosed

theorem isClosed_ideal (J : Ideal (Iwasawa p T)) : IsClosed (J : Set (Iwasawa p T)) := isClosed_submodule J

theorem isLocalHom_ringHom {T' : Type} [CommGroup T'] [TopologicalSpace T'] [IsFree p T']
    (f : Iwasawa p T →+* Iwasawa p T') : IsLocalHom f :=
  let g := PadicInt.toZMod.comp (augmentation p T').toRingHom
  have := IsLocalHom.of_surjective (g.comp f) (ZMod.ringHom_surjective _)
  isLocalHom_of_comp f g

theorem continuous_ringHom {T' : Type} [CommGroup T'] [TopologicalSpace T'] [IsFree p T']
    (f : Iwasawa p T →+* Iwasawa p T') : Continuous f := by
  have := isLocalHom_ringHom f
  refine continuous_of_tendsto_nhds_zero f (((hasBasis_nhds_zero_maximalIdeal_pow p T).tendsto_iff
    (hasBasis_nhds_zero_maximalIdeal_pow p T')).2 fun n _ => ⟨n, trivial, fun a ha => ?_⟩)
  exact Ideal.le_comap_pow f n (Ideal.pow_right_mono (fun b hb => map_nonunit f b hb) n ha)

end Iwasawa

namespace IsBasis

variable {ι : Type} [DecidableEq ι] [Finite ι] {x : ι → T} (hx : IsBasis p x)

include hx

theorem ringKrullDim_eq : ringKrullDim (Iwasawa p T) = (Nat.card ι + 1 : ℕ) := by
  have := Fintype.ofFinite ι
  rw [← hx.powerSeriesEquiv.toRingEquiv.ringKrullDim,
    (RegularLocal.isRegularSystem_uniformizer ι (PadicInt.irreducible_p (p := p))).ringKrullDim_eq,
    Fintype.card_option, Nat.card_eq_fintype_card]

theorem ringKrullDim_quotient :
    ringKrullDim (Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)}) = Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [hx.reductionEquiv.ringKrullDim, (RegularLocal.isRegularSystem_X ι (ZMod p)).ringKrullDim_eq,
    Nat.card_eq_fintype_card]

theorem height_maximalIdeal [IsLocalRing (Iwasawa p T)] :
    (maximalIdeal (Iwasawa p T)).height = (Nat.card ι + 1 : ℕ) :=
  WithBot.coe_injective (maximalIdeal_height_eq_ringKrullDim.trans hx.ringKrullDim_eq)

variable {y : ι → Iwasawa p T} (hy : Ideal.span (Set.range y) = Iwasawa.augmentationIdeal p T)

include hy

omit [Finite ι] in
theorem isRegularSystem [Fintype ι] [IsLocalRing (Iwasawa p T)] :
    IsRegularSystem fun o : Option ι => o.elim (p : Iwasawa p T) y := by
  have := hx.isFree
  refine ⟨?_, by simp [hx.ringKrullDim_eq]⟩
  rw [Iwasawa.maximalIdeal_eq_span_sup, ← hy, ← Ideal.span_insert, Option.range_eq]
  rfl

theorem isPrime_span_image (s : Set ι) : (Ideal.span (y '' s)).IsPrime := by
  have := hx.isFree
  have := Fintype.ofFinite ι
  simpa [Set.image_image] using (hx.isRegularSystem hy).isPrime (some '' s)

theorem isPrime_span_insert_image (s : Set ι) :
    (Ideal.span (insert (p : Iwasawa p T) (y '' s))).IsPrime := by
  have := hx.isFree
  have := Fintype.ofFinite ι
  simpa [Set.image_insert_eq, Set.image_image] using
    (hx.isRegularSystem hy).isPrime (insert none (some '' s))

theorem notMem_span_insert_image {s : Set ι} {i : ι} (hi : i ∉ s) :
    y i ∉ Ideal.span (insert (p : Iwasawa p T) (y '' s)) := by
  have := hx.isFree
  have := Fintype.ofFinite ι
  simpa [Set.image_insert_eq, Set.image_image] using
    (hx.isRegularSystem hy).notMem_span (s := insert none (some '' s)) (i := some i) (by simpa)

theorem prime_of_span (i : ι) : Prime (y i) := by
  have := hx.isFree
  have := Fintype.ofFinite ι
  exact (hx.isRegularSystem hy).prime (some i)

omit hy in
theorem height_augmentationIdeal : (Iwasawa.augmentationIdeal p T).height = Nat.card ι := by
  have := hx.isFree
  have := Fintype.ofFinite ι
  simpa [← Set.range_comp, Function.comp_def, hx.span_of_sub_one] using
    (hx.isRegularSystem hx.span_of_sub_one).height_span (Finset.univ.map .some)

end IsBasis

end MainClauses.AnabelianReciprocity.Tower
