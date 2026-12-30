import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Free
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Integral
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Local

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open MvPowerSeries MvPowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]

namespace Iwasawa

variable [IsFree p T] {ι : Type}

instance compactSpace_of_isFree : CompactSpace (Iwasawa p T) :=
  have ⟨_, _, _⟩ := IsFree.profinite p T
  inferInstance

instance isTopologicalRing_of_isFree : IsTopologicalRing (Iwasawa p T) :=
  have ⟨_, _, _⟩ := IsFree.profinite p T
  inferInstance

instance isLinearTopology_of_isFree : IsLinearTopology (Iwasawa p T) (Iwasawa p T) :=
  have ⟨_, _, _⟩ := IsFree.profinite p T
  inferInstance

instance nonarchimedeanRing_of_isFree : NonarchimedeanRing (Iwasawa p T) :=
  have ⟨_, _, _⟩ := IsFree.profinite p T
  inferInstance

theorem exists_powerSeriesAlgHom [Finite ι] (y : ι → Iwasawa p T)
    (hy : ∀ i, (p : ℤ_[p]) ∣ augmentation p T (y i)) :
    ∃ f : MvPowerSeries ι ℤ_[p] →ₐ[ℤ_[p]] Iwasawa p T, Continuous f ∧ ∀ i, f (X i) = y i := by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  let _ := IsTopologicalAddGroup.rightUniformSpace (Iwasawa p T)
  have : IsUniformAddGroup (Iwasawa p T) := isUniformAddGroup_of_addCommGroup
  have h : HasEval y := ⟨fun i => tendsto_pow_of_dvd_augmentation (hy i), by simp⟩
  exact ⟨aeval h, continuous_aeval h, fun i => by rw [coe_aeval, eval₂_X]⟩

theorem powerSeriesAlgHom_coe {R : Type*} [CommRing R] [Algebra ℤ_[p] R]
    (f : MvPowerSeries ι ℤ_[p] →ₐ[ℤ_[p]] R) (P : MvPolynomial ι ℤ_[p]) :
    f P = P.aeval fun i => f (X i) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.coe_C, MvPolynomial.aeval_C, c_eq_algebraMap, f.commutes]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem continuous_binomialSeries (i : ι) :
    Continuous fun a : ℤ_[p] => (PowerSeries.binomialSeries ℤ_[p] a).toMvPowerSeries i :=
  continuous_pi fun d => (continuous_finsetSum _ fun n _ =>
    (PadicInt.continuous_choose (n ())).smul continuous_const).congr fun a =>
      (coeff_rename (fun _ => i) (PowerSeries.binomialSeries ℤ_[p] a) d).symm

end Iwasawa

namespace IsBasis

variable {ι : Type} [DecidableEq ι] [Finite ι] {x : ι → T} (hx : IsBasis p x)

include hx

theorem algHom_ext {R : Type*} [Ring R] [Algebra ℤ_[p] R] [TopologicalSpace R] [T2Space R]
    {f g : Iwasawa p T →ₐ[ℤ_[p]] R} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i, f (Iwasawa.of p (x i)) = g (Iwasawa.of p (x i))) : f = g := by
  have := hx.isFree
  have := IsFree.isTopologicalGroup p T
  exact Iwasawa.hom_ext hf hg fun t =>
    hx.induction_on (P := fun t => f (Iwasawa.of p t) = g (Iwasawa.of p t)) t
      (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) h fun _ _ hs ht => by simp [hs, ht]

theorem exists_amiceTransform : ∃ g : Iwasawa p T →ₐ[ℤ_[p]] MvPowerSeries ι ℤ_[p],
    Continuous g ∧ ∀ i, g (Iwasawa.of p (x i)) = 1 + X i := by
  have := hx.isFree
  have := Fintype.ofFinite ι
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  have : CompactSpace (MvPowerSeries ι ℤ_[p]) := Pi.compactSpace
  have : TotallyDisconnectedSpace (MvPowerSeries ι ℤ_[p]) := Pi.totallyDisconnectedSpace
  let χ : T →ₜ* MvPowerSeries ι ℤ_[p] :=
    { toFun t := ∏ i, (PowerSeries.binomialSeries ℤ_[p] (hx.coord i t).toAdd).toMvPowerSeries i
      map_one' := by simp
      map_mul' _ _ := by simp [Finset.prod_mul_distrib]
      continuous_toFun := continuous_finsetProd _ fun i _ =>
        (Iwasawa.continuous_binomialSeries i).comp (continuous_toAdd.comp (hx.coord i).continuous) }
  refine ⟨Iwasawa.lift p χ, Iwasawa.continuous_lift χ, fun i => (Iwasawa.lift_of χ _).trans ?_⟩
  refine (Fintype.prod_eq_single i fun j hj => by simp [hj]).trans ?_
  have := PowerSeries.binomialSeries_nat (R := ℤ_[p]) (A := ℤ_[p]) 1
  rw [Nat.cast_one] at this
  simp [this]

theorem exists_powerSeriesEquiv : ∃ e : MvPowerSeries ι ℤ_[p] ≃ₐ[ℤ_[p]] Iwasawa p T,
    Continuous e ∧ Continuous e.symm ∧ ∀ i, e (X i) = Iwasawa.of p (x i) - 1 := by
  have := hx.isFree
  obtain ⟨f, hf, hX⟩ := Iwasawa.exists_powerSeriesAlgHom (fun i => Iwasawa.of p (x i) - 1) (by simp)
  obtain ⟨g, hg, hof⟩ := hx.exists_amiceTransform
  refine ⟨.ofAlgHom f g (hx.algHom_ext (hf.comp hg) continuous_id (by simp [hX, hof])) ?_, hf, hg, hX⟩
  refine DFunLike.ext' (denseRange_toMvPowerSeries.equalizer (hg.comp hf) continuous_id ?_)
  refine funext fun P => (Iwasawa.powerSeriesAlgHom_coe (g.comp f) P).trans
    (.trans ?_ (Iwasawa.powerSeriesAlgHom_coe (.id _ _) P).symm)
  simp [hX, hof]

def powerSeriesEquiv : MvPowerSeries ι ℤ_[p] ≃ₐ[ℤ_[p]] Iwasawa p T := hx.exists_powerSeriesEquiv.choose

theorem continuous_powerSeriesEquiv : Continuous hx.powerSeriesEquiv :=
  hx.exists_powerSeriesEquiv.choose_spec.1

theorem continuous_powerSeriesEquiv_symm : Continuous hx.powerSeriesEquiv.symm :=
  hx.exists_powerSeriesEquiv.choose_spec.2.1

@[simp]
theorem powerSeriesEquiv_X (i : ι) : hx.powerSeriesEquiv (X i) = Iwasawa.of p (x i) - 1 :=
  hx.exists_powerSeriesEquiv.choose_spec.2.2 i

@[simp]
theorem powerSeriesEquiv_C (c : ℤ_[p]) : hx.powerSeriesEquiv (C c) = algebraMap _ _ c := by
  rw [c_eq_algebraMap, AlgEquiv.commutes]

@[simp]
theorem powerSeriesEquiv_symm_of (i : ι) : hx.powerSeriesEquiv.symm (Iwasawa.of p (x i)) = 1 + X i :=
  hx.powerSeriesEquiv.symm_apply_eq.2 (by simp)

theorem powerSeriesEquiv_coe (f : MvPolynomial ι ℤ_[p]) :
    hx.powerSeriesEquiv f = f.aeval fun i => Iwasawa.of p (x i) - 1 := by
  simpa using Iwasawa.powerSeriesAlgHom_coe hx.powerSeriesEquiv.toAlgHom f

theorem denseRange_aeval :
    DenseRange (MvPolynomial.aeval (R := ℤ_[p]) fun i => Iwasawa.of p (x i) - 1) := by
  simpa only [Function.comp_def, powerSeriesEquiv_coe] using
    hx.powerSeriesEquiv.surjective.denseRange.comp denseRange_toMvPowerSeries
      hx.continuous_powerSeriesEquiv

theorem hasSum_powerSeriesEquiv (f : MvPowerSeries ι ℤ_[p]) :
    HasSum (fun d : ι →₀ ℕ => coeff d f • d.prod fun i n => (Iwasawa.of p (x i) - 1) ^ n)
      (hx.powerSeriesEquiv f) := by
  simpa only [Function.comp_def, ← MvPolynomial.coe_monomial, powerSeriesEquiv_coe,
    MvPolynomial.aeval_monomial, Algebra.smul_def] using
      (hasSum_of_monomials_self f).map hx.powerSeriesEquiv hx.continuous_powerSeriesEquiv

@[simp]
theorem constantCoeff_powerSeriesEquiv_symm (a : Iwasawa p T) :
    constantCoeff (hx.powerSeriesEquiv.symm a) = Iwasawa.augmentation p T a := by
  have := hx.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  let c : MvPowerSeries ι ℤ_[p] →ₐ[ℤ_[p]] ℤ_[p] := ⟨constantCoeff, fun _ => rfl⟩
  have hc (i : ι) : c (X i) = 0 := constantCoeff_X i
  exact congr($(hx.algHom_ext (f := c.comp hx.powerSeriesEquiv.symm.toAlgHom)
    ((continuous_constantCoeff _).comp hx.continuous_powerSeriesEquiv_symm)
    Iwasawa.continuous_augmentation (by simp [hc])) a)

@[simp]
theorem augmentation_powerSeriesEquiv (f : MvPowerSeries ι ℤ_[p]) :
    Iwasawa.augmentation p T (hx.powerSeriesEquiv f) = constantCoeff f := by
  rw [← hx.constantCoeff_powerSeriesEquiv_symm, AlgEquiv.symm_apply_apply]

theorem span_of_sub_one :
    Ideal.span (Set.range fun i => Iwasawa.of p (x i) - 1) = Iwasawa.augmentationIdeal p T := by
  have := hx.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  exact (Iwasawa.augmentationIdeal_eq_span hx.topologicallyGenerates).symm

theorem mem_augmentationIdeal_pow_iff (a : Iwasawa p T) (n : ℕ) :
    a ∈ Iwasawa.augmentationIdeal p T ^ n ↔
      ∀ d : ι →₀ ℕ, d.degree < n → coeff d (hx.powerSeriesEquiv.symm a) = 0 := by
  have := hx.isFree
  have := isNoetherianRing_of_ringEquiv _ hx.powerSeriesEquiv.toRingEquiv
  refine ⟨fun h d hd => coeff_of_lt_order ((Nat.cast_lt.2 hd).trans_le ?_), fun h => ?_⟩
  · clear hd
    induction h using Submodule.pow_induction_on_right' with
    | algebraMap => simp
    | add a b n _ _ ha hb =>
      rw [map_add]
      exact (le_min ha hb).trans min_order_le_add
    | mul_mem n a _ ha b hb =>
      rw [map_mul, Nat.cast_succ]
      exact (add_le_add ha (one_le_order_iff_constCoeff_eq_zero.2
        ((hx.constantCoeff_powerSeriesEquiv_symm b).trans hb))).trans le_order_mul
  · rw [← hx.powerSeriesEquiv.apply_symm_apply a, ← (hx.hasSum_powerSeriesEquiv _).tsum_eq]
    refine tsum_mem (IsNoetherianRing.isClosed_ideal _) fun d => ?_
    obtain hd | hd := lt_or_ge d.degree n
    · simp [h d hd]
    · refine Submodule.smul_of_tower_mem _ _ (Ideal.pow_le_pow_right hd ?_)
      rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Iwasawa.of_sub_one_mem _) _

def reduction : Iwasawa p T →+* MvPowerSeries ι (ZMod p) :=
  (MvPowerSeries.map PadicInt.toZMod).comp hx.powerSeriesEquiv.symm.toRingHom

@[simp]
theorem reduction_of (i : ι) : hx.reduction (Iwasawa.of p (x i)) = 1 + X i := by
  simp [reduction]

theorem reduction_surjective : Function.Surjective hx.reduction :=
  (ZMod.ringHom_surjective PadicInt.toZMod).comp_left.comp hx.powerSeriesEquiv.symm.surjective

theorem reduction_eq_zero_iff (a : Iwasawa p T) : hx.reduction a = 0 ↔ (p : Iwasawa p T) ∣ a := by
  change hx.powerSeriesEquiv.symm a ∈ RingHom.ker (MvPowerSeries.map PadicInt.toZMod) ↔ _
  rw [ker_map_of_fg _ (IsNoetherian.noetherian _), PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
    ← map_dvd_iff hx.powerSeriesEquiv.symm, map_natCast, map_natCast]

theorem ker_reduction : RingHom.ker hx.reduction = Ideal.span {(p : Iwasawa p T)} :=
  Ideal.ext fun a => (hx.reduction_eq_zero_iff a).trans Ideal.mem_span_singleton.symm

def reductionEquiv : Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)} ≃+* MvPowerSeries ι (ZMod p) :=
  (Ideal.quotEquivOfEq hx.ker_reduction.symm).trans
    (RingHom.quotientKerEquivOfSurjective hx.reduction_surjective)

@[simp]
theorem reductionEquiv_mk (a : Iwasawa p T) :
    hx.reductionEquiv (Ideal.Quotient.mk _ a) = hx.reduction a := rfl

end IsBasis

end MainClauses.AnabelianReciprocity.Tower
