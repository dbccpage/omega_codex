import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Cotangent
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Transvection
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

namespace Parameters

open MvPowerSeries

section Curry

variable {α β R : Type} [CommRing R]

def curryFun (F : MvPowerSeries (α ⊕ β) R) : MvPowerSeries β (MvPowerSeries α R) :=
  fun d e => coeff (e.sumElim d) F

@[simp]
theorem coeff_curryFun (F : MvPowerSeries (α ⊕ β) R) (d : β →₀ ℕ) (e : α →₀ ℕ) :
    coeff e (coeff d (curryFun F)) = coeff (e.sumElim d) F := rfl

theorem sumElim_inj {e e' : α →₀ ℕ} {d d' : β →₀ ℕ} : e.sumElim d = e'.sumElim d' ↔ e = e' ∧ d = d' := by
  simp [Finsupp.ext_iff]

theorem curryFun_monomial (d : β →₀ ℕ) (e : α →₀ ℕ) (c : R) :
    curryFun (monomial (e.sumElim d) c) = monomial d (monomial e c) := by
  classical
  ext d' e'
  by_cases h : d' = d <;> simp [coeff_monomial, sumElim_inj, h]

variable (α β R) in
def curry : MvPowerSeries (α ⊕ β) R ≃ₐ[R] MvPowerSeries β (MvPowerSeries α R) where
  toFun := curryFun
  invFun F d := F (Finsupp.sumFinsuppEquivProdFinsupp d).2 (Finsupp.sumFinsuppEquivProdFinsupp d).1
  left_inv F := funext fun d => congrArg F (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d)
  right_inv F := funext₂ fun d e => congrArg (fun z : (α →₀ ℕ) × (β →₀ ℕ) => F z.2 z.1)
    (Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (e, d))
  map_add' _ _ := rfl
  map_mul' F F' := by
    classical
    ext d e
    simp only [coeff_curryFun, coeff_mul, map_sum]
    rw [← Finsupp.image_sumElim_product_antidiagonal, Finset.sum_image, Finset.sum_product_right]
    rintro ⟨⟨_, _⟩, _, _⟩ - ⟨⟨_, _⟩, _, _⟩ -
    simp +contextual [sumElim_inj]
  commutes' c := by simpa [MvPowerSeries.algebraMap_apply] using curryFun_monomial (α := α) (β := β) 0 0 c

theorem curry_X_inl (i : α) : curry α β R (X (.inl i)) = C (X i) := by
  have := curryFun_monomial (β := β) 0 (.single i 1) (1 : R)
  rwa [Finsupp.sumElim_single_zero] at this

theorem curry_X_inr (j : β) : curry α β R (X (.inr j)) = X j := by
  have := curryFun_monomial (α := α) (.single j 1) 0 (1 : R)
  rwa [Finsupp.sumElim_zero_single] at this

end Curry

theorem injective_of_surjective {R : Type} [CommRing R] [IsNoetherianRing R] (f : R →+* R)
    (hf : Function.Surjective f) : Function.Injective f := by
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing R›
    ⟨fun k => RingHom.ker (f ^ k), monotone_nat_of_le_succ fun k a (ha : (f ^ k) a = 0) => by
      rw [RingHom.mem_ker, pow_succ', RingHom.coe_mul, Function.comp_apply, ha, map_zero]⟩
  refine (injective_iff_map_eq_zero f).2 ((hf.iterate k).forall.2 fun a ha => ?_)
  exact (hk (k + 1) k.le_succ).ge ((Function.iterate_succ_apply' f k a).trans ha)

variable {p : ℕ} [Fact p.Prime] {T T' ι : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] [Fintype ι] {y : ι → Iwasawa p T}

theorem algHom_ext {S : Type} [CommRing S] [Algebra ℤ_[p] S] [IsNoetherianRing S] [IsLocalRing S]
    (hy : Ideal.span (Set.range y) = Iwasawa.augmentationIdeal p T) (f g : Iwasawa p T →ₐ[ℤ_[p]] S)
    (hf : ∀ i, ¬IsUnit (f (y i))) (h : ∀ i, f (y i) = g (y i)) (a : Iwasawa p T) : f a = g a := by
  suffices Ideal.span (Set.range fun a => f a - g a) = ⊥ from
    sub_eq_zero.1 (Ideal.span_eq_bot.1 this _ ⟨a, rfl⟩)
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal S) _
    (IsNoetherian.noetherian _) (Ideal.span_le.2 ?_) (IsLocalRing.maximalIdeal_le_jacobson _)
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hy.ge (Iwasawa.sub_augmentation_mem a))
  have : f a - g a = ∑ i, f (y i) • (f (c i) - g (c i)) := by
    have := congrArg (fun b => f b - g b) hc
    simp only [map_sub, AlgHom.commutes, sub_sub_sub_cancel_right, map_sum, map_mul, ← h] at this
    rw [← this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
  simp only [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hf i) (Ideal.subset_span ⟨_, rfl⟩)

theorem constantCoeff_apply (hy : Ideal.span (Set.range y) = Iwasawa.augmentationIdeal p T)
    {e : Iwasawa p T ≃ₐ[ℤ_[p]] MvPowerSeries ι ℤ_[p]} (he : ∀ i, e (y i) = X i) (a : Iwasawa p T) :
    constantCoeff (e a) = Iwasawa.augmentation p T a := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hy.ge (Iwasawa.sub_augmentation_mem a))
  simpa [he, sub_eq_zero, MvPowerSeries.algebraMap_apply] using congr(constantCoeff (e $hc)).symm

variable [DecidableEq ι] {x : ι → T}

theorem span_eq_of_associated (hx : IsBasis p x) (h : ∀ i, Associated (Iwasawa.of p (x i) - 1) (y i)) :
    Ideal.span (Set.range y) = Iwasawa.augmentationIdeal p T := by
  rw [← hx.span_of_sub_one]
  exact le_antisymm
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
      Ideal.mem_of_dvd _ (h i).dvd (Ideal.subset_span ⟨i, rfl⟩)))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun i =>
      Ideal.mem_of_dvd _ (h i).symm.dvd (Ideal.subset_span ⟨i, rfl⟩)))

theorem exists_equiv (hx : IsBasis p x) (hy : Ideal.span (Set.range y) = Iwasawa.augmentationIdeal p T) :
    ∃ e : Iwasawa p T ≃ₐ[ℤ_[p]] MvPowerSeries ι ℤ_[p], ∀ i, e (y i) = X i := by
  have hs : HasSubst fun i => hx.powerSeriesEquiv.symm (y i) := hasSubst_of_constantCoeff_zero fun i =>
    (hx.constantCoeff_powerSeriesEquiv_symm _).trans (hy.le (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨f, hf⟩ : ∃ f : MvPowerSeries ι ℤ_[p] →ₐ[ℤ_[p]] MvPowerSeries ι ℤ_[p],
      ∀ i, f (X i) = hx.powerSeriesEquiv.symm (y i) := ⟨_, substAlgHom_X hs⟩
  have hI : (Ideal.span (Set.range X)).map f.toRingHom = Ideal.span (Set.range X) := by
    have := congrArg (Ideal.map hx.powerSeriesEquiv.symm) (hy.trans hx.span_of_sub_one.symm)
    simpa [Ideal.map_span, ← Set.range_comp, Function.comp_def, hf, hx.powerSeriesEquiv_symm_of] using this
  have hsurj : Function.Surjective f.toRingHom := by
    have : IsHausdorff ((Ideal.span (Set.range X)).map f.toRingHom) (MvPowerSeries ι ℤ_[p]) := by
      rw [hI]
      infer_instance
    refine surjective_of_mk_map_comp_surjective (I := Ideal.span (Set.range X)) _
      (Ideal.Quotient.mk_surjective.forall.2 fun a =>
        ⟨algebraMap ℤ_[p] _ (constantCoeff a), Ideal.Quotient.eq.2 ?_⟩)
    rw [hI, RegularLocal.span_X_eq_ker_constantCoeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes]
    simp [MvPowerSeries.algebraMap_apply]
  exact ⟨hx.powerSeriesEquiv.symm.trans
    (AlgEquiv.ofBijective f ⟨injective_of_surjective _ hsurj, hsurj⟩).symm,
    fun i => by rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq]; exact (hf i).symm⟩

variable (p) in
def standard (i : ι) : Multiplicative (ι → ℤ_[p]) := .ofAdd (Pi.single i 1)

omit [Fintype ι] in
theorem isBasis_standard : IsBasis p (standard p : ι → _) := ⟨.refl _, fun _ => rfl⟩

theorem hasLinearPart (y : Multiplicative (ι → ℤ_[p]) → Iwasawa p (Multiplicative (ι → ℤ_[p])))
    (c : ℤ_[p]) (hy₀ : ∀ t, Iwasawa.augmentation p _ (y t) = 0)
    (hy₁ : ∀ t, Iwasawa.cotangent p _ (y t) = c • PadicModule.of p t)
    {e : Iwasawa p (Multiplicative (ι → ℤ_[p])) ≃ₐ[ℤ_[p]] MvPowerSeries ι ℤ_[p]}
    (he : ∀ i, e (y (standard p i)) = X i) (he₀ : ∀ a, constantCoeff (e a) = Iwasawa.augmentation p _ a)
    (A : Matrix ι ι ℤ_[p]) : HasLinearPart (fun j => e (y (.ofAdd (A *ᵥ Pi.single j 1)))) A := by
  refine fun j => ⟨(he₀ _).trans (hy₀ _), fun i => ?_⟩
  have hsq : ∀ a ∈ Iwasawa.augmentationIdeal p _ ^ 2, coeff (.single i 1) (e a) = 0 := by
    intro a ha
    rw [sq] at ha
    refine Submodule.mul_induction_on ha (fun a ha b hb => ?_) fun a b ha hb => by simp [ha, hb]
    rw [Iwasawa.mem_augmentationIdeal] at ha hb
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, he₀, ha, hb]
  have hsum (v : ι → ℤ_[p]) :
      PadicModule.of p (Multiplicative.ofAdd v) = ∑ k, v k • PadicModule.of p (standard p k) := by
    have := (isBasis_standard (p := p)).prod_powerMap_coord (.ofAdd v)
    simp only [IsBasis.toAdd_coord, isBasis_standard.equiv_eq (e := .refl _) fun _ => rfl] at this
    exact this.symm
  have := hsq (y (.ofAdd (A *ᵥ Pi.single j 1)) - ∑ k, A k j • y (standard p k))
    (Iwasawa.mem_sq_iff_cotangent.2 ⟨by simp [hy₀], by
      rw [map_sub, hy₁, hsum]
      simp [hy₁, Finset.smul_sum, smul_comm c]⟩)
  simpa [he, coeff_X, Finsupp.single_left_inj, sub_eq_zero] using this

variable (p) in
def odd (t : T) : Iwasawa p T := Iwasawa.of p t - Iwasawa.of p t⁻¹

theorem odd_inv (t : T) : odd p t⁻¹ = -odd p t := by simp [odd]

theorem map_odd (f : T →ₜ* T') (t : T) : Iwasawa.map p f (odd p t) = odd p (f t) := by
  simp [odd, Iwasawa.map_of]

theorem augmentation_odd (t : T) : Iwasawa.augmentation p T (odd p t) = 0 := by
  simp [odd, Iwasawa.augmentation_of]

variable [IsFree p T]

theorem cotangent_odd (t : T) : Iwasawa.cotangent p T (odd p t) = (2 : ℤ_[p]) • PadicModule.of p t := by
  rw [odd, map_sub, Iwasawa.cotangent_of, Iwasawa.cotangent_of, two_smul]
  exact sub_neg_eq_add (PadicModule.of p t) (PadicModule.of p t)

theorem associated_odd (hp : 2 < p) (t : T) : Associated (Iwasawa.of p t - 1) (odd p t) := by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  have hu : IsUnit (1 + Iwasawa.of p t⁻¹) := by
    rw [Iwasawa.isUnit_iff_isUnit_augmentation, map_add, map_one, Iwasawa.augmentation_of,
      PadicInt.isUnit_iff, one_add_one_eq_two]
    exact (PadicInt.norm_natCast_eq_one_iff (n := 2)).2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp.ne')
  have : Iwasawa.of p t * Iwasawa.of p t⁻¹ = 1 := by simp [← map_mul]
  exact ⟨hu.unit, by rw [odd, hu.unit_spec]; linear_combination this⟩

theorem associated_odd_powerMap (hp : 2 < p) {m : ℤ_[p]} (hm : IsUnit m) (t : T) :
    Associated (odd p t) (odd p (IsFree.powerMap m t)) := by
  have h (m : ℤ_[p]) (t : T) : Iwasawa.of p t - 1 ∣ Iwasawa.of p (IsFree.powerMap m t) - 1 := by
    simpa using Iwasawa.Rigidity.pow_dvd_of_powerMap_sub m t 1
  obtain ⟨m', hm'⟩ := hm.exists_left_inv
  refine (associated_odd hp t).symm.trans ((associated_of_dvd_dvd (h m t) ?_).trans (associated_odd hp _))
  simpa only [← IsFree.powerMap_mul, hm', IsFree.powerMap_one] using h m' (IsFree.powerMap m t)

end Parameters

end MainClauses.AnabelianReciprocity.Tower.Metabelian
