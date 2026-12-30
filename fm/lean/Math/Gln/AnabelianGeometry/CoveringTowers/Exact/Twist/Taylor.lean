import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Characters

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Taylor

open Filter MvPowerSeries TensorProduct

theorem tensor_eq_zero {R K M J : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup K] [Module R K] [Module.IsTorsionFree R K] [AddCommGroup M] [Module R M]
    (ℓ : J → M → R) (hℓ : ∀ m, (∀ j, ℓ j m = 0) → m = 0) (f : J → K ⊗[R] M →+ K)
    (hf : ∀ j k m, f j (k ⊗ₜ m) = ℓ j m • k) {x : K ⊗[R] M} (hx : ∀ j, f j x = 0) : x = 0 := by
  obtain ⟨K', _, h⟩ := exists_finite_submodule_left_of_setFinite {x} (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := h rfl
  have b := Module.Free.chooseBasis R K'
  obtain ⟨c, rfl⟩ := eq_repr_basis_left b y
  simp only [Finsupp.sum, map_sum, LinearMap.rTensor_tmul, hf] at hx ⊢
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hℓ (c i) fun j => linearIndependent_iff'.1 (b.linearIndependent.map' _ K'.ker_subtype) _ _
    (hx j) i hi, tmul_zero]

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]

variable (p) in
theorem isTorsionFree_padicAlgCl : Module.IsTorsionFree ℤ_[p] (PadicAlgCl p) :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (Iwasawa.algebraMap_padicAlgCl_injective p)

def value (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)) :
    PadicAlgCl p ⊗[ℤ_[p]] Iwasawa p T →ₐ[PadicAlgCl p] PadicAlgCl p :=
  AlgHom.liftEquiv _ _ _ _ (Iwasawa.eval p χ hχ)

@[simp]
theorem value_tmul (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)) (k : PadicAlgCl p)
    (a : Iwasawa p T) : value χ hχ (k ⊗ₜ a) = k * Iwasawa.eval p χ hχ a := rfl

def IsIwasawaFunction (f : (T →* PadicAlgCl p) → PadicAlgCl p) : Prop :=
  ∃ a, ∀ χ hχ, value χ hχ a = f χ

variable [IsFree p T]

theorem eq_zero_of_value {a : PadicAlgCl p ⊗[ℤ_[p]] Iwasawa p T} (h : ∀ χ hχ, value χ hχ a = 0) :
    a = 0 := by
  obtain ⟨_, _, -⟩ := IsFree.profinite p T
  have := isTorsionFree_padicAlgCl p
  have (N : OpenNormalSubgroup T) := @Fintype.ofFinite _ (Iwasawa.finite_characters p (T ⧸ N.toSubgroup))
  refine tensor_eq_zero (J := Σ N : OpenNormalSubgroup T, T ⧸ N.toSubgroup)
    (fun j m => (j.1.toSubgroup.index : ℤ_[p]) * (Iwasawa.proj p j.1 m).coeff j.2)
    (fun m hm => Iwasawa.ext fun N => ?_)
    (fun j => .mk' (fun a => ∑ χ : T ⧸ j.1.toSubgroup →* PadicAlgCl p,
      χ j.2⁻¹ * value _ (Iwasawa.isOpen_ker_comp_mk j.1 χ) a) fun _ _ => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]) (fun j k m => ?_) fun j => ?_
  · ext x
    simpa [Subgroup.index_ne_zero_of_finite] using hm ⟨N, x⟩
  · rw [Algebra.smul_def, map_mul, map_natCast, ← Iwasawa.finsum_mul_eval, finsum_eq_sum_of_fintype,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ => by rw [value_tmul]; ring
  · exact Finset.sum_eq_zero fun χ _ => by rw [h, mul_zero]

variable (p T) in
def series : PadicAlgCl p ⊗[ℤ_[p]] Iwasawa p T →ₐ[PadicAlgCl p]
    MvPowerSeries (Fin (IsFree.rank p T)) (PadicAlgCl p) :=
  AlgHom.liftEquiv _ _ _ _ <| (mapAlgHom (Algebra.ofId ℤ_[p] (PadicAlgCl p))).comp
    (IsFree.isBasis p T).powerSeriesEquiv.symm.toAlgHom

theorem series_tmul (k : PadicAlgCl p) (a : Iwasawa p T) : series p T (k ⊗ₜ a) =
    k • MvPowerSeries.map (algebraMap ℤ_[p] (PadicAlgCl p))
      ((IsFree.isBasis p T).powerSeriesEquiv.symm a) := rfl

theorem series_injective : Function.Injective (series p T) := by
  have := isTorsionFree_padicAlgCl p
  refine (injective_iff_map_eq_zero _).2 fun a ha => tensor_eq_zero
    (fun d m => coeff d ((IsFree.isBasis p T).powerSeriesEquiv.symm m))
    (fun m hm => EmbeddingLike.map_eq_zero_iff.1 (MvPowerSeries.ext hm))
    (fun d => .mk' (fun a => coeff d (series p T a)) (by simp)) (fun d k m => ?_) (by simp [ha])
  rw [AddMonoidHom.mk'_apply, series_tmul, coeff_smul, coeff_map, Algebra.smul_def, mul_comm]

theorem constantCoeff_series (a : PadicAlgCl p ⊗[ℤ_[p]] Iwasawa p T) :
    constantCoeff (series p T a) = value 1 (by simp) a := by
  induction a with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul k a => simp [series_tmul, Iwasawa.eval_trivial, IsBasis.constantCoeff_powerSeriesEquiv_symm]

theorem eq_of_eventually [Nontrivial T] {a b : PadicAlgCl p ⊗[ℤ_[p]] Iwasawa p T}
    (h : ∀ᶠ χ in cofinite, ∀ hχ, value χ hχ a = value χ hχ b) : a = b := by
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  obtain ⟨i, -⟩ := not_forall.1 (mt (IsFree.isBasis p T).ext_coord ht)
  have hS := eventually_cofinite.1 h
  have := congrArg (series p T) <| eq_zero_of_value (a := (a - b) * ∏ χ ∈ hS.toFinset,
    (1 ⊗ₜ Iwasawa.of p (IsFree.basis p T i) - χ (IsFree.basis p T i) ⊗ₜ 1)) fun χ hχ => by
      rw [map_mul, map_prod, map_sub, mul_eq_zero, sub_eq_zero, or_iff_not_imp_left]
      exact fun hne => Finset.prod_eq_zero (hS.mem_toFinset.2 fun h => hne (h hχ)) (by simp)
  rw [map_mul, map_prod, map_sub, map_zero, mul_eq_zero, sub_eq_zero] at this
  refine series_injective (this.resolve_right (Finset.prod_ne_zero_iff.2 fun χ _ h0 => ?_))
  simpa [series_tmul, IsBasis.powerSeriesEquiv_symm_of, coeff_one] using
    congrArg (coeff (Finsupp.single i 1)) h0

theorem exists_substitution (σ : T →ₜ* T) :
    ∃ τ : MvPowerSeries (Fin (IsFree.rank p T)) (PadicAlgCl p) →ₐ[PadicAlgCl p]
        MvPowerSeries (Fin (IsFree.rank p T)) (PadicAlgCl p),
      (∀ f, constantCoeff (τ f) = constantCoeff f) ∧ ∀ a b,
        (∀ χ hχ, value χ hχ b = value _ (Iwasawa.isOpen_ker_comp hχ σ) a) →
          series p T b = τ (series p T a) := by
  let e := (IsFree.isBasis p T).powerSeriesEquiv
  let y i := e.symm (Iwasawa.of p (σ (IsFree.basis p T i))) - 1
  have hy i : constantCoeff (y i) = 0 := by simp [y, e, IsBasis.constantCoeff_powerSeriesEquiv_symm]
  have hy' i : constantCoeff ((y i).map (algebraMap ℤ_[p] (PadicAlgCl p))) = 0 := by simp [hy]
  have hs := hasSubst_of_constantCoeff_zero hy
  have hs' := hasSubst_of_constantCoeff_zero hy'
  have hσ : Iwasawa.map p σ = e.toAlgHom.comp ((substAlgHom hs).comp e.symm.toAlgHom) :=
    (IsFree.isBasis p T).algHom_ext (Iwasawa.continuous_ringHom (AlgHom.toRingHom _))
      (Iwasawa.continuous_ringHom (AlgHom.toRingHom _)) fun i => by
        change _ = e (substAlgHom hs (e.symm _))
        rw [IsBasis.powerSeriesEquiv_symm_of, map_add, map_one, substAlgHom_X, add_sub_cancel,
          e.apply_symm_apply, Iwasawa.map_of]
  refine ⟨substAlgHom hs', fun f => ?_, fun a b h => ?_⟩
  · have := constantCoeff_subst_eq_zero hs' hy' (f := f - constantCoeff f • 1) (by simp)
    rw [← substAlgHom_apply hs', map_sub, map_smul, map_one] at this
    simpa [sub_eq_zero] using this
  obtain rfl : b = (Iwasawa.map p σ).toLinearMap.lTensor _ a := by
    refine sub_eq_zero.1 (eq_zero_of_value fun χ hχ => ?_)
    rw [map_sub, h, sub_eq_zero]
    clear h
    induction a with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul k a => exact congrArg (k * ·) (Iwasawa.eval_map χ hχ σ a).symm
  clear h
  induction a with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul k a =>
    rw [LinearMap.lTensor_tmul, series_tmul, series_tmul, map_smul, substAlgHom_apply, ← map_subst hs, hσ]
    simp [e]

variable [Nontrivial T] {C : Type*} [Group C] {L : Subgroup C}

theorem exists_ratio {v w : C → PadicAlgCl p ⊗[ℤ_[p]] Iwasawa p T}
    (hw : ∀ c, ∃ l ∈ L, series p T (w (c * l)) ≠ 0)
    (hpow : ∀ c, ∃ j ≠ 0, IsUnit (series p T (w (c ^ j))))
    (h : ∀ᶠ χ in cofinite, ∀ hχ, ∃ ψ : C →* PadicAlgCl p, (∀ l ∈ L, ψ l = 1) ∧
      ∀ c, value χ hχ (v c) = ψ c * value χ hχ (w c)) :
    ∃ κ : C →* MvPowerSeries (Fin (IsFree.rank p T)) (PadicAlgCl p), (∀ l ∈ L, κ l = 1) ∧
      ∀ c, series p T (v c) = κ c * series p T (w c) := by
  have := RegularLocal.mvPowerSeries (PadicAlgCl p) (Fin (IsFree.rank p T))
  have := RegularLocal.isDomain (MvPowerSeries (Fin (IsFree.rank p T)) (PadicAlgCl p))
  have := RegularLocal.uniqueFactorizationMonoid (MvPowerSeries (Fin (IsFree.rank p T)) (PadicAlgCl p))
  have key a b (H : ∀ χ hχ (ψ : C →* PadicAlgCl p), (∀ l ∈ L, ψ l = 1) →
      (∀ c, value χ hχ (v c) = ψ c * value χ hχ (w c)) → value χ hχ a = value χ hχ b) :
      series p T a = series p T b :=
    congrArg _ (eq_of_eventually (h.mono fun χ h hχ => (h hχ).elim fun ψ h => H χ hχ ψ h.1 h.2))
  have hdvd c : series p T (w c) ∣ series p T (v c) := by
    obtain ⟨j, hj, hu⟩ := hpow c
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff hj, ← hu.dvd_mul_right]
    use series p T (v (c ^ j))
    simp only [← map_pow, ← map_mul]
    exact key _ _ fun χ hχ ψ _ h => by simp only [map_mul, map_pow, h]; ring
  choose q hq using hdvd
  choose l hl hne using hw
  have hone x (hx : x ∈ L) : q (x * l x) = 1 := mul_left_cancel₀ (hne x) <| by
    rw [← hq, mul_one]
    exact key _ _ fun χ hχ ψ hL h => by rw [h, hL _ (mul_mem hx (hl x)), one_mul]
  refine ⟨⟨⟨fun c => q (c * l c), hone 1 L.one_mem⟩, fun a b => ?_⟩, hone, fun c => ?_⟩
  · have := key (w (a * l a) * w (b * l b) * v (a * b * l (a * b)))
      (v (a * l a) * v (b * l b) * w (a * b * l (a * b))) fun χ hχ ψ hL h => by
        simp only [map_mul, h, hL _ (hl _)]; ring
    simp only [map_mul, hq] at this
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hne a) (hne b)) (hne (a * b)))
      (by linear_combination this)
  · have := key (w (c * l c) * v c) (v (c * l c) * w c) fun χ hχ ψ hL h => by
      simp only [map_mul, h, hL _ (hl _)]; ring
    rw [map_mul, map_mul, hq (c * l c), mul_assoc] at this
    exact mul_left_cancel₀ (hne c) this

theorem exists_character {v w : C → (T →* PadicAlgCl p) → PadicAlgCl p}
    (hv : ∀ c, IsIwasawaFunction (v c)) (hw : ∀ c, IsIwasawaFunction (w c))
    (hpow : ∀ c, ∃ j ≠ 0, w (c ^ j) 1 ≠ 0)
    (h : ∀ᶠ χ : T →* PadicAlgCl p in cofinite, IsOpen (χ.ker : Set T) →
      (∀ c, ∃ l ∈ L, w (c * l) χ ≠ 0) ∧
        ∃ ψ : C →* PadicAlgCl p, (∀ l ∈ L, ψ l = 1) ∧ ∀ c, v c χ = ψ c * w c χ) :
    ∃ κ : C →* PadicAlgCl p, (∀ c, v c 1 = κ c * w c 1) ∧
      ∀ (α : C →* C) (σ : T →ₜ* T), (∀ l ∈ L, α l ∈ L) →
        (∀ c (χ : T →* PadicAlgCl p), IsOpen (χ.ker : Set T) →
          v c χ = v (α c) (χ.comp σ.toMonoidHom) ∧ w c χ = w (α c) (χ.comp σ.toMonoidHom)) →
        ∀ c, κ (α c) = κ c := by
  choose a ha using hv
  choose b hb using hw
  have hne c : ∃ l ∈ L, series p T (b (c * l)) ≠ 0 := by
    by_contra! h0
    have := eq_of_eventually (a := 0) (b := 1) <| h.mono fun χ h hχ => by
      obtain ⟨l, hl, h⟩ := (h hχ).1 c
      rw [← hb _ χ hχ, (map_eq_zero_iff _ series_injective).1 (h0 l hl)] at h
      exact (h (map_zero _)).elim
    simpa using congrArg (series p T) this
  obtain ⟨κ, hL, hκ⟩ := exists_ratio (v := a) hne
    (by simpa only [isUnit_iff_constantCoeff, constantCoeff_series, hb, isUnit_iff_ne_zero] using hpow)
    (h.mono fun χ h hχ => by simpa only [ha, hb] using (h hχ).2)
  refine ⟨constantCoeff.toMonoidHom.comp κ, fun c => ?_, fun α σ hα hσ c => ?_⟩
  · simpa [constantCoeff_series, ha, hb] using congrArg constantCoeff (hκ c)
  obtain ⟨τ, hτ₀, hτ⟩ := exists_substitution (p := p) σ
  obtain ⟨l, hl, hne⟩ := hne c
  have := hτ (a (α (c * l))) (a (c * l)) fun χ hχ => by rw [ha, ha, (hσ _ χ hχ).1]
  rw [hκ, hκ, map_mul τ, ← hτ _ (b (c * l)) fun χ hχ => by rw [hb, hb, (hσ _ χ hχ).2]] at this
  simpa [hτ₀, hL l hl, hL _ (hα l hl)] using congrArg constantCoeff (mul_right_cancel₀ hne this).symm

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Taylor
