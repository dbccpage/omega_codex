import Gln.ForMathlib.NumberTheory.RayClassFields.LFunction
import Gln.ForMathlib.NumberTheory.RayClassFields.RealPlace
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Existence.ExistenceTheorem
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.ForMathlib.NumberTheory.HeckeLFunction.EulerProduct
import Gln.ForMathlib.NumberTheory.PrimeIdealTheorem.Psi

open NumberField ClassFieldTheory AlgebraicNumberTheory HeckeCharacter HeckeLFunction Filter
open scoped Topology

namespace Science.RayClassFields

variable {K : Type} [Field K] [NumberField K]

theorem exists_isRayClassField {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra K H) (_ : IsAbelianGalois K H),
      IsRayClassField m H := by
  obtain ⟨H, _, _, _, _, hu, -, hk, -⟩ :=
    existence_theorem K m (rayIdeals m) hm le_rfl (rayIdeals_le_coprimeIdeals m)
  exact ⟨H, _, _, _, _, hu, hk⟩

section Fields

variable {E F : Type} [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
  [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]

theorem IsRayClassField.artinSymbol_eq_iff {m I J : Ideal (𝓞 K)} (h : IsRayClassField m F)
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hI' : IsCoprime I m) (hJ' : IsCoprime J m) :
    artinSymbol F I = artinSymbol F J ↔ (ofIdeal I)⁻¹ * ofIdeal J ∈ rayIdeals m := by
  have hc : (ofIdeal I)⁻¹ * ofIdeal J ∈ coprimeIdeals m :=
    mul_mem (inv_mem ((ofIdeal_mem_coprimeIdeals_iff hI).2 hI')) ((ofIdeal_mem_coprimeIdeals_iff hJ).2 hJ')
  rw [← h.ker, Subgroup.mem_inf, and_iff_left hc, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  rfl

theorem nonempty_algHom_of_ker_le {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hE : UnramifiedOutside E m)
    (hF : UnramifiedOutside F m) (h : (artinMap F).ker ⊓ coprimeIdeals m ≤ (artinMap E).ker) :
    Nonempty (E →ₐ[K] F) := by
  obtain ⟨M, _, _, _, _, _, _, _, _⟩ := exists_isGalois_over (K := K) (L := F) (E := E)
  let jE : E →ₐ[K] M := IsScalarTower.toAlgHom K E M
  let jF : F →ₐ[K] M := IsScalarTower.toAlgHom K F M
  have hfix : ∀ σ : Gal(M/K), (∀ y : F, σ (jF y) = jF y) → ∀ x : E, σ (jE x) = jE x := by
    intro σ hσ x
    obtain ⟨v, -, hv, hvm⟩ := exists_isFrobeniusAbove_of_eventually σ
      (eventually_cofinite_not_asIdeal_dvd m hm)
    have h1 : σ.restrictNormal F = 1 := AlgEquiv.ext fun y =>
      (algebraMap F M).injective ((σ.restrictNormal_commutes F y).trans (hσ y))
    have h2 := (isFrobeniusAbove_iff_frobeniusElement_eq v (hF v hvm) _).1 (hv.restrictNormal (L := F))
    have h3 := (isFrobeniusAbove_iff_frobeniusElement_eq v (hE v hvm) _).1 (hv.restrictNormal (L := E))
    have h4 : artinMap E (ofPrime v) = 1 :=
      h ⟨(artinMap_ofPrime v).trans (h2.trans h1), ofPrime_mem_coprimeIdeals m v hvm⟩
    rw [artinMap_ofPrime, h3] at h4
    have h5 := σ.restrictNormal_commutes E x
    rw [h4] at h5
    exact h5.symm
  have hle : ∀ x : E, jE x ∈ jF.fieldRange := fun x => by
    rw [← IsGalois.fixedField_fixingSubgroup jF.fieldRange, IntermediateField.mem_fixedField_iff]
    exact fun σ hσ => hfix σ (fun y => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ⟨y, rfl⟩) x
  exact ⟨(AlgEquiv.ofInjectiveField jF).symm.toAlgHom.comp (jE.codRestrict jF.range hle)⟩

theorem IsRayClassField.nonempty_algHom {m m' : Ideal (𝓞 K)} (hE : IsRayClassField m' E)
    (hF : IsRayClassField m F) (hm : m ≠ ⊥) (h : m ≤ m') : Nonempty (E →ₐ[K] F) := by
  have hd : m' ∣ m := Ideal.dvd_iff_le.2 h
  refine nonempty_algHom_of_ker_le hm (fun v hv => hE.unramified v fun h' => hv (h'.trans hd))
    hF.unramified ?_
  rw [hF.ker]
  exact (rayIdeals_anti _ _ hd).trans hE.rayIdeals_le_ker

variable (E) in
theorem exists_modulus : ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧
    (∀ v : NonzeroPrime K, v.asIdeal ∣ m ↔ ¬ Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal) ∧
    ∀ f : Ideal (𝓞 K), f ≠ ⊥ → f ≤ m → ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [IsAbelianGalois K F], IsRayClassField f F → Nonempty (E →ₐ[K] F) := by
  obtain ⟨m, hm, hr, hk⟩ := exists_rayIdeals_le_ker_artinMap (K := K) (L := E)
  refine ⟨m, hm, hr, fun f hf hle F _ _ _ _ hF => ?_⟩
  have hd : m ∣ f := Ideal.dvd_iff_le.2 hle
  refine nonempty_algHom_of_ker_le hf (fun v hv => not_not.1 fun h => hv (((hr v).2 h).trans hd))
    hF.unramified ?_
  rw [hF.ker]
  exact (rayIdeals_anti _ _ hd).trans hk

theorem exists_character_descend {m m' : Ideal (𝓞 K)} (hm : m ≠ ⊥) (h : m ≤ m')
    (hE : IsRayClassField m' E) (hF : IsRayClassField m F) (j : E →ₐ[K] F) (χ : Gal(F/K) →* ℂˣ)
    (hχ : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) m → a - 1 ∈ m' → IsTotallyPositive (a : K) →
      χ (artinSymbol F (Ideal.span {a})) = 1) :
    ∃ χ' : Gal(E/K) →* ℂˣ, ∀ (s : Gal(F/K)) (s' : Gal(E/K)), (∀ x, s (j x) = j (s' x)) →
      χ s = χ' s' := by
  have hm' : m' ≠ ⊥ := fun e => hm (le_bot_iff.1 (e ▸ h))
  let _ : Algebra E F := j.toRingHom.toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let r : Gal(F/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hr (s : Gal(F/K)) (x : E) : j (r s x) = s (j x) := s.restrictNormal_commutes E x
  have hker : r.ker ≤ χ.ker := fun s hs => by
    obtain ⟨I, hI, hI', rfl⟩ := exists_artinSymbol_eq F hm s
    have hc := (ofIdeal_mem_coprimeIdeals_iff hI).2 hI'
    have h1 : artinMap E (ofIdeal I) = 1 := AlgEquiv.ext fun x => j.injective <| by
      have := hr (artinSymbol F I) x
      rw [MonoidHom.mem_ker.1 hs] at this
      exact (algHom_artinMap j hF.unramified hc x).trans this.symm
    have h2 : ofIdeal I ∈ rayIdeals m' :=
      hE.ker ▸ ⟨h1, coprimeIdeals_anti _ _ (Ideal.dvd_iff_le.2 h) hc⟩
    obtain ⟨a, ha, ha', hp, rfl⟩ := (ofIdeal_mem_rayIdeals_iff hm' hI).1 h2
    exact hχ a ha hI' ha' hp
  have hsurj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective F
  refine ⟨r.liftOfRightInverse _ (Function.rightInverse_surjInv hsurj) ⟨χ, hker⟩, fun s s' e => ?_⟩
  have e' : r s = s' := AlgEquiv.ext fun x => j.injective ((hr s x).trans (e x))
  rw [← e', MonoidHom.liftOfRightInverse_comp_apply]

end Fields

variable {H : Type} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]

theorem map_artinSymbol_span_eq_conj {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hu : UnramifiedOutside H m)
    (hk : rayIdeals m ≤ (artinMap H).ker) (τ : K →+* ℝ) (w : H →+* ℂ)
    (hw : ∀ x : K, w (algebraMap K H x) = (τ x : ℂ)) {a : 𝓞 K} (ha : a - 1 ∈ m) (hneg : τ a < 0)
    (hpos : ∀ τ' : K →+* ℝ, τ' ≠ τ → 0 < τ' a) (y : H) :
    w (artinSymbol H (Ideal.span {a}) y) = starRingEnd ℂ (w y) := by
  obtain ⟨b, hb1, hbneg, hbpos, hb⟩ := exists_map_artinMap_eq_conj hm hu τ w hw
  have ha0 : a ≠ 0 := fun h => by simp [h] at hneg
  have hb0 : b ≠ 0 := fun h => by simp [h] at hbneg
  have hr := (inv_mul_mem_rayIdeals_iff hm (I := Ideal.span {a}) (J := Ideal.span {b})
    (by simpa using ha0) (by simpa using hb0)).2
    ⟨b, a, hb0, ha0, isCoprime_span_of_sub_one_mem hb1, isCoprime_span_of_sub_one_mem ha,
      by simpa using m.sub_mem hb1 ha, fun φ => by
        by_cases e : φ = τ
        · exact e ▸ mul_pos_of_neg_of_neg hbneg hneg
        · exact mul_pos (hbpos φ e) (hpos φ e), mul_comm _ _⟩
  have h1 := hk hr
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, ofIdeal_span_singleton hb0] at h1
  rw [artinSymbol, h1, hb]

theorem exists_isHeckeCharacter_idealCharacter {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hu : UnramifiedOutside H m)
    (hk : rayIdeals m ≤ (artinMap H).ker) (χ : Gal(H/K) →* ℂˣ) :
    ∃ T : InfinityType K, IsFiniteOrderType T ∧ IsHeckeCharacter m T.eval (idealCharacter m χ) ∧
      ∀ v, T.degree v = 0 ↔ IsEvenAt χ v := by
  have e : idealLift (fun v => χ (frobeniusElement H v)) = χ.comp (artinMap H) :=
    IdealGroup.hom_ext fun v => by rw [idealLift_ofPrime, MonoidHom.comp_apply, artinMap_ofPrime]
  obtain ⟨T, hT, h⟩ := exists_isFiniteOrderType_of_isRayCharacter m hm (fun v => χ (frobeniusElement H v))
    fun d hd => by rw [MonoidHom.mem_ker, e, MonoidHom.comp_apply, hk hd, map_one]
  replace h : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m → (χ (artinSymbol H (Ideal.span {a})) : ℂ) = T.eval a :=
    fun a ha h1 => by rw [← h a ha h1, e, artinSymbol_span ha, MonoidHom.comp_apply]
  refine ⟨T, hT, ⟨fun I h => idealCharacter_of_neg χ fun h' => h h'.2, fun a ha h1 => ?_⟩, fun v => ?_⟩
  · rw [idealCharacter_of_pos χ (by simpa using ha) (isCoprime_span_of_sub_one_mem h1), h a ha h1]
  by_cases hv : v.IsReal
  · obtain ⟨a, ha, h1, hneg, hpos⟩ := exists_sub_one_mem_neg_at hm (InfinitePlace.embedding_of_isReal hv)
    have hc : ∀ w : H →+* ℂ, InfinitePlace.mk (w.comp (algebraMap K H)) = v →
        ComplexEmbedding.IsConj w (artinSymbol H (Ideal.span {a})) := by
      rintro w rfl
      refine RingHom.ext fun y => (map_artinSymbol_span_eq_conj hm hu hk _ w (fun x => ?_) h1 hneg hpos y).symm
      rw [InfinitePlace.embedding_of_isReal_apply,
        InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hv), RingHom.comp_apply]
    rw [← eval_eq_one_iff_of_neg_at hT hv hneg hpos, ← h a ha h1, Units.val_eq_one]
    refine ⟨fun h2 w c hw hwc => hwc.ext (hc w hw) ▸ h2, fun h2 => ?_⟩
    have hw : InfinitePlace.mk ((ComplexEmbedding.lift H v.embedding).comp (algebraMap K H)) = v := by
      rw [ComplexEmbedding.lift_comp_algebraMap, InfinitePlace.mk_embedding]
    exact h2 _ _ hw (hc _ hw)
  · refine iff_of_true (by simp [InfinityType.degree, hv, hT.2 v hv]) fun w c hw hwc => (hv ?_).elim
    exact hw ▸ InfinitePlace.isReal_mk_iff.2 hwc.isReal_comp

theorem apply_one_ne_zero {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {T : InfinityType K} (hT : IsFiniteOrderType T)
    {ψ : Ideal (𝓞 K) →*₀ ℂ} (hψ : IsHeckeCharacter m T.eval ψ) (hne : ∃ J, J ≠ ⊥ ∧ IsCoprime J m ∧ ψ J ≠ 1)
    {L : ℂ → ℂ} (hL : ContinuousAt L 1) (hs : ∀ s : ℂ, 1 < s.re → L s = LSeries (normCoeff ψ) s) : L 1 ≠ 0 := by
  have h := isRayClassCharacter hm hT hψ
  have hp : ψ ≠ HeckeL.principal m := fun e => by
    obtain ⟨J, h0, h1, h2⟩ := hne
    exact h2 (e ▸ if_pos ⟨h0, h1⟩)
  have hc := ((HeckeL.differentiableOn_heckeL hm h hp).differentiableAt (x := 1)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))).continuousAt
  have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto' 1 1 rfl).mono_left nhdsWithin_le_nhds
  rw [tendsto_nhds_unique_of_eventuallyEq (hL.tendsto.comp ht) (hc.tendsto.comp ht)
    (eventually_nhdsWithin_of_forall fun s (h1 : 1 < s) =>
      (hs s h1).trans (HeckeL.heckeL_eq_lSeries hm h h1).symm)]
  exact PrimeIdealTheorem.heckeL_ne_zero hm h hp le_rfl

theorem exists_entire_analyticOrderAt_zero {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {T : InfinityType K}
    (hT : IsFiniteOrderType T) {ψ : Ideal (𝓞 K) →*₀ ℂ} (hψ : IsHeckeCharacter m T.eval ψ)
    (hp : IsConductor m T.eval ψ) (hne : ∃ J, J ≠ ⊥ ∧ IsCoprime J m ∧ ψ J ≠ 1) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → L s = LSeries (normCoeff ψ) s) ∧
      analyticOrderAt L 0 = Nat.card {w // T.degree w = 0} := by
  obtain ⟨Λ, Λ', c, W, hΛ, hΛ', hfe, hW, hc, -⟩ := hecke_functional_equation K m T ψ hm hT.isNormalized hψ hp
  obtain ⟨J, hJ0, hJ, hJ1⟩ := hne
  obtain rfl : c = 0 := by
    by_contra h
    exact hJ1 (hc.1 h J hJ0)
  have h1 := apply_one_ne_zero hm (T := T.neg)
    ⟨by simp [InfinityType.neg, hT.1], fun w h => by simp [InfinityType.neg, hT.2 w h]⟩
    (isHeckeCharacter_conjChar hψ)
    ⟨J, hJ0, hJ, fun h => hJ1 ((map_eq_one_iff (starRingEnd ℂ) (RingHom.injective _)).1 h)⟩
    ((hΛ'.nice.diff.fun_mul (differentiable_level_cpow hm)).fun_mul
      T.neg.differentiable_inv_gammaFactor).continuous.continuousAt
    fun s => eq_LSeries_of_isCompletion hm hΛ'
  have h0 : Λ 0 ≠ 0 := by
    rw [hfe, sub_zero]
    exact mul_ne_zero (norm_ne_zero_iff.1 (hW ▸ one_ne_zero)) (left_ne_zero_of_mul (left_ne_zero_of_mul h1))
  obtain ⟨h, hd, hh0, hγ⟩ := exists_inv_gammaFactor_eq_pow_mul hT
  have hF : Differentiable ℂ fun s : ℂ => Λ s * ((level m : ℂ) ^ (s / 2))⁻¹ * h s :=
    (hΛ.nice.diff.mul (differentiable_level_cpow hm)).mul hd
  have hL := (differentiable_pow (Nat.card {w // T.degree w = 0})).fun_mul hF
  refine ⟨_, hL, fun s hs => ?_, (hL.analyticAt 0).analyticOrderAt_eq_natCast.2
    ⟨_, hF.analyticAt 0, by simp [h0, hh0], .of_forall fun s => by simp⟩⟩
  rw [← eq_LSeries_of_isCompletion hm hΛ hs, hγ]
  ring

private theorem simple_zero {L : ℂ → ℂ} (hL : Differentiable ℂ L) {n : ℕ} (h : analyticOrderAt L 0 = n)
    (hn : n = 1) : L 0 = 0 ∧ deriv L 0 ≠ 0 := by
  simpa [hn] using (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL.analyticAt 0)).1 h

theorem exists_entire_deriv_zero_ne_zero {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {T : InfinityType K}
    (hT : IsFiniteOrderType T) {ψ : Ideal (𝓞 K) →*₀ ℂ} (hψ : IsHeckeCharacter m T.eval ψ)
    (hp : IsConductor m T.eval ψ) (hne : ∃ J, J ≠ ⊥ ∧ IsCoprime J m ∧ ψ J ≠ 1)
    (w₀ : InfinitePlace K) (hw : ∀ w, T.degree w = 0 ↔ w = w₀) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → L s = LSeries (normCoeff ψ) s) ∧
      L 0 = 0 ∧ deriv L 0 ≠ 0 := by
  obtain ⟨L, hL, hs, h⟩ := exists_entire_analyticOrderAt_zero hm hT hψ hp hne
  exact ⟨L, hL, hs, simple_zero hL h (by simp [hw])⟩

theorem exists_entire_of_primitive {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hu : UnramifiedOutside H m)
    (hk : rayIdeals m ≤ (artinMap H).ker) {χ : Gal(H/K) →* ℂˣ} (hχ : χ ≠ 1)
    (hprim : ∀ m' : Ideal (𝓞 K), m ≤ m' → (∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) m → a - 1 ∈ m' →
      IsTotallyPositive (a : K) → χ (artinSymbol H (Ideal.span {a})) = 1) → m' = m) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m} =>
        (χ (artinSymbol H I) : ℂ) * (Ideal.absNorm I.1 : ℂ) ^ (-s)) (L s)) ∧
      analyticOrderAt L 0 = Nat.card {v // IsEvenAt χ v} := by
  obtain ⟨T, hT, hψ, hv⟩ := exists_isHeckeCharacter_idealCharacter hm hu hk χ
  obtain ⟨L, hL, hs, h0⟩ := exists_entire_analyticOrderAt_zero hm hT hψ
    (fun m' hm' h => hprim m' hm' fun a h0 ha ha' hpos => by
      have := h a h0 ha ha'
      rwa [idealCharacter_of_pos χ (by simpa using h0) ha, hT.eval_eq_one_of_isTotallyPositive T _ hpos,
        Units.val_eq_one] at this)
    (by
      obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 hχ
      obtain ⟨I, hI, hI', rfl⟩ := exists_artinSymbol_eq H hm s
      exact ⟨I, hI, hI', by rwa [idealCharacter_of_pos χ hI hI', Ne, Units.val_eq_one]⟩)
  refine ⟨L, hL, fun s h => ?_, by simpa only [hv] using h0⟩
  have h2 := (hasSum_LSeries_normCoeff _
    (norm_apply_le_one_of_infinityType hm hψ) s h).2
  rw [← hs s h, ← hasSum_subtype_iff_of_support_subset
    (s := {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ IsCoprime I m}) fun I hI => by
      by_contra h'
      exact hI (by simp only [idealCharacter_of_neg χ h', zero_mul])] at h2
  refine h2.congr_fun fun I => ?_
  simp only [Function.comp, idealCharacter_of_pos χ I.2.1 I.2.2]

theorem exists_entire_of_odd_of_primitive {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hH : IsRayClassField m H)
    {τ : K →+* ℝ} (hτ : ∀ τ' : K →+* ℝ, τ' = τ) (h1 : InfinitePlace.nrComplexPlaces K = 1)
    (χ : Gal(H/K) →* ℂˣ) (w : H →+* ℂ) (hw : ∀ x : K, w (algebraMap K H x) = (τ x : ℂ))
    (c : Gal(H/K)) (hc : ∀ y, w (c y) = starRingEnd ℂ (w y)) (hodd : χ c = -1)
    (hprim : ∀ m' : Ideal (𝓞 K), m ≤ m' → (∀ a : 𝓞 K, IsCoprime (Ideal.span {a}) m → a - 1 ∈ m' →
      0 < τ a → χ (artinSymbol H (Ideal.span {a})) = 1) → m' = m) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m} =>
        (χ (artinSymbol H I) : ℂ) * (Ideal.absNorm I.1 : ℂ) ^ (-s)) (L s)) ∧
      L 0 = 0 ∧ deriv L 0 ≠ 0 := by
  classical
  have h2 : χ c ≠ 1 := fun h => by norm_num [hodd, Units.ext_iff] at h
  obtain ⟨L, hL, hs, h⟩ := exists_entire_of_primitive hm hH.unramified hH.rayIdeals_le_ker
    (χ := χ) (fun e => h2 (by rw [e, MonoidHom.one_apply])) fun m' hm' h => hprim m' hm' fun a ha ha' hpos =>
      h a (fun e => by simp [e] at hpos) ha ha' fun φ => hτ φ ▸ hpos
  refine ⟨L, hL, hs, simple_zero hL h ?_⟩
  rw [← h1, InfinitePlace.nrComplexPlaces, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ⟨fun h => ?_, fun h w c hw hc => ?_⟩)
  · refine InfinitePlace.not_isReal_iff_isComplex.1 fun hv => h2 (h w c ?_ (RingHom.ext fun y => (hc y).symm))
    rw [← v.mk_embedding]
    exact congrArg _ (RingHom.ext fun x => by
      rw [RingHom.comp_apply, hw, ← hτ (InfinitePlace.embedding_of_isReal hv), InfinitePlace.embedding_of_isReal_apply])
  · exact absurd (hw ▸ InfinitePlace.isReal_mk_iff.2 hc.isReal_comp) (InfinitePlace.not_isReal_iff_isComplex.2 h)

end Science.RayClassFields
