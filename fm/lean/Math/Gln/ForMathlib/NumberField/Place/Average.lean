import Gln.ForMathlib.NumberField.Place.Basic

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace Place

theorem finsum_eq {M : Type*} [AddCommMonoid M] {f : Place K → M} (hf : HasFiniteSupport f) :
    ∑ᶠ w, f w = ∑ v, f (infinite v) + ∑ᶠ v, f (finite v) := by
  have compl : (Set.range infinite)ᶜ = Set.range (finite (K := K)) := by ext (v | v) <;> simp
  rw [← finsum_mem_univ, ← Set.union_compl_self (Set.range infinite),
    finsum_mem_union' disjoint_compl_right (hf.inter_of_right _) (hf.inter_of_right _), compl,
    finsum_mem_range fun _ _ ↦ infinite.inj, finsum_mem_range fun _ _ ↦ finite.inj,
    finsum_eq_sum_of_fintype]

theorem hasFiniteSupport_iff_comp_finite {M : Type*} [Zero M] {f : Place K → M} :
    HasFiniteSupport f ↔ HasFiniteSupport fun v ↦ f (finite v) := by
  refine ⟨fun hf ↦ Set.Finite.preimage (fun _ _ _ _ ↦ finite.inj) hf, fun hf ↦ ?_⟩
  refine ((Set.finite_range infinite).union (Set.Finite.image finite hf)).subset ?_
  rintro (v | v) hv
  · exact .inl ⟨v, rfl⟩
  · exact .inr ⟨v, hv, rfl⟩

@[fun_prop] theorem hasFiniteSupport_log_abs (x : K) :
    HasFiniteSupport fun w : Place K ↦ log (w.abs x) := by
  rw [hasFiniteSupport_iff_comp_finite]
  simp only [log_abs_finite]
  fun_prop (disch := simp)

@[fun_prop] theorem hasFiniteSupport_posLog_abs (x : K) :
    HasFiniteSupport fun w : Place K ↦ log⁺ (w.abs x) := by
  simp only [posLog_apply]
  fun_prop

@[fun_prop] theorem hasFiniteSupport_log_iSup_abs {ι : Type*} [Finite ι] (x : ι → K) :
    HasFiniteSupport fun w : Place K ↦ log (⨆ i, w.abs (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp [HasFiniteSupport]
  refine (Set.finite_iUnion fun i ↦ hasFiniteSupport_log_abs (x i)).subset fun w hw ↦ ?_
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  exact Set.mem_iUnion.mpr ⟨i, by rwa [mem_support, hi]⟩

@[fun_prop] theorem hasFiniteSupport_posLog_iSup_abs {ι : Type*} [Finite ι] (x : ι → K) :
    HasFiniteSupport fun w : Place K ↦ log⁺ (⨆ i, w.abs (x i)) := by
  simp only [posLog_apply]
  fun_prop

@[fun_prop] theorem hasFiniteSupport_arch : HasFiniteSupport fun w : Place K ↦ (w.arch : ℝ) := by
  rw [hasFiniteSupport_iff_comp_finite]
  simp [HasFiniteSupport]

theorem hasFiniteSupport_comp_under (L : Type*) [Field L] [NumberField L] [Algebra K L]
    {M : Type*} [Zero M] {f : Place K → M} (hf : HasFiniteSupport f) :
    HasFiniteSupport fun w : Place L ↦ f (w.under K) :=
  hasFiniteSupport_iff_comp_finite.2
    (finite_preimage_under L (hasFiniteSupport_iff_comp_finite.1 hf))

end Place

noncomputable def placeAverage (f : Place K → ℝ) : ℝ := ∑ᶠ w, w.weight * f w

variable {f g : Place K → ℝ}

@[simp] theorem placeAverage_zero : placeAverage (fun _ : Place K ↦ 0) = 0 := by
  simp [placeAverage]

theorem placeAverage_add (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w + g w) = placeAverage f + placeAverage g := by
  simp only [placeAverage, mul_add]
  exact finsum_add_distrib (by fun_prop) (by fun_prop)

theorem placeAverage_sub (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w - g w) = placeAverage f - placeAverage g := by
  simp only [placeAverage, mul_sub]
  exact finsum_sub_distrib (by fun_prop) (by fun_prop)

@[simp] theorem placeAverage_neg : placeAverage (fun w ↦ -f w) = -placeAverage f := by
  simp only [placeAverage, mul_neg, finsum_neg_distrib]

@[simp] theorem placeAverage_const_mul (c : ℝ) :
    placeAverage (fun w ↦ c * f w) = c * placeAverage f := by
  simp only [placeAverage, mul_finsum, mul_left_comm]

theorem placeAverage_sum {ι : Type*} {s : Finset ι} {f : ι → Place K → ℝ}
    (hf : ∀ i ∈ s, HasFiniteSupport (f i) := by fun_prop) :
    placeAverage (fun w ↦ ∑ i ∈ s, f i w) = ∑ i ∈ s, placeAverage (f i) := by
  simp only [placeAverage, Finset.mul_sum]
  exact finsum_sum_comm s _ fun i hi ↦ (hf i hi).mul_right _

theorem placeAverage_mono (hfg : ∀ w, f w ≤ g w) (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) : placeAverage f ≤ placeAverage g :=
  finsum_le_finsum (by fun_prop) (by fun_prop) fun w ↦
    mul_le_mul_of_nonneg_left (hfg w) w.weight_pos.le

theorem placeAverage_nonneg (hf : ∀ w, 0 ≤ f w) : 0 ≤ placeAverage f :=
  finsum_nonneg fun w ↦ mul_nonneg w.weight_pos.le (hf w)

theorem le_finrank_mul_placeAverage (nonneg : ∀ w, 0 ≤ f w) (w : Place K)
    (hf : HasFiniteSupport f := by fun_prop) : f w ≤ finrank ℚ K * placeAverage f := by
  rw [← inv_mul_le_iff₀ (mod_cast finrank_pos)]
  calc (finrank ℚ K : ℝ)⁻¹ * f w ≤ w.weight * f w := by
        grw [w.inv_finrank_le_weight]
        exact nonneg w
    _ ≤ placeAverage f :=
        single_le_finsum w (by fun_prop) fun v ↦ mul_nonneg v.weight_pos.le (nonneg v)

theorem placeAverage_eq_sum {T : Finset (Place K)} (hT : ∀ w ∉ T, f w = 0) :
    placeAverage f = ∑ w ∈ T, w.weight * f w :=
  finsum_eq_sum_of_support_subset _ <| support_subset_iff'.mpr fun w hw ↦ by simp [hT w hw]

section Divisor

variable {b : HeightOneSpectrum (𝓞 K) → ℝ}

variable (b) in
noncomputable def Place.divisorSize : Place K → ℝ
  | infinite _ => 0
  | finite v => b v * (finite v).valueGroupStep

@[simp] theorem Place.divisorSize_infinite (v) : divisorSize b (infinite v) = 0 := rfl

@[simp] theorem Place.divisorSize_finite (v) :
    divisorSize b (finite v) = b v * (finite v).valueGroupStep := rfl

theorem Place.divisorSize_nonneg (hb : ∀ v, 0 ≤ b v) : ∀ w, 0 ≤ divisorSize b w
  | infinite _ => le_rfl
  | finite v => mul_nonneg (hb v) (valueGroupStep_nonneg _)

@[simp] theorem Place.divisorSize_mem (n : HeightOneSpectrum (𝓞 K) → ℤ) :
    ∀ w, divisorSize (n ·) w ∈ w.valueGroup
  | infinite _ => trivial
  | finite _ => ⟨_, zsmul_eq_mul ..⟩

@[fun_prop] theorem Place.hasFiniteSupport_divisorSize (hb : HasFiniteSupport b) :
    HasFiniteSupport (divisorSize b) :=
  hasFiniteSupport_iff_comp_finite.2 (hb.mul_left _)

@[simp] theorem placeAverage_divisorSize : placeAverage (Place.divisorSize b) = primeAverage b :=
  calc _ = ∑ᶠ w ∈ Set.range Place.finite, w.weight * w.divisorSize b :=
        finsum_congr fun w ↦ by cases w <;> simp
    _ = primeAverage b := by
        rw [finsum_mem_range fun _ _ ↦ Place.finite.inj]
        simp only [Place.divisorSize, mul_left_comm _ (b _), Place.weight_mul_valueGroupStep,
          primeAverage, div_eq_mul_inv, finsum_mul, mul_assoc]

end Divisor

theorem InfinitePlace.sum_comp_mk_eq_sum_mult_mul (g : InfinitePlace K → ℝ) :
    ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) = ∑ v : InfinitePlace K, v.mult * g v := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]

theorem placeAverage_eq_embeddings_add_primeAverage {b : HeightOneSpectrum (𝓞 K) → ℝ}
    (hb : ∀ v, f (.finite v) = b v * (Place.finite v).valueGroupStep)
    (hb_fin : HasFiniteSupport b := by fun_prop) :
    placeAverage f =
      (∑ σ : K →+* ℂ, f (.infinite (InfinitePlace.mk σ))) / finrank ℚ K + primeAverage b := by
  have split : f = fun w ↦ w.arch * f w + w.divisorSize b := by ext (_ | _) <;> simp [hb]
  rw [split, placeAverage_add, placeAverage_divisorSize, placeAverage,
    Place.finsum_eq (by fun_prop)]
  simp [InfinitePlace.sum_comp_mk_eq_sum_mult_mul fun v ↦ f (.infinite v), Finset.sum_div,
    Place.weight, Place.localDegree, div_mul_eq_mul_div]

@[simp] theorem placeAverage_arch : placeAverage (fun w : Place K ↦ (w.arch : ℝ)) = 1 := by
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun _ ↦ 0) (by simp)]
  simp [Embeddings.card, finrank_pos.ne']

@[simp] theorem placeAverage_arch_mul (c : ℝ) :
    placeAverage (fun w : Place K ↦ w.arch * c) = c := by
  simp [mul_comm _ c, placeAverage_const_mul]

@[simp] theorem placeAverage_log_abs (x : K) :
    placeAverage (fun w : Place K ↦ log (w.abs x)) = 0 := by
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun v ↦ -v.ord x)
    fun v ↦ by rw [Place.log_abs_finite, neg_mul]]
  simp [sum_log_norm_embedding, primeAverage_ord, meanLogAbs]

theorem sum_embeddings_comp_div_finrank {M : Type*} [Field M] [NumberField M] (a : L →+* M)
    (F : (L →+* ℂ) → ℝ) :
    (∑ φ : M →+* ℂ, F (φ.comp a)) / finrank ℚ M = (∑ ψ, F ψ) / finrank ℚ L := by
  classical
  let := a.toAlgebra
  have card (ψ : L →+* ℂ) : Fintype.card {φ : M →+* ℂ // φ.comp a = ψ} = finrank L M := by
    let := ψ.toAlgebra
    rw [← AlgHom.card L M ℂ]
    exact Fintype.card_congr
      { toFun φ := ⟨φ.1, RingHom.congr_fun φ.2⟩
        invFun φ := ⟨φ, φ.comp_algebraMap⟩ }
  rw [← Fintype.sum_fiberwise' (fun φ : M →+* ℂ ↦ φ.comp a), ← finrank_mul_finrank ℚ L M]
  simp [card, ← Finset.mul_sum, mul_comm (finrank ℚ L : ℝ), mul_div_mul_left, finrank_pos.ne']

theorem placeAverage_under (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (hf : HasFiniteSupport f := by fun_prop) :
    placeAverage (fun w : Place L ↦ f (w.under K)) = placeAverage f := by
  let b (v : HeightOneSpectrum (𝓞 K)) := f (.finite v) / (Place.finite v).valueGroupStep
  have hb (v) : f (.finite v) = b v * (Place.finite v).valueGroupStep :=
    (div_mul_cancel₀ _ (Place.valueGroupStep_finite_pos v).ne').symm
  have finite : HasFiniteSupport b := (Place.hasFiniteSupport_iff_comp_finite.1 hf).fun_mul_left _
  rw [placeAverage_eq_embeddings_add_primeAverage hb,
    ← sum_embeddings_comp_div_finrank (algebraMap K L), ← primeAverage_under L finite]
  refine placeAverage_eq_embeddings_add_primeAverage (fun w ↦ ?_)
    (.fun_mul_right _ (finite_preimage_under L finite))
  rw [Place.under_finite, hb, ← Place.under_finite, Place.valueGroupStep_under]
  ring

theorem placeAverage_indicator_valueGroupStep (S : Set (Place K)) :
    placeAverage (S.indicator Place.valueGroupStep) = truncatedCount {v | .finite v ∈ S} := by
  rw [truncatedCount_eq_primeAverage, ← placeAverage_divisorSize]
  congr with (_ | _) <;> simp [Set.indicator]

theorem hasFiniteSupport_indicator_valueGroupStep {S : Set (Place K)}
    (hS : {v | .finite v ∈ S}.Finite) :
    HasFiniteSupport (S.indicator Place.valueGroupStep) :=
  Place.hasFiniteSupport_iff_comp_finite.mpr <| hS.subset fun _ hv ↦
    Set.mem_of_indicator_ne_zero (s := S) hv

theorem exists_truncatedCount_le_lt_valueGroupStep {m : Place K → ℝ} (nonneg : ∀ w, 0 ≤ m w)
    (hm : HasFiniteSupport m := by fun_prop) :
    ∃ T : Set (HeightOneSpectrum (𝓞 K)), T.Finite ∧ truncatedCount T ≤ placeAverage m ∧
      ∀ v ∉ T, m (.finite v) < (Place.finite v).valueGroupStep := by
  let S := {w : Place K | w.valueGroupStep ≤ m w}
  have finite : {v | .finite v ∈ S}.Finite := (Place.hasFiniteSupport_iff_comp_finite.1 hm).subset
    fun v le ↦ ((Place.valueGroupStep_finite_pos v).trans_le le).ne'
  refine ⟨_, finite, ?_, fun _ outside ↦ not_le.1 outside⟩
  rw [← placeAverage_indicator_valueGroupStep]
  exact placeAverage_mono (fun w ↦ S.indicator_apply_le' id fun _ ↦ nonneg w)
    (hasFiniteSupport_indicator_valueGroupStep finite)

namespace FinitePlace

variable (v : FinitePlace K)

theorem apply_eq_abs_pow (x : K) :
    v x = (Place.finite v.maximalIdeal).abs x ^ (Place.finite v.maximalIdeal).localDegree := by
  rw [Place.abs_finite_pow_localDegree, mk_maximalIdeal]

theorem apply_le_one_iff_valuation_le_one {x : K} : v x ≤ 1 ↔ v.maximalIdeal.valuation K x ≤ 1 := by
  rw [apply_eq_abs_pow, pow_le_one_iff_of_nonneg (apply_nonneg _ x) (Place.localDegree_pos _).ne',
    Place.abs_finite_le_one_iff]

theorem hasFiniteSupport_log_abs_iff (μ : Place K → Kˣ) :
    HasFiniteSupport (fun w : Place K ↦ log (w.abs (μ w))) ↔
      {v : FinitePlace K | v (μ (.finite v.maximalIdeal)) ≠ 1}.Finite := by
  have ne_one_iff (v : FinitePlace K) (x : Kˣ) :
      v x ≠ 1 ↔ log ((Place.finite v.maximalIdeal).abs x) ≠ 0 := by
    have pos := (Place.finite v.maximalIdeal).abs.pos x.ne_zero
    simp [apply_eq_abs_pow, pow_eq_one_iff_of_nonneg pos.le (Place.localDegree_pos _).ne', pos.ne',
      (neg_one_lt_zero.trans pos).ne']
  simp only [Place.hasFiniteSupport_iff_comp_finite, ne_one_iff]
  exact ⟨fun h ↦ h.preimage maximalIdeal_injective.injOn,
    fun h ↦ Set.Finite.of_preimage h equivHeightOneSpectrum.surjective⟩

theorem finrank_mul_placeAverage_log_abs {μ : Place K → K}
    (hμ : HasFiniteSupport fun w : Place K ↦ log (w.abs (μ w))) :
    finrank ℚ K * placeAverage (fun w ↦ log (w.abs (μ w))) =
      ∑ v : InfinitePlace K, v.mult * log (v (μ (.infinite v))) +
        ∑ᶠ v : FinitePlace K, log (v (μ (.finite v.maximalIdeal))) := by
  calc _ = ∑ᶠ w : Place K, w.localDegree * log (w.abs (μ w)) := by
        simp [placeAverage, mul_finsum, Place.weight, ← mul_assoc, mul_div_cancel₀, finrank_pos.ne']
    _ = _ := by
        rw [Place.finsum_eq (by fun_prop), ← finsum_comp_equiv equivHeightOneSpectrum]
        simp only [apply_eq_abs_pow, log_pow]
        rfl

end FinitePlace

end NumberField
