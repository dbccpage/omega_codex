import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

namespace ArtinAllFieldsLemmas.HeckeCharacterExtension₄

theorem exists_zpow_root (a : ℂˣ) (n : ℤ) (hn : n ≠ 0) : ∃ b : ℂˣ, b ^ n = a := by
  refine ⟨Units.mk0 (Complex.exp (Complex.log a / n)) (Complex.exp_ne_zero _), ?_⟩
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul,
    mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn), Complex.exp_log a.ne_zero]

theorem extend {A B : Type} [CommGroup A] [CommGroup B] (φ : A →* B) (g : A →* ℂˣ)
    (h : φ.ker ≤ g.ker) : ∃ f : B →* ℂˣ, ∀ a, f (φ a) = g a := by
  let : DivisibleBy (Additive ℂˣ) ℤ :=
    { div := fun a n => if hn : n = 0 then 0 else Additive.ofMul (exists_zpow_root a.toMul n hn).choose
      div_zero := fun a => dif_pos rfl
      div_cancel := fun {n} a hn => by
        simp only [dif_neg hn]
        exact congrArg Additive.ofMul (exists_zpow_root a.toMul n hn).choose_spec }
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive (QuotientGroup.kerLift φ)) (QuotientGroup.kerLift_injective φ)
    (MonoidHom.toAdditive (QuotientGroup.lift φ.ker g h))
  exact ⟨MonoidHom.toAdditive.symm f, fun a =>
    congrArg Additive.toMul (DFunLike.congr_fun hf (Additive.ofMul (QuotientGroup.mk a)))⟩

def unitsHat (E : Type) [Field E] [NumberField E] : Subgroup (ArtinAllFieldsProofs.Z.FiniteAdeles₆ E)ˣ where
  carrier := {y | ∀ w, Valued.v (y.val w) = 1}
  one_mem' := fun w => map_one Valued.v
  mul_mem' := fun {a b} ha hb w => by
    change Valued.v (a.val w * b.val w) = 1
    rw [map_mul, ha w, hb w, one_mul]
  inv_mem' := fun {a} ha w => by
    have h : a.val w * a⁻¹.val w = 1 := congrArg (fun z : ArtinAllFieldsProofs.Z.FiniteAdeles₆ E => z w) a.mul_inv
    have h' := congrArg Valued.v h
    rw [map_mul, ha w, one_mul, map_one] at h'
    exact h'

theorem isOpen_unitsHat (E : Type) [Field E] [NumberField E] :
    IsOpen (unitsHat E : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ E)ˣ) := by
  have hO : IsOpen {z : ArtinAllFieldsProofs.Z.FiniteAdeles₆ E | ∀ w, z w ∈ w.adicCompletionIntegers E} :=
    RestrictedProduct.isOpen_forall_mem (fun w => Valued.isOpen_valuationSubring _)
  have e : (unitsHat E : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ E)ˣ) =
      Units.val ⁻¹' {z : ArtinAllFieldsProofs.Z.FiniteAdeles₆ E | ∀ w, z w ∈ w.adicCompletionIntegers E} ∩
      (fun y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ E)ˣ => y⁻¹.val) ⁻¹' {z : ArtinAllFieldsProofs.Z.FiniteAdeles₆ E | ∀ w, z w ∈ w.adicCompletionIntegers E} := by
    ext y
    constructor
    · intro hy
      exact ⟨fun w => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr (hy w).le,
        fun w => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr ((unitsHat E).inv_mem hy w).le⟩
    · rintro ⟨h1, h2⟩ w
      have a1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (h1 w)
      have a2 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (h2 w)
      have h : y.val w * y⁻¹.val w = 1 := congrArg (fun z : ArtinAllFieldsProofs.Z.FiniteAdeles₆ E => z w) y.mul_inv
      have h' := congrArg Valued.v h
      rw [map_mul, map_one] at h'
      refine le_antisymm a1 ?_
      calc 1 = Valued.v (y.val w) * Valued.v (y⁻¹.val w) := h'.symm
        _ ≤ Valued.v (y.val w) * 1 := mul_le_mul_right a2 _
        _ = Valued.v (y.val w) := mul_one _
  rw [e]
  exact (hO.preimage Units.continuous_val).inter (hO.preimage Units.continuous_coe_inv)

theorem pow_twelve (z : ℂ) (t : ℤ) (ht : z + starRingEnd ℂ z = t) (hn : z * starRingEnd ℂ z = 1) :
    z ^ 12 = 1 := by
  have hq : z ^ 2 = (t : ℂ) * z - 1 := by rw [← ht, ← hn]; ring
  have h2 : Complex.normSq z = 1 := by
    have := Complex.mul_conj z
    rw [hn] at this; exact_mod_cast this.symm
  have hre : (2 : ℝ) * z.re = t := by
    have := congrArg Complex.re ht
    simp at this; linarith
  rw [Complex.normSq_apply] at h2
  have hb : ((t : ℝ)) ^ 2 ≤ 4 := by rw [← hre]; nlinarith [mul_self_nonneg z.im]
  have hb' : t ^ 2 ≤ 4 := by exact_mod_cast hb
  have h1 : -2 ≤ t := by nlinarith
  have h3 : t ≤ 2 := by nlinarith
  interval_cases t <;> norm_num at hq
  · have hz : (z + 1) ^ 2 = 0 := by linear_combination hq
    rw [eq_neg_of_add_eq_zero_left (pow_eq_zero_iff (two_ne_zero) |>.mp hz)]; norm_num
  · linear_combination ((z - 1) * (z ^ 3 + 1) * (z ^ 6 + 1)) * hq
  · linear_combination ((z ^ 2 - 1) * (z ^ 8 + z ^ 4 + 1)) * hq
  · linear_combination ((z + 1) * (z ^ 3 - 1) * (z ^ 6 + 1)) * hq
  · have hz : (z - 1) ^ 2 = 0 := by linear_combination hq
    rw [sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp hz)]; norm_num

theorem unit_pow_twelve (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)
    (h2 : Module.finrank ℚ E = 2) (hT : IsTotallyComplex E) (x : E) (hx : IsIntegral ℤ x)
    (hx' : IsIntegral ℤ x⁻¹) (hx0 : x ≠ 0) : ιE x ^ 12 = 1 := by
  let σ : E →ₐ[ℚ] ℂ := ιE.toRatAlgHom
  let σ' : E →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp ιE).toRatAlgHom
  have hne : σ ≠ σ' := fun he => by
    have : ¬ ComplexEmbedding.IsReal ιE :=
      InfinitePlace.not_isReal_of_mk_isComplex (hT.isComplex (InfinitePlace.mk ιE))
    exact this (RingHom.ext fun y => (DFunLike.congr_fun he y).symm)
  have hu : (Finset.univ : Finset (E →ₐ[ℚ] ℂ)) = {σ, σ'} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, AlgHom.card, h2]
  have hs : ∀ y : E, ιE y + starRingEnd ℂ (ιE y) = (Algebra.trace ℚ E y : ℂ) := fun y => by
    rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings, hu, Finset.sum_pair hne]
    rfl
  have hp : ∀ y : E, ιE y * starRingEnd ℂ (ιE y) = (Algebra.norm ℚ y : ℂ) := fun y => by
    rw [← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings, hu, Finset.prod_pair hne]
    rfl
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) (F := E) hx)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  obtain ⟨m', hm'⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx')
  simp only [eq_intCast] at ht hm hm'
  have hmm : (m : ℚ) * m' = 1 := by rw [hm, hm', ← map_mul, mul_inv_cancel₀ hx0, map_one]
  have hmm' : m * m' = 1 := by exact_mod_cast hmm
  have hpm : ((Complex.normSq (ιE x) : ℝ) : ℂ) = (m : ℂ) := by
    rw [← Complex.mul_conj, hp x, ← hm, Rat.cast_intCast]
  have hm1 : m = 1 := by
    have h0 : (0 : ℝ) ≤ m := by
      have : Complex.normSq (ιE x) = (m : ℝ) := by exact_mod_cast hpm
      rw [← this]; exact Complex.normSq_nonneg _
    have h0' : 0 ≤ m := by exact_mod_cast h0
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmm' with h | h
    · exact h
    · omega
  refine pow_twelve (ιE x) t ?_ ?_
  · rw [hs x, ← ht, Rat.cast_intCast]
  · rw [hp x, ← hm, Rat.cast_intCast, hm1, Int.cast_one]

theorem isIntegral_of_val (E : Type) [Field E] [NumberField E] (x : E)
    (h : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType E, w.valuation E x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨r, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E x h
  exact RingOfIntegers.isIntegral_coe r

end ArtinAllFieldsLemmas.HeckeCharacterExtension₄

open ArtinAllFieldsLemmas.HeckeCharacterExtension₄ in
theorem ArtinAllFieldsProofs.Z.U.headHecke_holds : ArtinAllFieldsProofs.Z.U.HeadHecke := by
  unfold ArtinAllFieldsProofs.Z.U.HeadHecke
  intro E _ _ ιE h2 hT
  let j : Eˣ →* (ArtinAllFieldsProofs.Z.FiniteAdeles₆ E)ˣ := Units.map (algebraMap E (ArtinAllFieldsProofs.Z.FiniteAdeles₆ E)).toMonoidHom
  let g : Eˣ →* ℂˣ := (Units.map ((starRingEnd ℂ).comp ιE).toMonoidHom / Units.map ιE.toMonoidHom) ^ 12
  have hker : ((QuotientGroup.mk' (unitsHat E)).comp j).ker ≤ g.ker := by
    intro a ha
    have hU : j a ∈ unitsHat E := (QuotientGroup.eq_one_iff _).mp ha
    have hv : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType E, w.valuation E (a : E) = 1 := fun w =>
      (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (a : E)).symm.trans (hU w)
    have h12 := unit_pow_twelve E ιE h2 hT a (isIntegral_of_val E a fun w => (hv w).le)
      (isIntegral_of_val E _ fun w => by rw [map_inv₀, hv w, inv_one]) a.ne_zero
    apply Units.ext
    have hc : starRingEnd ℂ (ιE a) ^ 12 = 1 := by rw [← map_pow, h12, map_one]
    simp [g, div_pow, hc, h12]
  obtain ⟨f, hf⟩ := extend _ g hker
  refine ⟨f.comp (QuotientGroup.mk' (unitsHat E)), ?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(x⁻¹ * ·) ⁻¹' (unitsHat E : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ E)ˣ),
      (isOpen_unitsHat E).preimage (continuous_const_mul x⁻¹), ?_, fun y hy => ?_⟩
    · simp only [Set.mem_preimage, inv_mul_cancel]; exact (unitsHat E).one_mem
    · exact congrArg (fun q => (f q : ℂ)) ((QuotientGroup.eq).mpr hy).symm
  · intro y hy
    have hy' : y ∈ unitsHat E := hy
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy', map_one]
  · intro a
    refine (congrArg Units.val (hf a)).trans ?_
    simp [g, ComplexEmbedding.conjugate_coe_eq]
