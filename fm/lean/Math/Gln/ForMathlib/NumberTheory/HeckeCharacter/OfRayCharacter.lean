import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayClassGroup
import Gln.ForMathlib.NumberTheory.HeckeCharacter.Basic

noncomputable section
namespace HeckeCharacter
open NumberField IsDedekindDomain AlgebraicNumberTheory ClassFieldTheory
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

theorem exists_extension_of_values_on_primes (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) :
    ∃ Ψ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ¬ IsCoprime I m → Ψ I = 0) ∧
      (∀ w : NonzeroPrime K, ¬ w.asIdeal ∣ m → Ψ w.asIdeal = χ w) ∧
      ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m → Ψ (Ideal.span {a}) = idealLift χ (principalIdeal (a : K)) := by
  obtain ⟨e, he1, he2, -, he4⟩ := exists_equiv_isIntegralIdeal (K := K)
  let f : Ideal (𝓞 K) → ℂ := fun I =>
    if h : I ∈ nonZeroDivisors (Ideal (𝓞 K)) ∧ IsCoprime I m then (idealLift χ (e ⟨I, h.1⟩).1 : ℂˣ) else 0
  have hf : ∀ I (h : I ∈ nonZeroDivisors (Ideal (𝓞 K))), IsCoprime I m →
      f I = (idealLift χ (e ⟨I, h⟩).1 : ℂˣ) := fun I h h' => dif_pos ⟨h, h'⟩
  refine ⟨⟨⟨f, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact dif_neg (by simp)
  · change f 1 = 1
    rw [hf 1 (one_mem _) isCoprime_one_left]
    have := he2 1 1
    rw [mul_one, left_eq_mul] at this
    have e1 : (⟨1, one_mem _⟩ : nonZeroDivisors (Ideal (𝓞 K))) = 1 := rfl
    rw [e1, this]; simp
  · intro I J
    change f (I * J) = f I * f J
    by_cases hI : I ∈ nonZeroDivisors (Ideal (𝓞 K)) ∧ IsCoprime I m
    · by_cases hJ : J ∈ nonZeroDivisors (Ideal (𝓞 K)) ∧ IsCoprime J m
      · rw [hf I hI.1 hI.2, hf J hJ.1 hJ.2, hf _ (mul_mem hI.1 hJ.1) (hI.2.mul_left hJ.2),
          ← Units.val_mul, ← map_mul, ← he2]
        rfl
      · have : f J = 0 := dif_neg hJ
        rw [this, mul_zero]
        exact dif_neg fun h => hJ ⟨(mul_mem_nonZeroDivisors.mp h.1).2, h.2.of_mul_left_right⟩
    · have : f I = 0 := dif_neg hI
      rw [this, zero_mul]
      exact dif_neg fun h => hI ⟨(mul_mem_nonZeroDivisors.mp h.1).1, h.2.of_mul_left_left⟩
  · intro I hI
    exact dif_neg fun h => hI h.2
  · intro w hw
    change f _ = _
    have h0 : w.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    rw [hf _ h0 ((isCoprime_asIdeal_iff_not_dvd w m).mpr hw)]
    have : (e ⟨_, h0⟩).1 = ofPrime w := by
      apply idealGroup_ext
      intro v
      rw [he1, ord_ofPrime]
      split_ifs with h
      · subst h; simp [multiplicity_asIdeal_self]
      · rw [Nat.cast_eq_zero]
        apply multiplicity_asIdeal_eq_zero
        intro hd
        exact h (HeightOneSpectrum.ext
          (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hd)).symm)
    rw [this, idealLift_ofPrime]
  · intro a ha ham
    change f _ = _
    have h0 : Ideal.span {a} ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
      mem_nonZeroDivisors_of_ne_zero (by simpa using ha)
    rw [hf _ h0 ?_, he4 _ a rfl]
    rw [Ideal.isCoprime_iff_exists]
    exact ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem ham, by ring⟩

theorem exists_mem_congOneModUnits_neg_at (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (w : {w : InfinitePlace K // w.IsReal}) :
    ∃ x : Kˣ, x ∈ congOneModUnits m ∧ ∀ w' : {w : InfinitePlace K // w.IsReal},
      if w' = w then InfinitePlace.embedding_of_isReal w'.2 (x : K) < 0
      else 0 < InfinitePlace.embedding_of_isReal w'.2 (x : K) := by
  have hf := Ideal.finite_factors (R := 𝓞 K) hm
  set S := hf.toFinset
  obtain ⟨a, ha, hv, hs⟩ := exists_valuation_sub_le_and_signs S (fun _ => (1 : K)) (S.sup fun v => multiplicity v.asIdeal m)
    (fun φ => !decide (φ = InfinitePlace.embedding_of_isReal w.2))
  refine ⟨Units.mk0 a ha, fun v hvm => ?_, fun w' => ?_⟩
  · have hvS : v ∈ S := hf.mem_toFinset.mpr hvm
    refine (hv v hvS).trans ?_
    rw [WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le, untopD_emultiplicity_eq_multiplicity v hm]
    exact Finset.le_sup (f := fun v : NonzeroPrime K => multiplicity v.asIdeal m) hvS
  · have := hs (InfinitePlace.embedding_of_isReal w'.2)
    by_cases h : w' = w
    · subst h; simpa using this
    · have hne : InfinitePlace.embedding_of_isReal w'.2 ≠ InfinitePlace.embedding_of_isReal w.2 :=
        fun e => h (Subtype.ext (eq_of_embedding_of_isReal_eq _ _ e))
      rw [if_neg h]; simpa [hne] using this

theorem exists_isFiniteOrderType_of_isRayCharacter (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (h : IsRayCharacter m χ) :
    ∃ T : InfinityType K, IsFiniteOrderType T ∧ ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      ((idealLift χ (principalIdeal (a : K)) : ℂˣ) : ℂ) = T.eval (a : K) := by
  choose x hx hsgn using exists_mem_congOneModUnits_neg_at m hm
  let g : Kˣ →* ℂˣ := (idealLift χ).comp (principalIdealHom K)
  have gpos : ∀ u ∈ congOneModUnits m, IsTotallyPositive (u : K) → g u = 1 := fun u hu hp =>
    h ((mem_rayIdeals m hm _).mpr ⟨u, (mem_rayElements m hm u).mpr ⟨hu, hp⟩, rfl⟩)
  let e : {w : InfinitePlace K // w.IsReal} → K →+* ℝ := fun w => InfinitePlace.embedding_of_isReal w.2
  have tot : ∀ u : K, (∀ w, 0 < e w u) → IsTotallyPositive u := fun u hu φ => by
    obtain ⟨w, hw, rfl⟩ := exists_embedding_of_isReal_eq φ
    exact hu ⟨w, hw⟩
  have he : ∀ w (u : Kˣ), e w (u : K) ≠ 0 := fun w u => (map_ne_zero _).mpr u.ne_zero
  have gsq : ∀ w, g (x w) * g (x w) = 1 := fun w => by
    rw [← map_mul]
    refine gpos _ (mul_mem (hx w) (hx w)) (tot _ fun w' => ?_)
    rw [Units.val_mul, map_mul]
    exact mul_self_pos.mpr (he w' (x w))
  refine ⟨⟨fun w => if hw : w.IsReal then (if g (x ⟨w, hw⟩) = 1 then 0 else 1) else 0, 0⟩,
    ⟨rfl, fun w hw => dif_neg hw⟩, fun a ha ham => ?_⟩
  have ha' : (a : K) ≠ 0 := by simpa using ha
  let u : Kˣ := Units.mk0 _ ha'
  have hu : u ∈ congOneModUnits m := (congOneMod_coe_iff m hm a).mpr ham
  let N := Finset.univ.filter fun w => e w (u : K) < 0
  have hb : g (u * ∏ w ∈ N, x w) = 1 := by
    refine gpos _ (mul_mem hu (prod_mem fun w _ => hx w)) (tot _ fun w' => ?_)
    rw [Units.val_mul, Units.coe_prod, map_mul, map_prod]
    have hp : ∀ w, w ≠ w' → 0 < e w' (x w : K) := fun w hw => by
      have := hsgn w w'
      rwa [if_neg (Ne.symm hw)] at this
    by_cases hn : e w' (u : K) < 0
    · rw [← Finset.mul_prod_erase N _ (by simp [N, hn] : w' ∈ N), ← mul_assoc]
      refine mul_pos (mul_pos_of_neg_of_neg hn ?_) (Finset.prod_pos fun w hw => hp w (Finset.ne_of_mem_erase hw))
      simpa using hsgn w' w'
    · refine mul_pos (lt_of_le_of_ne (not_lt.mp hn) (he _ _).symm) (Finset.prod_pos fun w hw => hp w ?_)
      rintro rfl
      exact hn (Finset.mem_filter.mp hw).2
  rw [map_mul, map_prod] at hb
  have hg : g u = ∏ w, if e w (u : K) < 0 then g (x w) else 1 := by
    rw [← Finset.prod_filter, eq_inv_of_mul_eq_one_left hb, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w _ => inv_eq_of_mul_eq_one_right (gsq w)
  rw [show idealLift χ (principalIdeal (a : K)) = g u from rfl, hg, Units.coe_prod, InfinityType.eval,
    ← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => w.IsReal),
    Finset.prod_eq_one (s := (Finset.univ : Finset {w : InfinitePlace K // ¬ w.IsReal}))
      fun w _ => by simp [w.2], mul_one]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hne : e w (u : K) ≠ 0 := he w u
  have hemb : w.1.embedding (a : K) = (e w (u : K) : ℂ) :=
    (InfinitePlace.embedding_of_isReal_apply w.2 _).symm
  have habs : (w.1 : InfinitePlace K) (a : K) = |e w (u : K)| := by
    rw [← InfinitePlace.norm_embedding_of_isReal w.2, Real.norm_eq_abs]
    rfl
  simp only [dif_pos w.2, Subtype.coe_eta, hemb, habs, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one]
  by_cases h1 : g (x w) = 1
  · simp [h1]
  · have hm1 : (g (x w) : ℂ) = -1 := by
      have := congrArg Units.val (gsq w)
      rw [Units.val_mul, Units.val_one, mul_self_eq_one_iff] at this
      exact this.resolve_left fun e => h1 (Units.ext e)
    rw [if_neg h1, zpow_one]
    by_cases hn : e w (u : K) < 0
    · rw [if_pos hn, hm1, abs_of_neg hn, Complex.ofReal_neg, div_neg, div_self]
      exact_mod_cast hne
    · rw [if_neg hn, Units.val_one, abs_of_nonneg (not_lt.mp hn), div_self]
      exact_mod_cast hne

theorem exists_isHeckeCharacter_of_isRayCharacter (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (h : IsRayCharacter m χ) :
    ∃ (T : InfinityType K) (Ψ : Ideal (𝓞 K) →*₀ ℂ), IsFiniteOrderType T ∧ IsHeckeCharacter m T.eval Ψ ∧
      ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → Ψ v.asIdeal = χ v := by
  obtain ⟨T, hT, hT'⟩ := exists_isFiniteOrderType_of_isRayCharacter m hm χ h
  obtain ⟨Ψ, h0, h1, h2⟩ := exists_extension_of_values_on_primes m χ
  exact ⟨T, Ψ, hT, ⟨h0, fun a ha ham => (h2 a ha ham).trans (hT' a ha ham)⟩, h1⟩

theorem IsFiniteOrderType.eval_eq_one_of_isTotallyPositive (T : InfinityType K) (hT : IsFiniteOrderType T) (a : K) (ha : IsTotallyPositive a) : T.eval a = 1 := by
  refine Finset.prod_eq_one fun w _ => ?_
  simp only [hT.1, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  by_cases hw : w.IsReal
  · rw [← InfinitePlace.embedding_of_isReal_apply hw, ← InfinitePlace.norm_embedding_of_isReal hw,
      Real.norm_eq_abs, abs_of_pos (ha _), div_self, one_zpow]
    exact_mod_cast (ha _).ne'
  · rw [hT.2 w hw, zpow_zero]

theorem exists_isRayCharacter_of_isHeckeCharacter (f : Ideal (𝓞 K)) (hf : f ≠ ⊥) (T : InfinityType K) (hT : IsFiniteOrderType T)
    (Ψ : Ideal (𝓞 K) →*₀ ℂ) (hΨ : IsHeckeCharacter f T.eval Ψ) :
    ∃ χ : NonzeroPrime K → ℂˣ, IsRayCharacter f χ ∧ ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ f → Ψ v.asIdeal = χ v := by
  have hne : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ f → Ψ v.asIdeal ≠ 0 := fun v hv e => by
    have := norm_apply_eq_one_of_isCoprime f T Ψ hf hΨ v.asIdeal v.ne_bot ((isCoprime_asIdeal_iff_not_dvd v f).mpr hv)
    rw [e, norm_zero] at this
    exact zero_ne_one this
  let χ : NonzeroPrime K → ℂˣ := fun v => if hv : v.asIdeal ∣ f then 1 else Units.mk0 _ (hne v hv)
  have hval : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ f → Ψ v.asIdeal = χ v := fun v hv => by simp [χ, hv]
  refine ⟨χ, ?_, hval⟩
  obtain ⟨Ψ', h0, h1, h2⟩ := exists_extension_of_values_on_primes f χ
  have e : Ψ = Ψ' := ext_of_forall_prime_not_dvd f Ψ Ψ' hΨ.zero h0 fun v hv => (hval v hv).trans (h1 v hv).symm
  refine (Subgroup.closure_le _).mpr ?_
  rintro d ⟨a, ha, haf, hp, rfl⟩
  refine Units.ext ?_
  rw [← h2 a ha haf, ← e, hΨ.principal a ha haf, IsFiniteOrderType.eval_eq_one_of_isTotallyPositive T hT _ hp, Units.val_one]

end HeckeCharacter
