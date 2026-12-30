import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Schemes.TopForms.EtaleCharts
section
open Polynomial IsDedekindDomain WithZero
noncomputable section
namespace PerfectRingCohomology.T
section
variable {K V C L : Type} [CommRing K] [CommRing V] [CommRing C] [IsDedekindDomain C] [Field L]
  [Algebra K L] [Algebra V C] [Algebra V L] [Algebra C L] [IsScalarTower V C L] [IsFractionRing C L]
  (Q : HeightOneSpectrum C) (D : Derivation K L L)
theorem d_aeval (m) (hV : ∀ a : V, Q.valuation L (D (algebraMap V L a)) ≤ m) (a : C) (h : V[X]) :
    Q.valuation L (D (algebraMap C L (aeval a h)) -
      algebraMap C L (aeval a (derivative h)) * D (algebraMap C L a)) ≤ m := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    refine le_of_eq_of_le (congrArg _ (by ring)) (Valuation.map_add_le _ hp hq)
  | monomial n c =>
    have : D (algebraMap C L (aeval a (monomial n c))) -
        algebraMap C L (aeval a (derivative (monomial n c))) * D (algebraMap C L a) =
        algebraMap C L (a ^ n) * D (algebraMap V L c) := by
      simp [derivative_monomial, aeval_monomial, ← IsScalarTower.algebraMap_apply, Derivation.leibniz_pow]
      ring
    rw [this, map_mul]
    exact (mul_le_mul_left (Q.valuation_le_one _) _).trans (by simpa using hV c)
theorem d_step (hs : ∀ a : C, ∃ h : V[X], aeval a h ∈ Q.asIdeal ∧ aeval a (derivative h) ∉ Q.asIdeal)
    (m c) (hV : ∀ a : V, Q.valuation L (D (algebraMap V L a)) ≤ m)
    (hc : ∀ x, Q.valuation L (D x) ≤ c * Q.valuation L x) (a : C) :
    Q.valuation L (D (algebraMap C L a)) ≤ max (c * exp (-1)) m := by
  obtain ⟨h, h1, h2⟩ := hs a
  have e := d_aeval Q D m hV a h
  have h3 : Q.valuation L (D (algebraMap C L (aeval a h))) ≤ c * exp (-1) :=
    (hc _).trans (mul_le_mul_right (by
      have := (Q.valuation_lt_one_iff_mem (K := L) _).2 h1
      refine (lt_mul_exp_iff_le exp_ne_zero).1 ?_
      rwa [← exp_add, neg_add_cancel, exp_zero]) _)
  have h4 := Valuation.map_sub_le (Q.valuation L) (h3.trans (le_max_left _ m)) (e.trans (le_max_right _ _))
  rw [sub_sub_cancel, map_mul, (Q.valuation_eq_one_iff_notMem (K := L)).2 h2, one_mul] at h4
  exact h4
theorem d_all (π : L) (hπ0 : π ≠ 0) (hπ : Q.valuation L π < 1) (hD : Q.valuation L (D π) ≤ Q.valuation L π)
    (hn : ∀ n : ℤ, n ≠ 0 → Q.valuation L (n : L) = 1) (c) (hc1 : 1 ≤ c)
    (hc : ∀ a : C, Q.valuation L (D (algebraMap C L a)) ≤ c) (x : L) :
    Q.valuation L (D x) ≤ c * Q.valuation L x := by
  by_cases hx : x = 0
  · simp [hx]
  have hu (u : L) (h : Q.valuation L u = 1) : Q.valuation L (D u / u) ≤ c := by
    obtain ⟨a, s, e⟩ := Q.exists_primeCompl_mul_eq_of_integer u h.le
    have hs : Q.valuation L (algebraMap C L s) = 1 := (Q.valuation_eq_one_iff_notMem (K := L)).2 s.2
    have := congrArg D e
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at this
    have h2 : Q.valuation L (algebraMap C L s * D u) ≤ c := by
      rw [eq_sub_of_add_eq' this]
      exact Valuation.map_sub_le _ (hc a) (by rw [map_mul, h, one_mul]; exact hc s)
    simpa [hs, h] using h2
  have v0 {y : L} (h : y ≠ 0) : Q.valuation L y ≠ 0 := by simpa using h
  let e := log (Q.valuation L π)
  let k := log (Q.valuation L x)
  have he : e ≠ 0 := fun h => hπ.ne (by rw [← exp_log (v0 hπ0)]; exact congrArg exp h)
  have h1 := hu (x ^ e * π ^ (-k)) (by
    rw [map_mul, map_zpow₀, map_zpow₀, ← exp_log (v0 hπ0), ← exp_log (v0 hx), ← exp_zsmul, ← exp_zsmul,
      ← exp_add]
    simp [e, k, mul_comm])
  have h2 : D (x ^ e * π ^ (-k)) / (x ^ e * π ^ (-k)) = e * (D x / x) - k * (D π / π) := by
    rw [Derivation.leibniz, Derivation.leibniz_zpow, Derivation.leibniz_zpow, zpow_sub_one₀ hx,
      zpow_sub_one₀ hπ0]
    have := zpow_ne_zero e hx
    have := zpow_ne_zero (-k) hπ0
    simp only [smul_eq_mul, zsmul_eq_mul]; push_cast; field_simp; ring
  have h3 : Q.valuation L (k * (D π / π)) ≤ c := by
    by_cases hk : k = 0
    · simp [hk]
    rw [map_mul, hn k hk, one_mul, map_div₀]
    exact ((div_le_one₀ (zero_lt_iff.2 (v0 hπ0))).2 hD).trans hc1
  have h4 := Valuation.map_add_le _ (h2 ▸ h1) h3
  rwa [sub_add_cancel, map_mul, hn e he, one_mul, map_div₀, div_le_iff₀ (zero_lt_iff.2 (v0 hx))] at h4
theorem d_bound [Module.Finite V C] (hV : ∀ a : V, Q.valuation L (D (algebraMap V L a)) ≤ 1) :
    ∃ n : ℕ, ∀ a : C, Q.valuation L (D (algebraMap C L a)) ≤ exp (n : ℤ) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := V) (M := C)
  let n := s.sup fun a => (log (Q.valuation L (D (algebraMap C L a)))).toNat
  refine ⟨n, fun a => ?_⟩
  have ha : a ∈ Submodule.span V (s : Set C) := hs ▸ trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    have : (log (Q.valuation L (D (algebraMap C L a)))).toNat ≤ n :=
      Finset.le_sup (f := fun a => (log (Q.valuation L (D (algebraMap C L a)))).toNat) ha
    exact le_exp_of_log_le (by omega)
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add]; exact Valuation.map_add_le _ ha hb
  | smul c a _ ha =>
    rw [Algebra.smul_def, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact (mul_le_mul_left (Q.valuation_le_one _) _).trans (by simpa using ha)
    · rw [map_mul, ← IsScalarTower.algebraMap_apply]
      exact (mul_le_mul' (Q.valuation_le_one _) (hV c)).trans (by rw [one_mul, ← exp_zero, exp_le_exp]; omega)
theorem d_main [Module.Finite V C]
    (hs : ∀ a : C, ∃ h : V[X], aeval a h ∈ Q.asIdeal ∧ aeval a (derivative h) ∉ Q.asIdeal)
    (π : L) (hπ0 : π ≠ 0) (hπ : Q.valuation L π < 1) (hD : Q.valuation L (D π) ≤ Q.valuation L π)
    (hn : ∀ n : ℤ, n ≠ 0 → Q.valuation L (n : L) = 1)
    (hV : ∀ a : V, Q.valuation L (D (algebraMap V L a)) ≤ 1) (x : L) :
    Q.valuation L (D x) ≤ Q.valuation L x := by
  obtain ⟨n, h⟩ := d_bound Q D hV
  induction n with
  | zero => simpa using d_all Q D π hπ0 hπ hD hn _ le_rfl (by simpa using h) x
  | succ n ih =>
    refine ih fun a => (d_step Q D hs 1 _ hV (d_all Q D π hπ0 hπ hD hn _
      (by rw [← exp_zero, exp_le_exp]; omega) h) a).trans (max_le ?_ ?_)
    · rw [← exp_add]; simp
    · rw [← exp_zero, exp_le_exp]; omega
end
theorem tr_loc {K V F L : Type} [CommRing K] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra ℚ V] [Field F] [Algebra V F] [IsFractionRing V F] [Field L] [Algebra F L] [Algebra V L]
    [IsScalarTower V F L] [FiniteDimensional F L] [Algebra K L] (π : V) (hπ : Irreducible π)
    {ι : Type} [Fintype ι] [DecidableEq ι] (D : ι → Derivation K L L) (i0 : ι)
    (h1 : ∀ i (a : V), ∃ b : V, D i (algebraMap V L a) = algebraMap V L b)
    (h2 : ∀ i, ∃ b : V, D i (algebraMap V L π) = algebraMap V L (π * b))
    (h3 : ∀ a : V, ∃ b : V, D i0 (algebraMap V L a) = algebraMap V L (π * b))
    (b : L) (c : ι → L) (hb : IsIntegral V b) (hc : ∀ j, IsIntegral V (c j)) :
    ∃ t : V, Algebra.trace F L (b * Matrix.det (Matrix.of fun i j => D i (c j))) = algebraMap V F (π * t) := by
  have : CharZero V := algebraRat.charZero V
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective V F)
  let C := integralClosure V L
  have : IsDedekindDomain C := integralClosure.isDedekindDomain V F L
  have : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension F L
  have : Module.Finite V C := IsIntegralClosure.finite V F L C
  have hinj : Function.Injective (algebraMap V L) := by
    rw [IsScalarTower.algebraMap_eq V F L]; exact (algebraMap F L).injective.comp (IsFractionRing.injective V F)
  have : FaithfulSMul V L := (faithfulSMul_iff_algebraMap_injective V L).2 hinj
  have hm := hπ.maximalIdeal_eq
  have vV (Q : HeightOneSpectrum C) (a : V) : Q.valuation L (algebraMap V L a) ≤ 1 :=
    Q.valuation_le_one (K := L) (algebraMap V C a)
  have key (Q : HeightOneSpectrum C) : (∀ i (a : C), Q.valuation L (D i a) ≤ 1) ∧
      ∀ a : C, Q.valuation L (D i0 a) < 1 := by
    have hQ : Q.asIdeal.under V = IsLocalRing.maximalIdeal V :=
      IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal)
    have : Q.asIdeal.LiesOver (IsLocalRing.maximalIdeal V) := ⟨hQ.symm⟩
    have vπ : Q.valuation L (algebraMap V L π) < 1 :=
      (Q.valuation_lt_one_iff_mem (K := L) (algebraMap V C π)).2 (by
        rw [← Ideal.mem_comap]; change π ∈ Q.asIdeal.under V
        rw [hQ, hm]; exact Ideal.mem_span_singleton_self π)
    have hn (n : ℤ) (h : n ≠ 0) : Q.valuation L (n : L) = 1 := by
      have : IsUnit (n : C) := by
        simpa using ((Ne.isUnit (Int.cast_ne_zero (α := ℚ).2 h)).map (algebraMap ℚ V)).map (algebraMap V C)
      simpa using (Q.valuation_eq_one_iff_notMem (K := L) (r := (n : C))).2 fun h' =>
        Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h' this)
    have hs (a : C) : ∃ h : V[X], aeval a h ∈ Q.asIdeal ∧ aeval a (derivative h) ∉ Q.asIdeal := by
      let k := V ⧸ IsLocalRing.maximalIdeal V
      let _ : Field k := Ideal.Quotient.field _
      let _ : Field (C ⧸ Q.asIdeal) := Ideal.Quotient.field _
      have : CharZero k := algebraRat.charZero k
      have : Module.Finite k (C ⧸ Q.asIdeal) := .of_restrictScalars_finite V _ _
      let z := Ideal.Quotient.mk Q.asIdeal a
      obtain ⟨h, hh⟩ := map_surjective _ (Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal V))
        (minpoly k z)
      have e (p : V[X]) : aeval a p ∈ Q.asIdeal ↔ aeval z (p.map (algebraMap V k)) = 0 := by
        rw [aeval_map_algebraMap, ← Ideal.Quotient.eq_zero_iff_mem]
        exact Iff.of_eq (congrArg (· = 0) (aeval_algHom_apply (Ideal.Quotient.mkₐ V Q.asIdeal) a p).symm)
      refine ⟨h, (e h).2 (hh ▸ minpoly.aeval k z), fun h' => ?_⟩
      rw [e, ← derivative_map] at h'
      exact (Algebra.IsSeparable.isSeparable k z).aeval_derivative_ne_zero (minpoly.aeval k z) (hh ▸ h')
    have vm (b : V) : Q.valuation L (algebraMap V L (π * b)) ≤ Q.valuation L (algebraMap V L π) := by
      rw [map_mul, map_mul]; exact mul_le_of_le_one_right' (vV Q b)
    have hd (i x) := d_main Q (D i) hs _ ((map_ne_zero_iff _ hinj).2 hπ.ne_zero) vπ
      (by obtain ⟨b, h⟩ := h2 i; rw [h]; exact vm b) hn
      (fun a => by obtain ⟨b, h⟩ := h1 i a; rw [h]; exact vV Q b) x
    refine ⟨fun i a => (hd i a).trans (Q.valuation_le_one (K := L) a), fun a =>
      (d_step Q (D i0) hs _ 1 (fun a => ?_) (by simpa using hd i0) a).trans_lt (max_lt ?_ vπ)⟩
    · obtain ⟨b, h⟩ := h3 a; rw [h]; exact vm b
    · rw [one_mul, ← exp_zero, exp_lt_exp]; omega
  choose M hM using fun i j => HeightOneSpectrum.mem_integers_of_valuation_le_one (R := C) L (D i (c j))
    fun Q => (key Q).1 i ⟨c j, hc j⟩
  let y : C := ⟨b, hb⟩ * Matrix.det (Matrix.of M)
  have hy : b * Matrix.det (Matrix.of fun i j => D i (c j)) = algebraMap C L y := by
    rw [map_mul, RingHom.map_det]; congr 2; ext i j; exact (hM i j).symm
  have hr : y ∈ ((IsLocalRing.maximalIdeal V).map (algebraMap V C)).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro Q ⟨hQ, hQ'⟩
    have : Q ≠ ⊥ := by
      rintro rfl
      have := hQ (Ideal.mem_map_of_mem _ (hm ▸ Ideal.mem_span_singleton_self π))
      exact hπ.ne_zero (hinj ((congrArg (algebraMap C L) this).trans (by simp)))
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
    refine Matrix.det_eq_zero_of_row_eq_zero i0 fun j => Ideal.Quotient.eq_zero_iff_mem.2 ?_
    refine (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) ⟨Q, hQ', this⟩ _).1 ?_
    exact (congrArg _ (hM i0 j)).trans_lt ((key _).2 ⟨c j, hc j⟩)
  have ht : Algebra.intTrace V C y ∈ IsLocalRing.maximalIdeal V := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain]
    let _ : Field (V ⧸ IsLocalRing.maximalIdeal V) := Ideal.Quotient.field _
    obtain ⟨n, hn⟩ := hr
    exact (Algebra.isNilpotent_trace_of_isNilpotent ⟨n, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩).eq_zero
  rw [hm, Ideal.mem_span_singleton] at ht
  obtain ⟨t, ht⟩ := ht
  exact ⟨t, by rw [hy, ← ht, Algebra.algebraMap_intTrace (L := L)]⟩
end PerfectRingCohomology.T
end
end
section
open MvPolynomial
noncomputable section
namespace PerfectRingCohomology.T
theorem ex_pderiv {K ι : Type} [Field K] [CharZero K] {π : MvPolynomial ι K} (h : Prime π) :
    ∃ i, ¬ π ∣ pderiv i π := by
  classical
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup π.support (support_nonempty.2 h.ne_zero)
    fun s : ι →₀ ℕ => s.sum fun _ e => e
  have h0 : m ≠ 0 := by
    rintro rfl
    have : π.totalDegree = 0 := e.trans (by simp)
    rw [totalDegree_eq_zero_iff_eq_C] at this
    exact h.not_isUnit (this ▸ (Ne.isUnit (mem_support_iff.1 hm)).map C)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h0
  have hi : m i ≠ 0 := hi
  have hne : pderiv i π ≠ 0 := fun hz => by
    have := coeff_pderiv (i := i) π (m - Finsupp.single i 1)
    rw [hz, Finsupp.sub_add_single_one_cancel hi] at this
    exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) this.symm
  refine ⟨i, fun hd => ?_⟩
  have h1 := totalDegree_le_of_dvd_of_isDomain hd hne
  obtain ⟨n, hn, e'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 hne) fun s : ι →₀ ℕ => s.sum fun _ e => e
  have h2 : n + Finsupp.single i 1 ∈ π.support := by
    rw [mem_support_iff] at hn ⊢
    rw [coeff_pderiv] at hn; exact left_ne_zero_of_mul hn
  have h3 := le_totalDegree h2
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl] at h3
  have : (pderiv i π).totalDegree = _ := e'
  omega
theorem ufd_den {A F : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field F]
    [Algebra A F] [IsFractionRing A F] (m : A) (h : F)
    (H : ∀ π : A, Prime π → ¬ π ∣ m → ∃ a s : A, ¬ π ∣ s ∧ h * algebraMap A F s = algebraMap A F a) :
    ∃ (N : ℕ) (a : A), algebraMap A F m ^ N * h = algebraMap A F a := by
  have key (s : A) : s ≠ 0 → (∀ π, Prime π → π ∣ s → π ∣ m) → ∃ N, s ∣ m ^ N := by
    induction s using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ x hx => exact fun _ _ => ⟨0, hx.dvd⟩
    | h₃ a p ha hp ih =>
      intro _ h
      obtain ⟨N, hN⟩ := ih ha fun π hπ hd => h π hπ (hd.mul_left p)
      exact ⟨N + 1, pow_succ' m N ▸ mul_dvd_mul (h p hp (dvd_mul_right _ _)) hN⟩
  have e := (IsFractionRing.num_mul_den_eq_num_iff_eq (A := A) (x := h)).2 rfl
  obtain ⟨N, c, hc⟩ := key (IsFractionRing.den A h) (nonZeroDivisors.coe_ne_zero _) fun π hπ hd => by
    by_contra hm
    obtain ⟨a, s, hs, ha⟩ := H π hπ hm
    have : IsFractionRing.num A h * s = a * IsFractionRing.den A h := IsFractionRing.injective A F (by
      rw [map_mul, map_mul, ← e, ← ha]; ring)
    rcases hπ.dvd_or_dvd (this ▸ hd.mul_left a) with h1 | h1
    · exact hπ.not_isUnit (IsFractionRing.num_den_reduced A h h1 hd)
    · exact hs h1
  exact ⟨N, c * IsFractionRing.num A h, by rw [← map_pow, hc, map_mul, map_mul, ← e]; ring⟩
theorem tr_glob {K ι F L : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Field F]
    [Algebra (MvPolynomial ι K) F] [IsFractionRing (MvPolynomial ι K) F] [Field L] [Algebra F L]
    [Algebra (MvPolynomial ι K) L] [IsScalarTower (MvPolynomial ι K) F L] [FiniteDimensional F L]
    [Algebra K L] [IsScalarTower K (MvPolynomial ι K) L] (D : ι → Derivation K L L)
    (hD : ∀ i j, D i (algebraMap (MvPolynomial ι K) L (X j)) = if j = i then 1 else 0)
    (m : MvPolynomial ι K) (b : L) (c : ι → L)
    (hb : ∃ N, IsIntegral (MvPolynomial ι K) (algebraMap _ L m ^ N * b))
    (hc : ∀ j, ∃ N, IsIntegral (MvPolynomial ι K) (algebraMap _ L m ^ N * c j)) :
    ∃ (N : ℕ) (a : MvPolynomial ι K), algebraMap _ F m ^ N *
      Algebra.trace F L (b * Matrix.det (Matrix.of fun i j => D i (c j))) = algebraMap _ F a := by
  let A := MvPolynomial ι K
  have hp (i) (p : A) : D i (algebraMap A L p) = algebraMap A L (pderiv i p) := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [pderiv_C, map_zero, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, Pi.single_apply]
      rw [hD]
      split_ifs <;> simp
  refine ufd_den m _ fun π hπ hm => ?_
  obtain ⟨i0, hi0⟩ := ex_pderiv hπ
  let P : Ideal A := Ideal.span {π}
  have : P.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  let V := Localization.subalgebra.ofField F P.primeCompl P.primeCompl_le_nonZeroDivisors
  have : IsLocalization.AtPrime V P := Localization.subalgebra.isLocalization_ofField F _ _
  have : IsLocalRing V := IsLocalization.AtPrime.isLocalRing V P
  have : IsNoetherianRing V := IsLocalization.isNoetherianRing P.primeCompl V inferInstance
  have : IsFractionRing V F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl V F
  let p : V := algebraMap A V π
  have hp0 : p ≠ 0 := (map_ne_zero_iff _ (IsLocalization.injective V P.primeCompl_le_nonZeroDivisors)).2
    hπ.ne_zero
  have hmx : IsLocalRing.maximalIdeal V = Ideal.span {p} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P V, Ideal.map_span, Set.image_singleton]
  have : IsDiscreteValuationRing V := ((IsDiscreteValuationRing.TFAE V fun h => hp0 (by
    rw [← Ideal.span_singleton_eq_bot, ← hmx]; exact IsLocalRing.isField_iff_maximalIdeal_eq.1 h)).out 5 1).1
      (⟨p, hmx⟩ : (IsLocalRing.maximalIdeal V).IsPrincipal)
  have hirr : Irreducible p := (IsDiscreteValuationRing.irreducible_iff_uniformizer p).2 hmx
  let _ : Algebra ℚ V := ((algebraMap A V).comp (algebraMap ℚ A)).toAlgebra
  have hAV (a : A) : algebraMap V L (algebraMap A V a) = algebraMap A L a :=
    (IsScalarTower.algebraMap_apply A V L a).symm
  have hu (s : A) (hs : ¬ π ∣ s) : ∃ u : V, algebraMap A L s * algebraMap V L u = 1 := by
    obtain ⟨u, hu⟩ := (IsLocalization.map_units V
      (⟨s, fun h => hs (Ideal.mem_span_singleton.1 h)⟩ : P.primeCompl)).exists_right_inv
    exact ⟨u, by rw [← hAV, ← map_mul, hu, map_one]⟩
  have hV (i) (a : V) : ∃ b : V, D i (algebraMap V L a) = algebraMap V L b := by
    obtain ⟨⟨x, s⟩, h⟩ := IsLocalization.surj P.primeCompl a
    obtain ⟨u, hu⟩ := hu s fun h => s.2 (Ideal.mem_span_singleton.2 h)
    have := congrArg (fun z => D i (algebraMap V L z)) h
    simp only [map_mul, hAV, Derivation.leibniz, hp, smul_eq_mul] at this
    refine ⟨u * (algebraMap A V (pderiv i x) - a * algebraMap A V (pderiv i s)), ?_⟩
    simp only [map_mul, map_sub, hAV]
    linear_combination algebraMap V L u * this - D i (algebraMap V L a) * hu
  have hint (z : L) (h : ∃ N, IsIntegral A (algebraMap _ L m ^ N * z)) : IsIntegral V z := by
    obtain ⟨N, h⟩ := h
    obtain ⟨u, hu⟩ := hu m hm
    have := ((isIntegral_algebraMap (x := u)).pow N).mul (h.tower_top (A := V))
    rwa [← mul_assoc, ← mul_pow, mul_comm _ (algebraMap A L m), hu, one_pow, one_mul] at this
  obtain ⟨u, hu⟩ := hu _ hi0
  let r : ι → V := fun i => if i = i0 then 0 else - u * algebraMap A V (pderiv i π)
  let D1 : ι → Derivation K L L := fun i => D i + algebraMap V L (r i) • D i0
  let D2 : ι → Derivation K L L := Function.update D1 i0 (algebraMap V L p • D i0)
  have h3 (a : V) : ∃ b : V, D2 i0 (algebraMap V L a) = algebraMap V L (p * b) := by
    obtain ⟨b, hb⟩ := hV i0 a
    exact ⟨b, by simp [D2, hb, -algebraMap_smul]⟩
  obtain ⟨t, ht⟩ := tr_loc (F := F) p hirr D2 i0 (fun i a => by
      by_cases h : i = i0
      · subst h; exact ⟨_, (h3 a).choose_spec⟩
      obtain ⟨b, hb⟩ := hV i a
      obtain ⟨b', hb'⟩ := hV i0 a
      exact ⟨b + r i * b', by simp [D2, D1, h, hb, hb', -algebraMap_smul]⟩)
    (fun i => by
      by_cases h : i = i0
      · subst h; exact h3 p
      refine ⟨0, ?_⟩
      simp only [D2, D1, Function.update_of_ne h, r, if_neg h, p, hAV, Derivation.add_apply,
        Derivation.smul_apply, hp, map_mul, map_neg, map_zero, smul_eq_mul]
      linear_combination (- algebraMap A L (pderiv i π)) * hu) h3 b c (hint b hb) fun j => hint _ (hc j)
  have hdet : Matrix.det (Matrix.of fun i j => D2 i (c j)) =
      algebraMap V L p * Matrix.det (Matrix.of fun i j => D i (c j)) := by
    have e1 : Matrix.det (Matrix.of fun i j => D1 i (c j)) = Matrix.det (Matrix.of fun i j => D i (c j)) :=
      Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => algebraMap V L (r i)) i0 (by simp [r])
        fun i j => by simp [D1, -algebraMap_smul]
    have e2 : (Matrix.of fun i j => D2 i (c j)) = (Matrix.of fun i j => D1 i (c j)).updateRow i0
        (algebraMap V L p • (Matrix.of fun i j => D1 i (c j)) i0) := by
      ext i j
      by_cases h : i = i0
      · subst h; simp [D2, D1, r, -algebraMap_smul]
      · simp [D2, h]
    rw [e2, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, e1]
  rw [hdet, mul_left_comm, IsScalarTower.algebraMap_apply V F L, ← Algebra.smul_def, map_smul, map_mul (algebraMap V F),
    smul_eq_mul] at ht
  have ht := mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective V F)).2 hp0) ht
  obtain ⟨⟨x, s⟩, h⟩ := IsLocalization.surj P.primeCompl t
  refine ⟨x, s, fun h => s.2 (Ideal.mem_span_singleton.2 h), ?_⟩
  rw [ht]
  exact congrArg (algebraMap V F) h
end PerfectRingCohomology.T
end
end
section
open MvPolynomial
noncomputable section
namespace PerfectRingCohomology.T
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] {d : ℕ}
theorem trace_top_form_on_chart (u : Fin d → L) (hu : AlgebraicIndependent K u) (F : IntermediateField K L)
    (hF : F = IntermediateField.adjoin K (Set.range u)) [FiniteDimensional F L] :
    (∀ y : Fin d → L, ∃ E : Derivation K L L, ∀ b, E (u b) = y b) ∧
    ∀ (D : Fin d → Derivation K L L) (_ : ∀ i j, D i (u j) = if j = i then 1 else 0)
      (m : MvPolynomial (Fin d) K) (b : L) (c : Fin d → L)
      (_ : ∃ N, (aeval (R := K) u).toRingHom.IsIntegralElem (aeval u m ^ N * b))
      (_ : ∀ j, ∃ N, (aeval (R := K) u).toRingHom.IsIntegralElem (aeval u m ^ N * c j)),
      ∃ (N : ℕ) (a : MvPolynomial (Fin d) K), aeval u m ^ N *
        (Algebra.trace F L (b * Matrix.det (Matrix.of fun i j => D i (c j))) : L) = aeval u a := by
  subst hF
  let F := IntermediateField.adjoin K (Set.range u)
  let A := MvPolynomial (Fin d) K
  let _ : Algebra A L := (aeval (R := K) u).toRingHom.toAlgebra
  let _ : Algebra A F := ((aeval (R := K) u).toRingHom.codRestrict F fun p =>
    (IntermediateField.mem_adjoin_range_iff K u _).2 ⟨p, 1, by simp⟩).toAlgebra
  have : IsScalarTower A F L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K A L := .of_algebraMap_eq fun a => ((aeval (R := K) u).commutes a).symm
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 fun a b h =>
    hu (congrArg Subtype.val h)
  have : IsFractionRing A F := IsFractionRing.of_field A F fun z => by
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_range_iff K u _).1 z.2
    exact ⟨r, s, Subtype.ext h⟩
  have hX (j) : algebraMap A L (X j) = u j := aeval_X u j
  refine ⟨fun y => ?_, fun D hD m b c hb hc => ?_⟩
  · have : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
    have : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A F L
    let δ : Derivation K A L := mkDerivation K y
    have h := KaehlerDifferential.isBaseChange_of_formallyEtale K A L
    refine ⟨(h.lift δ.liftKaehlerDifferential).compDer (KaehlerDifferential.D K L), fun b => ?_⟩
    rw [← hX]
    change h.lift _ (KaehlerDifferential.D K L _) = _
    rw [← KaehlerDifferential.map_D K K A L, h.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
    exact mkDerivation_X K y b
  · obtain ⟨N, a, h⟩ := tr_glob (F := F) D (fun i j => by rw [hX, hD]) m b c hb hc
    exact ⟨N, a, congrArg Subtype.val h⟩
def mons (x : Fin (d + 1) → L) (J : Finset (Fin (d + 1))) : Set L :=
  {z | ∃ n : Fin (d + 1) → ℤ, ∑ a, n a = 0 ∧ (∀ j ∉ J, 0 < n j) ∧ z = ∏ a, x a ^ n a}
omit [CharZero K] in
theorem der_mon (E : Derivation K L L) {ι : Type} (s : Finset ι) (x : ι → L) (hx : ∀ a, x a ≠ 0)
    (e : ι → L) (h : ∀ a, E (x a) = e a * x a) (n : ι → ℤ) :
    E (∏ a ∈ s, x a ^ n a) = (∑ a ∈ s, n a * e a) * ∏ a ∈ s, x a ^ n a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih, Derivation.leibniz_zpow, h,
      zpow_sub_one₀ (hx a)]
    have := hx a
    simp only [smul_eq_mul, zsmul_eq_mul]; field_simp; ring
theorem ex_res (x : Fin (d + 1) → L) (hx : ∀ a, x a ≠ 0) (h0 : x 0 = 1) (E : Fin d → Derivation K L L)
    (hE : ∀ a b, E a (x b.succ) = if b = a then x b.succ else 0) :
    ∃ τ : L →ₗ[K] K, τ 1 = 1 ∧ ∀ n : Fin (d + 1) → ℤ, ∑ a, n a = 0 → n ≠ 0 → τ (∏ a, x a ^ n a) = 0 := by
  classical
  have hm (a) (n : Fin (d + 1) → ℤ) : E a (∏ a, x a ^ n a) = (n a.succ : K) • ∏ a, x a ^ n a := by
    rw [der_mon (E a) _ x hx (fun k => if k = a.succ then 1 else 0) fun k => by
      refine Fin.cases ?_ (fun b => ?_) k
      · simp [h0, (Fin.succ_ne_zero a).symm]
      · simp [hE]]
    simp [Algebra.smul_def]
  let T := {n : Fin (d + 1) → ℤ | ∑ a, n a = 0 ∧ n ≠ 0}
  let mon := fun n : Fin (d + 1) → ℤ => ∏ a, x a ^ n a
  have h1 (s : Finset (Fin (d + 1) → ℤ)) (hs : ↑s ⊆ T) : (1 : L) ∉ Submodule.span K (mon '' s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn ih =>
      intro h
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.mem_span_insert] at h
      obtain ⟨c, z, hz, e⟩ := h
      obtain ⟨h2, h3⟩ := hs (Finset.mem_insert_self n s)
      obtain ⟨a, ha⟩ : ∃ a : Fin d, n a.succ ≠ 0 := by
        by_contra! h
        refine h3 (funext fun k => Fin.cases ?_ h k)
        simpa [Fin.sum_univ_succ, h] using h2
      have hz' : E a z ∈ Submodule.span K (mon '' s) := by
        clear e
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨m, hm', rfl⟩ := hz
          rw [hm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm', rfl⟩)
        | zero => simp
        | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
        | smul c _ _ h => rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ h
      have e2 := congrArg (E a) e
      rw [Derivation.map_one_eq_zero, map_add, Derivation.map_smul, hm] at e2
      refine ih (fun _ h => hs (Finset.mem_insert_of_mem h)) ?_
      have e3 : (n a.succ : K) • (1 : L) = (n a.succ : K) • z - E a z := by
        rw [e, smul_add, smul_comm]; exact eq_sub_of_add_eq (by rw [add_right_comm, ← e2, zero_add])
      exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 ha)).1
        (e3 ▸ sub_mem (Submodule.smul_mem _ _ hz) hz')
  have h2 : (1 : L) ∉ Submodule.span K (mon '' T) := fun h => by
    obtain ⟨t, ht, h⟩ := Submodule.mem_span_finite_of_mem_span h
    obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.1 ht
    exact h1 s hs (by simpa using h)
  obtain ⟨τ, h3, h4⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h2 inferInstance
  refine ⟨(τ 1)⁻¹ • τ, by simp [h3], fun n h h' => ?_⟩
  have : τ (mon n) ∈ (⊥ : Submodule K K) := h4 ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨n, ⟨h, h'⟩, rfl⟩)
  simp [show τ (∏ a, x a ^ n a) = 0 from this]
omit [CharZero K] in
theorem adj_eq (x : Fin (d + 1) → L) (hx : ∀ a, x a ≠ 0) (h0 : x 0 = 1) (i : Fin (d + 1)) :
    IntermediateField.adjoin K (Set.range x) =
      IntermediateField.adjoin K (Set.range fun b => x (i.succAbove b) / x i) := by
  have h (a) : x a / x i ∈ IntermediateField.adjoin K (Set.range fun b => x (i.succAbove b) / x i) := by
    refine Fin.succAboveCases i ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [div_self (hx i)]; exact one_mem _
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨a, rfl⟩
    have := div_mem (h a) (h 0)
    rwa [div_div_div_cancel_right₀ (hx i), h0, div_one] at this
  · rintro _ ⟨a, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
end PerfectRingCohomology.T
end
end
section
open MvPolynomial
noncomputable section
namespace PerfectRingCohomology.T
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] {d : ℕ}
theorem det_minor (r : Fin (d + 1) → Fin d → L) (h : ∑ k, r k = 0) (i : Fin (d + 1)) :
    Matrix.det (Matrix.of fun a j => r a.succ j) =
      (-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun a j => r (i.succAbove a) j) := by
  let v : Fin (d + 1) → L := Pi.single 0 1 - Pi.single i 1
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) L := Matrix.of fun k => Fin.cons (v k) (r k)
  have h0 : M.det = 0 := Matrix.exists_vecMul_eq_zero_iff.1 ⟨1, one_ne_zero, funext fun j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [M, v, Matrix.vecMul, dotProduct]
    · simpa [M, Matrix.vecMul, dotProduct] using congrFun h j⟩
  rw [Matrix.det_succ_column_zero] at h0
  simp only [M, v, Matrix.of_apply, Fin.cons_zero, Pi.sub_apply, Pi.single_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h0
  rw [sub_eq_zero, Fin.val_zero, pow_zero, one_mul] at h0
  exact h0
def degreeZeroLaurentMonomials (x : Fin (d + 1) → L) (hx : ∀ a, x a ≠ 0) (J : Finset (Fin (d + 1))) : Submonoid L where
  carrier := {z | ∃ n : Fin (d + 1) → ℤ, ∑ a, n a = 0 ∧ (∀ j ∉ J, 0 ≤ n j) ∧ z = ∏ a, x a ^ n a}
  one_mem' := ⟨0, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨n, h1, h2, rfl⟩ ⟨m, h3, h4, rfl⟩
    exact ⟨n + m, by simp [Finset.sum_add_distrib, h1, h3], fun j hj => add_nonneg (h2 j hj) (h4 j hj),
      by simp [zpow_add₀ (hx _), Finset.prod_mul_distrib]⟩
theorem div_degreeZeroLaurentMonomials (x : Fin (d + 1) → L) (hx : ∀ a, x a ≠ 0) {J : Finset (Fin (d + 1))} (k) {i} (hi : i ∈ J) :
    x k / x i ∈ degreeZeroLaurentMonomials x hx J := by
  refine ⟨Pi.single k 1 - Pi.single i 1, by simp, fun j hj => ?_, ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp only [Pi.sub_apply, Pi.single_apply, if_neg this]; split_ifs <;> simp
  · simp [zpow_sub₀ (hx _), Pi.single_apply]
theorem prod_div_mul_mem_mons (x : Fin (d + 1) → L) (hx : ∀ a, x a ≠ 0) {J : Finset (Fin (d + 1))} {i} (hi : i ∈ J)
    {z} (hz : z ∈ degreeZeroLaurentMonomials x hx J) : (∏ k, x k / x i) * z ∈ mons x J := by
  obtain ⟨n, h1, h2, rfl⟩ := hz
  refine ⟨n + 1 - Pi.single i (d + 1), by simp [Finset.sum_add_distrib, h1], fun j hj => ?_, ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    have := h2 j hj
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Pi.single_eq_of_ne ‹j ≠ i›]; omega
  · simp [zpow_sub₀ (hx _), zpow_add₀ (hx _), Pi.single_apply, Finset.prod_mul_distrib]
    ring
theorem trace_top_form_from_face (x : Fin (d + 1) → L) (hx : ∀ a, x a ≠ 0) (h0 : x 0 = 1) (E : Fin d → Derivation K L L)
    (hE : ∀ a b, E a (x b.succ) = if b = a then x b.succ else 0)
    [FiniteDimensional (IntermediateField.adjoin K (Set.range x)) L] (J : Finset (Fin (d + 1))) (i)
    (hi : i ∈ J) (hu : AlgebraicIndependent K fun b => x (i.succAbove b) / x i) (b : L) (c : Fin d → L)
    (hb : ∃ N, (aeval (R := K) fun b => x (i.succAbove b) / x i).toRingHom.IsIntegralElem
      ((∏ k ∈ J, x k / x i) ^ N * b))
    (hc : ∀ j, ∃ N, (aeval (R := K) fun b => x (i.succAbove b) / x i).toRingHom.IsIntegralElem
      ((∏ k ∈ J, x k / x i) ^ N * c j)) :
    (Algebra.trace (IntermediateField.adjoin K (Set.range x)) L
      (b * Matrix.det (Matrix.of fun a j => E a (c j))) : L) ∈ Submodule.span K (mons x J) := by
  let F := IntermediateField.adjoin K (Set.range x)
  let u := fun b => x (i.succAbove b) / x i
  let E' : Fin (d + 1) → Derivation K L L := Fin.cons (-∑ a, E a) E
  have hsum (z : L) : (∑ a, E a) z = ∑ a, E a z := 
    (congrFun (map_sum Derivation.coeFnAddMonoidHom E Finset.univ) z).trans (Finset.sum_apply _ _ _)
  have hE' (k l) : E' k (x l) = ((if l = k then 1 else 0) - if k = 0 then 1 else 0) * x l := by
    refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
    · simp [h0]
    · simp [E', hsum, hE]
    · simp [h0, (Fin.succ_ne_zero k).symm]
    · simp [E', hE]
  let D : Fin d → Derivation K L L := fun b => (u b)⁻¹ • E' (i.succAbove b)
  have hD (a b) : D a (u b) = if b = a then 1 else 0 := by
    have := hx i
    have := hx (i.succAbove a)
    have := hx (i.succAbove b)
    simp only [D, u, Derivation.smul_apply, Derivation.leibniz_div, hE', smul_eq_mul,
      if_neg (Fin.succAbove_ne i a).symm, Fin.succAbove_right_inj]
    by_cases h : b = a
    · subst h; simp only [if_true]; field_simp; ring
    · simp only [if_neg h]; field_simp; ring
  let m : MvPolynomial (Fin d) K := ∏ k ∈ J, Fin.insertNth (α := fun _ => MvPolynomial (Fin d) K) i 1 X k
  have hm : aeval u m = ∏ k ∈ J, x k / x i := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    refine Fin.succAboveCases i ?_ (fun k => ?_) k <;> simp [u, hx i]
  obtain ⟨N, a, h⟩ := (trace_top_form_on_chart u hu F (adj_eq x hx h0 i)).2 D hD m b c (hm ▸ hb) (hm ▸ hc)
  have hP : ∏ k, x k / x i = ∏ b, u b := by rw [Fin.prod_univ_succAbove _ i, div_self (hx i), one_mul]
  have hdet : Matrix.det (Matrix.of fun a j => E a (c j)) =
      ((-1) ^ (i : ℕ) * ∏ k, x k / x i) * Matrix.det (Matrix.of fun a j => D a (c j)) := by
    have := det_minor (fun k j => E' k (c j)) (by
      funext j; simp [E', Fin.sum_univ_succ, hsum]) i
    rw [hP, mul_assoc, ← Matrix.det_mul_column]
    refine this.trans ?_
    congr 2; ext a j
    have : u a ≠ 0 := div_ne_zero (hx _) (hx _)
    simp [D, this]
  have hF (k) : x k ∈ F := IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩
  let s : F := ⟨(-1) ^ (i : ℕ) * ∏ k, x k / x i,
    mul_mem (pow_mem (neg_mem (one_mem _)) _) (prod_mem fun k _ => div_mem (hF k) (hF i))⟩
  rw [hdet, mul_left_comm]
  change (Algebra.trace F L (s • _) : L) ∈ _
  rw [map_smul]
  change ((-1) ^ (i : ℕ) * ∏ k, x k / x i) * (Algebra.trace F L _ : L) ∈ _
  have hn : (∏ k ∈ J, x k / x i) ^ N ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ =>
    div_ne_zero (hx _) (hx _))
  rw [hm, ← eq_inv_mul_iff_mul_eq₀ hn] at h
  rw [h]
  have hy : ((∏ k ∈ J, x k / x i) ^ N)⁻¹ ∈ degreeZeroLaurentMonomials x hx J := by
    rw [← inv_pow, ← Finset.prod_inv_distrib]
    exact pow_mem (prod_mem fun k hk => by rw [inv_div]; exact div_degreeZeroLaurentMonomials x hx _ hk) _
  clear h
  induction a using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, mul_add]; exact add_mem hp hq
  | monomial e c =>
    have := Submodule.smul_mem (Submodule.span K (mons x J)) ((-1) ^ (i : ℕ) * c) (Submodule.subset_span
      (prod_div_mul_mem_mons x hx hi (mul_mem hy (prod_mem (t := e.support) fun k _ =>
        pow_mem (div_degreeZeroLaurentMonomials x hx (i.succAbove k) hi) (e k)))))
    convert this using 1
    rw [aeval_monomial, Algebra.smul_def, Finsupp.prod]
    simp only [map_mul, map_pow, map_neg, map_one, u]; ring
end PerfectRingCohomology.T
end
end
section
open MvPolynomial CategoryTheory
noncomputable section
namespace PerfectRingCohomology.T
theorem int_map {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D] {f : A →+* B}
    {g : C →+* D} (a : A →+* C) (b : B →+* D) (h : g.comp a = b.comp f) {z : B} (hz : f.IsIntegralElem z) :
    g.IsIntegralElem (b z) := by
  obtain ⟨p, hp, e⟩ := hz
  exact ⟨p.map a, hp.map _, by rw [Polynomial.eval₂_map, h, ← Polynomial.hom_eval₂, e, map_zero]⟩
theorem ringTop {R W : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing W] [IsDomain W] [Algebra R W]
    [Algebra.FiniteType R W] {d : ℕ} (t : Fin (d + 1) → Fin (d + 1) → W) (h1 : ∀ j, t j j = 1)
    (h2 : ∀ j k l, t j l = t j k * t k l)
    (hind : ∀ i, AlgebraicIndependent R fun b => t i (i.succAbove b))
    (good : Finset (Fin (d + 1)) → Fin (d + 1) → W → Prop)
    (hg : ∀ J i w, good J i w → ∃ N, (aeval (R := R) fun b => t i (i.succAbove b)).toRingHom.IsIntegralElem
      ((∏ k ∈ J, t i k) ^ N * w)) (hall : ∀ w, good Finset.univ 0 w) :
    ∃ τ : (⋀[W]^d Ω[W⁄R]) →ₗ[R] R, (∀ J i, i ∈ J → J ≠ Finset.univ → ∀ w v, good J i w →
      (∀ a, good J i (v a)) → τ (form R w v) = 0) ∧
      τ (form R (∏ i : Fin d, t i.succ 0) fun i => t 0 i.succ) ≠ 0 := by
  classical
  let K := FractionRing R
  let L := FractionRing W
  have : FaithfulSMul R W := (faithfulSMul_iff_algebraMap_injective R W).2 (hind 0).algebraMap_injective
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (by
    rw [IsScalarTower.algebraMap_eq R W L]
    exact (IsFractionRing.injective W L).comp (hind 0).algebraMap_injective)
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  let ι := algebraMap W L
  let x : Fin (d + 1) → L := fun k => ι (t 0 k)
  have hx (k) : x k ≠ 0 := left_ne_zero_of_mul_eq_one (b := ι (t k 0)) (by
    rw [← map_mul, ← h2, h1, map_one])
  have h0 : x 0 = 1 := by simp [x, h1]
  have ht (j k) : ι (t j k) = x k / x j := by
    rw [eq_div_iff (hx j), mul_comm, ← map_mul, ← h2]
  have hu (i) : AlgebraicIndependent K fun b => x (i.succAbove b) / x i := by
    have := ((hind i).map' (f := IsScalarTower.toAlgHom R W L) (IsFractionRing.injective W L)).extendScalars K
    convert this using 2 with b; exact (ht _ _).symm
  have hgL (J i w) (h : good J i w) : ∃ N, (aeval (R := K) fun b => x (i.succAbove b) / x i).toRingHom.IsIntegralElem
      ((∏ k ∈ J, x k / x i) ^ N * ι w) := by
    obtain ⟨N, h⟩ := hg J i w h
    refine ⟨N, ?_⟩
    have := int_map (g := (aeval (R := K) fun b => x (i.succAbove b) / x i).toRingHom)
      (MvPolynomial.map (algebraMap R K)) ι (by
        refine MvPolynomial.ringHom_ext (fun a => ?_) fun b => by simp [ht]
        simp [ι, ← IsScalarTower.algebraMap_apply]) h
    simpa only [map_mul, map_pow, map_prod, ht] using this
  let F := IntermediateField.adjoin K (Set.range x)
  have hF (k) : x k ∈ F := IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩
  let B := MvPolynomial (Fin (d + 1) × Fin (d + 1)) R
  let β : B →ₐ[R] W := aeval fun p => t p.1 p.2
  have βX (p) : β (X p) = t p.1 p.2 := aeval_X _ p
  have βC (a) : β (C a) = algebraMap R W a := aeval_C _ a
  let _ : Algebra B W := β.toRingHom.toAlgebra
  have : IsScalarTower R B W := .of_algebraMap_eq fun a => (β.commutes a).symm
  have hint : Algebra.IsIntegral B W := ⟨fun w => by
    obtain ⟨N, h⟩ := hg _ _ w (hall w)
    have h := int_map (g := β.toRingHom) (rename fun b => (0, Fin.succAbove 0 b)).toRingHom (RingHom.id W)
      (by refine MvPolynomial.ringHom_ext (fun a => ?_) fun b => ?_ <;> simp [βX, βC]) h
    have h' : IsIntegral B (algebraMap B W ((∏ k, X (k, 0)) ^ N) * ((∏ k, t 0 k) ^ N * w)) :=
      isIntegral_algebraMap.mul h
    have e : algebraMap B W ((∏ k, X (k, 0)) ^ N) = (∏ k, t k 0) ^ N := by
      change β _ = _; simp [βX]
    rwa [e, ← mul_assoc, ← mul_pow, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun k _ => by
      rw [mul_comm, ← h2, h1], one_pow, one_mul] at h'⟩
  have : Algebra.FiniteType B W := .of_restrictScalars_finiteType R B W
  have : Module.Finite B W := Algebra.IsIntegral.finite
  have hβ (b : B) : ι (β b) ∈ F ∧ ∀ z ∈ Submodule.span R (mons x Finset.univ),
      ι (β b) * z ∈ Submodule.span R (mons x Finset.univ) := by
    induction b using MvPolynomial.induction_on with
    | C a =>
      have : ι (β (C a)) = algebraMap R L a := by simp [βC, ι, ← IsScalarTower.algebraMap_apply]
      rw [this]
      exact ⟨IsScalarTower.algebraMap_apply R K L a ▸ F.algebraMap_mem _, fun z hz =>
        Algebra.smul_def a z ▸ Submodule.smul_mem _ a hz⟩
    | add p q hp hq =>
      simp only [map_add, add_mul]
      exact ⟨add_mem hp.1 hq.1, fun z hz => add_mem (hp.2 z hz) (hq.2 z hz)⟩
    | mul_X p k hp =>
      have : ι (β (p * X k)) = ι (β p) * (x k.2 / x k.1) := by simp [βX, ht]
      rw [this]
      refine ⟨mul_mem hp.1 (div_mem (hF _) (hF _)), fun z hz => mul_assoc _ _ z ▸ hp.2 _ ?_⟩
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨n, e1, -, e2⟩ := mul_mem (div_degreeZeroLaurentMonomials x hx k.2 (Finset.mem_univ k.1))
          (show z ∈ degreeZeroLaurentMonomials x hx Finset.univ from hz.imp fun n h => ⟨h.1, by simp, h.2.2⟩)
        exact Submodule.subset_span ⟨n, e1, by simp, e2⟩
      | zero => simp
      | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
      | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  have : Algebra.IsAlgebraic F L := ⟨fun z => by
    have hi (w : W) : IsIntegral F (ι w) := int_map (g := algebraMap F L)
      ((ι.comp β.toRingHom).codRestrict F fun b => (hβ b).1) ι rfl (hint.1 w)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective W z
    rw [div_eq_mul_inv]; exact ((hi a).mul (hi b).inv).isAlgebraic⟩
  have : Algebra.EssFiniteType W L := .of_isLocalization L (nonZeroDivisors W)
  have : Algebra.EssFiniteType R L := .comp R W L
  have : IsScalarTower R F L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType F L := .of_comp R F L
  have : FiniteDimensional F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  choose E hE using fun a : Fin d => (trace_top_form_on_chart (fun b => x (Fin.succAbove 0 b) / x 0) (hu 0) F
    (adj_eq x hx h0 0)).1 fun b => if b = a then x b.succ else 0
  have hE (a b) : E a (x b.succ) = if b = a then x b.succ else 0 := by simpa [h0] using hE a b
  obtain ⟨σ, σ1, σ0⟩ := ex_res x hx h0 E hE
  let δ : Fin d → Ω[W⁄R] →ₗ[W] L := fun a =>
    (((E a).restrictScalars R).compAlgebraMap W).liftKaehlerDifferential
  let A0 : (Fin d → L) [⋀^Fin d]→ₗ[W] L :=
    { (Matrix.detRowAlternating (n := Fin d) (R := L)).toMultilinearMap.restrictScalars W with
      map_eq_zero_of_eq' := (Matrix.detRowAlternating (n := Fin d) (R := L)).map_eq_zero_of_eq' }
  let A : Ω[W⁄R] [⋀^Fin d]→ₗ[W] L := A0.compLinearMap (LinearMap.pi δ)
  let Φ : (⋀[W]^d Ω[W⁄R]) →ₗ[W] L := exteriorPower.alternatingMapLinearEquiv A
  have hΦ (w v) : Φ (form R w v) = ι w * Matrix.det (Matrix.of fun a j => E a (ι (v j))) := by
    rw [form, map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Algebra.smul_def,
      ← Matrix.det_transpose]
    congr 1
    change Matrix.det _ = _
    congr 1; ext i j
    exact Derivation.liftKaehlerDifferential_comp_D _ _
  let Ψ : (⋀[W]^d Ω[W⁄R]) →ₗ[R] L :=
    (F.val.toLinearMap.restrictScalars R) ∘ₗ ((Algebra.trace F L).restrictScalars R) ∘ₗ Φ.restrictScalars R
  have hΨ (J i) (hi : i ∈ J) (w v) (hw : good J i w) (hv : ∀ a, good J i (v a)) :
      Ψ (form R w v) ∈ Submodule.span K (mons x J) := by
    change (Algebra.trace F L (Φ _) : L) ∈ _
    rw [hΦ]
    exact trace_top_form_from_face x hx h0 E hE J i hi (hu i) _ _ (hgL _ _ _ hw) fun j => hgL _ _ _ (hv j)
  have hΨ' (ω) (w : W) : Ψ (w • ω) ∈ Submodule.span K (mons x Finset.univ) := by
    have : ω ∈ Submodule.span W _ := (exteriorPower.ιMulti_span_of_span W d _
      (KaehlerDifferential.span_range_derivation R W)).ge trivial
    induction this using Submodule.span_induction generalizing w with
    | mem ω h =>
      obtain ⟨a, ha, rfl⟩ := h
      choose v hv using fun i => ha ⟨i, rfl⟩
      obtain rfl : a = fun i => KaehlerDifferential.D R W (v i) := funext fun i => (hv i).symm
      exact hΨ _ 0 (Finset.mem_univ _) w v (hall w) fun a => hall _
    | zero => simp
    | add _ _ _ _ h h' => rw [smul_add, map_add]; exact add_mem (h w) (h' w)
    | smul c _ _ h => rw [smul_smul]; exact h _
  obtain ⟨c, hc0, hc⟩ : ∃ c : R, c ≠ 0 ∧ ∀ ω, c • Ψ ω ∈ Submodule.span R (mons x Finset.univ) := by
    have : Module.Finite B (⋀[W]^d Ω[W⁄R]) := .trans W _
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := ⋀[W]^d Ω[W⁄R])
    choose c hc using fun ω => multiple_mem_span_of_mem_localization_span (nonZeroDivisors R) K _ _
      (one_smul W ω ▸ hΨ' ω 1 : Ψ ω ∈ _)
    refine ⟨(∏ ω ∈ s, c ω : nonZeroDivisors R), nonZeroDivisors.coe_ne_zero _, fun ω => ?_⟩
    have : ω ∈ Submodule.span B (s : Set _) := hs.ge trivial
    induction this using Submodule.span_induction with
    | mem ω h =>
      rw [← Finset.prod_erase_mul _ _ h, Submonoid.coe_mul, mul_smul]
      exact Submodule.smul_mem _ _ (hc ω)
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
    | smul b ω _ h =>
      have : Ψ (b • ω) = ι (β b) * Ψ ω := by
        rw [← algebraMap_smul W b ω]
        change (Algebra.trace F L (Φ (β b • ω)) : L) = _
        rw [map_smul, Algebra.smul_def]
        change (Algebra.trace F L ((⟨ι (β b), (hβ b).1⟩ : F) • Φ ω) : L) = _
        rw [map_smul]; rfl
      rw [this, ← mul_smul_comm]; exact (hβ b).2 _ h
  let τ : (⋀[W]^d Ω[W⁄R]) →ₗ[R] K := σ.restrictScalars R ∘ₗ (c • Ψ)
  have hτ (ω) : τ ω ∈ LinearMap.range (Algebra.linearMap R K) := by
    refine (Submodule.span_le (p := (LinearMap.range (Algebra.linearMap R K)).comap
      (σ.restrictScalars R))).2 ?_ (hc ω)
    rintro _ ⟨n, e, -, rfl⟩
    by_cases h : n = 0
    · exact ⟨1, by simp [h, σ1]⟩
    · exact ⟨0, by simp [σ0 n e h]⟩
  have inj := IsFractionRing.injective R K
  have e (ω) : algebraMap R K (τ.codRestrictOfInjective _ inj hτ ω) = c • σ (Ψ ω) :=
    (LinearMap.codRestrictOfInjective_comp_apply τ _ inj hτ ω).trans (map_smul (σ.restrictScalars R) c _)
  refine ⟨τ.codRestrictOfInjective _ inj hτ, fun J i hi hJ w v hw hv => inj ?_, fun h => ?_⟩
  · have : σ (Ψ (form R w v)) = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker σ)).2 ?_ (hΨ J i hi w v hw hv)
      rintro _ ⟨n, e, h, rfl⟩
      obtain ⟨j, hj⟩ : ∃ j, j ∉ J := by
        by_contra! h; exact hJ (Finset.eq_univ_of_forall h)
      exact σ0 n e fun h' => (h j hj).ne' (congrFun h' j)
    rw [e, this, smul_zero, map_zero]
  · have e1 : Φ (form R (∏ i : Fin d, t i.succ 0) fun i => t 0 i.succ) = 1 := by
      rw [hΦ]
      have : (Matrix.of fun a j : Fin d => E a (ι (t 0 j.succ))) = Matrix.diagonal fun a => x a.succ := by
        ext a j; simp only [Matrix.of_apply, Matrix.diagonal_apply]
        refine (hE a j).trans ?_
        by_cases h : a = j
        · simp [h]
        · simp [h, Ne.symm h]
      rw [this, Matrix.det_diagonal, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ => by rw [ht, h0, one_div, inv_mul_cancel₀ (hx _)]
    have e2 : Ψ (form R (∏ i : Fin d, t i.succ 0) fun i => t 0 i.succ) = (Module.finrank F L : K) • 1 := by
      change (Algebra.trace F L (Φ _) : L) = _
      rw [e1, ← map_one (algebraMap F L), Algebra.trace_algebraMap]; simp [Algebra.smul_def, map_natCast (algebraMap K L)]
    have := e (form R (∏ i : Fin d, t i.succ 0) fun i => t 0 i.succ)
    rw [h, map_zero, e2, map_smul, σ1, Algebra.smul_def, smul_eq_mul, mul_one] at this
    exact mul_ne_zero ((map_ne_zero_iff _ inj).2 hc0) (Nat.cast_ne_zero.2 Module.finrank_pos.ne') this.symm
open AlgebraicGeometry in
theorem topFormFunctionalIntegral_holds : TopFormFunctionalIntegral := by
  intro R _ _ _ X f d P _ hP
  let U := (Finset.univ : Finset (Fin (d + 1)))
  have := nonempty_UJ_of_indep P hP U
  have := sec_dom (f := f) (P.ChartIntersection U)
  have hf (j) := (fin' P j).to_isIntegral
  have : Algebra.FiniteType R (P.W U) := by
    let _ := (Sec.res f (P.UJ_le_U_of_mem (Finset.mem_univ 0))).toRingHom.toAlgebra
    have := loc_res (P.aff 0) _ (P.UJ_le_U_of_mem (Finset.mem_univ 0)) (UJ_eq_basicOpen_of_mem P (Finset.mem_univ 0))
    have : IsScalarTower R (Sec f (P.U 0)) (P.W U) := .of_algebraMap_eq fun a =>
      ((Sec.res f (P.UJ_le_U_of_mem (Finset.mem_univ 0))).commutes a).symm
    have : Algebra.FiniteType R (Sec f (P.U 0)) := by
      have := ((P.fin 0).finiteType).comp (RingHom.finiteType_algebraMap.2
        (inferInstance : Algebra.FiniteType R (MvPolynomial (Fin (d + 1)) R)))
      rwa [show (aeval (R := R) (P.t 0)).toRingHom.comp (algebraMap R _) = algebraMap R _ from
        (aeval (R := R) (P.t 0)).comp_algebraMap, RingHom.finiteType_algebraMap] at this
    exact .trans this (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (∏ k, P.t 0 k)) _)
  obtain ⟨τ, h1, h2⟩ := ringTop (R := R) (fun j k => P.coordinateRatio (Finset.mem_univ j) k)
    (fun j => by simp [FiniteMapToProjectiveSpace.coordinateRatio, P.one]) (fun j k l => P.coc j k l _ _ _)
    (fun i => (hP i).map' (f := Sec.res f (P.UJ_le_U_of_mem (Finset.mem_univ i)))
      (map_injective_of_isIntegral X (homOfLE (P.UJ_le_U_of_mem (Finset.mem_univ i)))))
    (fun J i w => i ∈ J ∧ ∃ w', w = P.ρ (Finset.subset_univ J) w') (by
      rintro J i _ ⟨hi, w, rfl⟩
      let _ := (Sec.res f (P.UJ_le_U_of_mem hi)).toRingHom.toAlgebra
      have := loc_res (P.aff i) _ (P.UJ_le_U_of_mem hi) (UJ_eq_basicOpen_of_mem P hi)
      obtain ⟨N, a, h⟩ := IsLocalization.Away.surj (∏ k ∈ J, P.t i k) w
      refine ⟨N, ?_⟩
      have h3 := int_map (g := (aeval (R := R) fun b => P.coordinateRatio (Finset.mem_univ i) (i.succAbove b)).toRingHom)
        (RingHom.id _) (Sec.res f (P.UJ_le_U_of_mem (Finset.mem_univ i))).toRingHom
        (by refine MvPolynomial.ringHom_ext (fun a => ?_) fun b => ?_ <;> simp [FiniteMapToProjectiveSpace.coordinateRatio]) (hf i a)
      convert h3
      have := congrArg (P.ρ (Finset.subset_univ J)) h
      change P.ρ _ (w * Sec.res f _ _ ^ N) = P.ρ _ (Sec.res f _ _) at this
      simp only [FiniteMapToProjectiveSpace.ρ, map_mul, map_pow, map_prod, res_res] at this
      rw [mul_comm]; exact this)
    fun w => ⟨Finset.mem_univ _, w, (res_self f _ w).symm⟩
  exact ⟨τ, fun J ⟨i, hi⟩ hJ w v => h1 J i hi hJ _ _ ⟨hi, w, rfl⟩ fun a => ⟨hi, v a, rfl⟩, h2⟩
end PerfectRingCohomology.T
end
end
section
namespace PerfectRingCohomology.T
theorem topAll : RingFormOfFiniteMap ∧ ChartRingFunctoriality ∧ ExistsChartedCover ∧ ProjectiveNoetherNormalization ∧ TopFormFunctionalIntegral ∧ SmoothProjectiveBaseChange ∧ NormalDomainExtension ∧ NormalDomainExtensionAtPlace :=
  ⟨ringFormOfFiniteMap_holds, chartRingFunctoriality_holds, existsChartedCover_holds, projectiveNoetherNormalization_holds, topFormFunctionalIntegral_holds, smooth_projective_base_change, normalDomainExtension_holds, normalDomainExtensionAtPlace_holds⟩
end PerfectRingCohomology.T
end
