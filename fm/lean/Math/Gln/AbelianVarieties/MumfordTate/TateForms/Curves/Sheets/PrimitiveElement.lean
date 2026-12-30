import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.Curve
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.Part01

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG
open IntermediateField
open scoped NumberField

def NestedToBivariate (R : Type) [CommRing R] : Polynomial (Polynomial R) →+* MvPolynomial Bool R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X false)) (MvPolynomial.X true)

def BivariateToNested (R : Type) [CommRing R] : MvPolynomial Bool R →+* Polynomial (Polynomial R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) fun b => cond b Polynomial.X (Polynomial.C Polynomial.X)

theorem nestedToBivariate_comp_bivariateToNested (R : Type) [CommRing R] : (NestedToBivariate R).comp (BivariateToNested R) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [NestedToBivariate, BivariateToNested]
  · intro b; cases b <;> simp [NestedToBivariate, BivariateToNested]

theorem bivariateToNested_comp_nestedToBivariate (R : Type) [CommRing R] : (BivariateToNested R).comp (NestedToBivariate R) = RingHom.id _ := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact RingHom.ext fun r => by simp [NestedToBivariate, BivariateToNested]
    · simp [NestedToBivariate, BivariateToNested]
  · simp [NestedToBivariate, BivariateToNested]

def NestedBivariateEquiv (R : Type) [CommRing R] : Polynomial (Polynomial R) ≃+* MvPolynomial Bool R :=
  RingEquiv.ofRingHom (NestedToBivariate R) (BivariateToNested R) (nestedToBivariate_comp_bivariateToNested R) (bivariateToNested_comp_nestedToBivariate R)

theorem nestedToBivariate_X (R : Type) [CommRing R] : NestedToBivariate R Polynomial.X = MvPolynomial.X true := by
  simp [NestedToBivariate]

theorem map_nestedToBivariate {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (q : Polynomial (Polynomial R)) :
    (NestedToBivariate R q).map φ = NestedToBivariate S (q.map (Polynomial.mapRingHom φ)) := by
  have h : (MvPolynomial.map φ).comp (NestedToBivariate R) = (NestedToBivariate S).comp (Polynomial.mapRingHom (Polynomial.mapRingHom φ)) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext fun r => by simp [NestedToBivariate]
      · simp [NestedToBivariate]
    · simp [NestedToBivariate]
  exact RingHom.congr_fun h q

theorem eval_nestedToBivariate {R T : Type} [CommRing R] [CommRing T] (ψ : R →+* T) (y x : T) (q : Polynomial (Polynomial R)) :
    (NestedToBivariate R q).eval₂ ψ (cond · y x) = q.eval₂ (Polynomial.eval₂RingHom ψ x) y := by
  have h : (MvPolynomial.eval₂Hom ψ (cond · y x)).comp (NestedToBivariate R) =
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom ψ x) y := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext fun r => by simp [NestedToBivariate]
      · simp [NestedToBivariate]
    · simp [NestedToBivariate]
  exact RingHom.congr_fun h q

theorem degreeOf_nestedToBivariate_le_natDegree {R : Type} [CommRing R] [Nontrivial R] (q : Polynomial (Polynomial R)) :
    (NestedToBivariate R q).degreeOf true ≤ q.natDegree := by
  classical
  have h1 : ∀ a : Polynomial R,
      (Polynomial.eval₂RingHom (MvPolynomial.C : R →+* MvPolynomial Bool R) (MvPolynomial.X false) a).degreeOf true = 0 := by
    intro a
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_))
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_pow_of_ne _ (by decide)]
  rw [NestedToBivariate, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [h1, zero_add]
  refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_X, if_pos rfl, mul_one]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

set_option maxHeartbeats 1000000 in
theorem oPrim : SheetPrimitiveElement := by
  classical
  intro K _ _ p _ io x L m ω hx1 hxt hfin
  haveI := hfin
  letI iF : Algebra (Polynomial ℤ) ℚ⟮x⟯ := (Polynomial.aeval (AdjoinSimple.gen ℚ x)).toRingHom.toAlgebra
  haveI : IsFractionRing (Polynomial ℤ) ℚ⟮x⟯ := fractionRing_adjoinSimple_of_transcendental x hxt
  letI iL : Algebra (Polynomial ℤ) L := ((algebraMap ℚ⟮x⟯ L).comp (algebraMap (Polynomial ℤ) ℚ⟮x⟯)).toAlgebra
  haveI : IsScalarTower (Polynomial ℤ) ℚ⟮x⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hZ : ∀ q : Polynomial ℤ, ((algebraMap (Polynomial ℤ) L q : L) : ℂ_[p]) = Polynomial.aeval x q := by
    intro q; rw [← coe_aeval_adjoinSimple_gen₂ x q]; rfl
  haveI : FaithfulSMul (Polynomial ℤ) L := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq (Polynomial ℤ) ℚ⟮x⟯ L]
    exact (algebraMap ℚ⟮x⟯ L).injective.comp (IsFractionRing.injective (Polynomial ℤ) ℚ⟮x⟯))
  haveI : CharZero ℚ⟮x⟯ := charZero_of_injective_algebraMap (IsFractionRing.injective (Polynomial ℤ) ℚ⟮x⟯)
  haveI : Algebra.IsIntegral ℚ⟮x⟯ L := Algebra.IsIntegral.of_finite _ _
  haveI : Algebra.IsSeparable ℚ⟮x⟯ L := Algebra.IsSeparable.of_integral (F := ℚ⟮x⟯) L
  haveI : Algebra.IsAlgebraic ℚ⟮x⟯ L := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ⟮x⟯ L
  haveI : Algebra.IsAlgebraic (Polynomial ℤ) L :=
    (IsFractionRing.comap_isAlgebraic_iff (K := ℚ⟮x⟯)).mpr inferInstance
  obtain ⟨r, hr0, hr⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Polynomial ℤ) α).exists_integral_multiple
  letI iK : Algebra (Polynomial K) ℂ_[p] := (Polynomial.eval₂RingHom io x).toAlgebra
  letI : Algebra K ℂ_[p] := io.toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := K) (A := ℂ_[p]) fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ ℂ_[p]) (io.comp (algebraMap ℚ K))) q
  have hxt1 : Transcendental ℚ x := by convert hxt
  have hxK : Transcendental K x := hxt1.extendScalars K
  have hinj : Function.Injective (algebraMap (Polynomial K) ℂ_[p]) := fun a b h =>
    (transcendental_iff_injective.mp hxK) h
  haveI : Module.IsTorsionFree (Polynomial K) ℂ_[p] := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hint : ∀ z : L, IsIntegral (Polynomial ℤ) z → IsIntegral (Polynomial K) (z : ℂ_[p]) := by
    rintro z ⟨q, hqm, hq⟩
    refine ⟨q.map (Polynomial.mapRingHom (Int.castRingHom K)), hqm.map _, ?_⟩
    have hc : (algebraMap (Polynomial K) ℂ_[p]).comp (Polynomial.mapRingHom (Int.castRingHom K)) =
        (algebraMap L ℂ_[p]).comp (algebraMap (Polynomial ℤ) L) := by
      refine RingHom.ext fun a => ?_
      show Polynomial.eval₂ io x (a.map (Int.castRingHom K)) = ((algebraMap (Polynomial ℤ) L a : L) : ℂ_[p])
      rw [Polynomial.eval₂_map, hZ, Polynomial.aeval_def]
      congr 1
      exact RingHom.ext_int _ _
    rw [Polynomial.eval₂_map, hc]
    have h2 := Polynomial.hom_eval₂ q (algebraMap (Polynomial ℤ) L) (algebraMap L ℂ_[p]) z
    rw [hq, map_zero] at h2
    exact h2.symm
  obtain ⟨t₀, ht₀def⟩ : ∃ t : ℂ_[p], t = ((r • α : L) : ℂ_[p]) := ⟨_, rfl⟩
  have ht₀ : IsIntegral (Polynomial K) t₀ := ht₀def ▸ hint _ hr
  haveI : Algebra.IsAlgebraic ℤ K := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).mpr inferInstance
  choose den hden0 hden using fun c : K => (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) c).exists_integral_multiple
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = minpoly (Polynomial K) t₀ := ⟨_, rfl⟩
  have hg₀m : g₀.Monic := hg₀ ▸ minpoly.monic ht₀
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ∏ i ∈ Finset.range (g₀.natDegree + 1), ∏ j ∈ (g₀.coeff i).support,
      den ((g₀.coeff i).coeff j) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by
    rw [hN]; exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => hden0 _
  have hNK : (N : K) ≠ 0 := Int.cast_ne_zero.2 hN0
  have hNint : IsIntegral ℤ (N : K) := by simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := N)
  have hNc : ∀ i j, IsIntegral ℤ ((N : K) * (g₀.coeff i).coeff j) := by
    intro i j
    by_cases hi : i ∈ Finset.range (g₀.natDegree + 1)
    · by_cases hj : j ∈ (g₀.coeff i).support
      · obtain ⟨M, hM⟩ : den ((g₀.coeff i).coeff j) ∣ N := by
          rw [hN]
          exact (Finset.dvd_prod_of_mem (fun j => den ((g₀.coeff i).coeff j)) hj).trans
            (Finset.dvd_prod_of_mem (fun i => ∏ j ∈ (g₀.coeff i).support, den ((g₀.coeff i).coeff j)) hi)
        have e : (N : K) * (g₀.coeff i).coeff j = (M : K) * (den ((g₀.coeff i).coeff j) • (g₀.coeff i).coeff j) := by
          rw [hM, zsmul_eq_mul]; push_cast; ring
        rw [e]
        have hM' : IsIntegral ℤ (M : K) := by simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := M)
        exact hM'.mul (hden _)
      · rw [Polynomial.notMem_support_iff.1 hj, mul_zero]; exact isIntegral_zero
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g₀) (n := i) (by simp at hi; omega), Polynomial.coeff_zero, mul_zero]
      exact isIntegral_zero
  have hcoef : ∀ i j, IsIntegral ℤ ((g₀.coeff i).coeff j * (N : K) ^ (g₀.natDegree - i)) := by
    intro i j
    rcases Nat.eq_zero_or_pos (g₀.natDegree - i) with h | h
    · rw [h, pow_zero, mul_one]
      rcases (Nat.sub_eq_zero_iff_le.1 h).lt_or_eq with hlt | heq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_zero]; exact isIntegral_zero
      · rw [← heq, hg₀m.coeff_natDegree, Polynomial.coeff_one]
        split_ifs
        · exact isIntegral_one
        · exact isIntegral_zero
    · obtain ⟨k, hk⟩ : ∃ k, g₀.natDegree - i = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
      rw [hk, show (g₀.coeff i).coeff j * (N : K) ^ (k + 1) = ((N : K) * (g₀.coeff i).coeff j) * (N : K) ^ k by ring]
      exact (hNc i j).mul (hNint.pow k)
  obtain ⟨g', hg'⟩ : ∃ g, g = g₀.scaleRoots (Polynomial.C (N : K)) := ⟨_, rfl⟩
  have hg'm : g'.Monic := hg' ▸ (Polynomial.monic_scaleRoots_iff _).2 hg₀m
  obtain ⟨ϑL, hϑdef⟩ : ∃ z : L, z = (N : L) * (r • α) := ⟨_, rfl⟩
  have hϑ : (ϑL : ℂ_[p]) = algebraMap (Polynomial K) ℂ_[p] (Polynomial.C (N : K)) * t₀ := by
    rw [hϑdef, ht₀def, RingHom.algebraMap_toAlgebra, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, map_intCast]
    push_cast
    rfl
  have hϑint : IsIntegral (Polynomial ℤ) ϑL := by
    have h1 := isIntegral_algebraMap (R := Polynomial ℤ) (A := L) (x := (N : Polynomial ℤ))
    rw [map_intCast] at h1
    exact hϑdef ▸ h1.mul hr
  have hϑK := hint ϑL hϑint
  have hg'0 : Polynomial.aeval (ϑL : ℂ_[p]) g' = 0 := by
    rw [hϑ, hg']; exact Polynomial.scaleRoots_aeval_eq_zero (hg₀ ▸ minpoly.aeval _ _)
  have hmin : minpoly (Polynomial K) (ϑL : ℂ_[p]) = g' := by
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hϑK) hg'm
      (minpoly.isIntegrallyClosed_dvd hϑK hg'0) ?_).symm
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = minpoly (Polynomial K) (ϑL : ℂ_[p]) := ⟨_, rfl⟩
    have hμ0 : Polynomial.aeval (ϑL : ℂ_[p]) μ = 0 := hμ ▸ minpoly.aeval _ _
    have h2 : Polynomial.aeval t₀ (μ.scaleRoots (Polynomial.C (N : K)⁻¹)) = 0 := by
      have h3 := Polynomial.scaleRoots_aeval_eq_zero (r := Polynomial.C ((N : K)⁻¹)) hμ0
      rwa [hϑ, ← mul_assoc, ← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hNK, Polynomial.C_1, map_one, one_mul] at h3
    have h4 := Polynomial.natDegree_le_of_dvd (hg₀ ▸ minpoly.isIntegrallyClosed_dvd ht₀ h2)
      (Polynomial.scaleRoots_ne_zero (hμ ▸ minpoly.ne_zero hϑK) _)
    rw [← hμ, hg', Polynomial.natDegree_scaleRoots]
    rwa [Polynomial.natDegree_scaleRoots] at h4
  have hprime : Prime g' := hmin ▸ minpoly.prime_of_isIntegrallyClosed hϑK
  have hlift : g' ∈ Polynomial.lifts (Polynomial.mapRingHom (algebraMap (𝓞 K) K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have h5 : g'.coeff i ∈ Polynomial.lifts (algebraMap (𝓞 K) K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      rw [hg', Polynomial.coeff_scaleRoots, ← Polynomial.C_pow, Polynomial.coeff_mul_C]
      exact IsIntegralClosure.isIntegral_iff.1 (hcoef i j)
    exact (Polynomial.mem_lifts _).1 h5
  obtain ⟨G, hG, hGd, hGm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hg'm
  have hpos : 0 < G.natDegree := by rw [hGd, ← hmin]; exact minpoly.natDegree_pos hϑK
  have hO : ∀ c : 𝓞 K, ‖io (algebraMap (𝓞 K) K c)‖ ≤ 1 := fun c =>
    int_norm (R := ℤ) (S := K) io (fun r => by simpa using IsUltrametricDist.norm_intCast_le_one ℂ_[p] r)
      (IsIntegralClosure.isIntegral_iff.2 ⟨c, rfl⟩)
  have hA : ∀ a : Polynomial (𝓞 K), ‖Polynomial.eval₂ (io.comp (algebraMap (𝓞 K) K)) x a‖ ≤ 1 := by
    intro a
    rw [Polynomial.eval₂_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hO _) (by positivity) (pow_le_one₀ (norm_nonneg _) hx1)
  have hcomp : Polynomial.eval₂RingHom (io.comp (algebraMap (𝓞 K) K)) x =
      (algebraMap (Polynomial K) ℂ_[p]).comp (Polynomial.mapRingHom (algebraMap (𝓞 K) K)) := by
    refine RingHom.ext fun a => ?_
    show Polynomial.eval₂ _ x a = Polynomial.eval₂ io x (a.map _)
    rw [Polynomial.eval₂_map]
  have hcurve : OCurve io x (ϑL : ℂ_[p]) (NestedToBivariate (𝓞 K) G) := by
    refine ⟨?_, ⟨G.natDegree, hpos, ?_⟩, ?_, fun y hy => ?_⟩
    · rw [map_nestedToBivariate, hG]
      exact (MulEquiv.prime_iff (NestedBivariateEquiv K)).2 hprime
    · have he : G - Polynomial.X ^ G.natDegree = G.eraseLead := by
        have h := Polynomial.eraseLead_add_C_mul_X_pow G
        rw [hGm.leadingCoeff, Polynomial.C_1, one_mul] at h
        rw [sub_eq_iff_eq_add]; exact h.symm
      rw [← nestedToBivariate_X, ← map_pow, ← map_sub, he]
      exact (degreeOf_nestedToBivariate_le_natDegree _).trans_lt ((Polynomial.eraseLead_natDegree_le G).trans_lt (by omega))
    · rw [eval_nestedToBivariate, hcomp, ← Polynomial.eval₂_map, hG, ← Polynomial.aeval_def]
      exact hg'0
    · rw [eval_nestedToBivariate] at hy
      letI : Algebra (Polynomial (𝓞 K)) ℂ_[p] := (Polynomial.eval₂RingHom (io.comp (algebraMap (𝓞 K) K)) x).toAlgebra
      exact int_norm (RingHom.id ℂ_[p]) (fun a => hA a) ⟨G, hGm, hy⟩
  have hcF : algebraMap (Polynomial ℤ) ℚ⟮x⟯ ((N : Polynomial ℤ) * r) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℤ) ℚ⟮x⟯)).2 (mul_ne_zero (by exact_mod_cast hN0) hr0)
  have hϑα : ϑL = algebraMap (Polynomial ℤ) ℚ⟮x⟯ ((N : Polynomial ℤ) * r) • α := by
    rw [hϑdef]
    simp only [Algebra.smul_def]
    rw [← IsScalarTower.algebraMap_apply, map_mul, map_intCast]
    ring
  have hϑF : IntermediateField.adjoin ℚ⟮x⟯ ({ϑL} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have e : α = (algebraMap (Polynomial ℤ) ℚ⟮x⟯ ((N : Polynomial ℤ) * r))⁻¹ • ϑL := by
      rw [hϑα, inv_smul_smul₀ hcF]
    rw [e]
    exact IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self _ ϑL)
  have hϑalg : IsIntegral ℚ⟮x⟯ ϑL := Algebra.IsIntegral.isIntegral ϑL
  have hmemω : ∀ i, ∃ P : Polynomial ℚ⟮x⟯, Polynomial.aeval ϑL P = ω i := by
    intro i
    have h1 : ω i ∈ (IntermediateField.adjoin ℚ⟮x⟯ ({ϑL} : Set L)).toSubalgebra := by rw [hϑF]; simp
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hϑalg.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨P, hP⟩ := h1
    exact ⟨P, hP⟩
  choose P hP using hmemω
  choose b hbM hb using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℤ)) (P i)
  have hQ : ∀ i, Polynomial.aeval ϑL (IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℤ)) (P i)) =
      b i • ω i := by
    intro i
    rw [← Polynomial.aeval_map_algebraMap ℚ⟮x⟯, hb i, ← algebraMap_smul ℚ⟮x⟯ (b i) (P i), map_smul, hP i,
      algebraMap_smul]
  have hQ' : ∀ i, Polynomial.aeval ϑL (Polynomial.C (∏ j ∈ Finset.univ.erase i, b j) *
      IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℤ)) (P i)) =
      algebraMap (Polynomial ℤ) L (∏ j, b j) * ω i := by
    intro i
    rw [map_mul, Polynomial.aeval_C, hQ i, Algebra.smul_def, ← mul_assoc, ← map_mul,
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hcZ : Polynomial.eval₂RingHom (algebraMap ℤ ℂ_[p]) x = (algebraMap L ℂ_[p]).comp (algebraMap (Polynomial ℤ) L) :=
    RingHom.ext fun a => (hZ a).symm
  refine ⟨ϑL, ϑL.2, NestedToBivariate (𝓞 K) G, hcurve, ∏ j, b j, fun i => NestedToBivariate ℤ (Polynomial.C (∏ j ∈ Finset.univ.erase i, b j) *
      IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℤ)) (P i)),
    Finset.prod_ne_zero_iff.2 fun j _ => nonZeroDivisors.ne_zero (hbM j), fun i => ?_⟩
  rw [MvPolynomial.aeval_def, eval_nestedToBivariate, hcZ]
  have h1 := Polynomial.hom_eval₂ (Polynomial.C (∏ j ∈ Finset.univ.erase i, b j) *
      IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℤ)) (P i)) (algebraMap (Polynomial ℤ) L) (algebraMap L ℂ_[p]) ϑL
  rw [← Polynomial.aeval_def, hQ' i, map_mul] at h1
  rw [← hZ (∏ j, b j)]
  exact h1

end MumfordTateTateForms.LU
