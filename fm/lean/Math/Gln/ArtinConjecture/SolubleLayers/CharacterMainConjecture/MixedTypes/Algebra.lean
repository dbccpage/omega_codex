import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.TaylorCoefficients
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Integrality
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}

section
variable {Λ R R' R'' 𝔽 : Type} [CommRing Λ] [CommRing R] [CommRing R'] [CommRing R''] [Field 𝔽] {f : R →+* R'} {μ : Polynomial R} {x y r : R'}

def hm (f : R →+* R') (μ : Polynomial R) (x y : R') : R' := ∑ j ∈ range (μ.natDegree + 1), f (μ.coeff j) * x ^ j * y ^ (μ.natDegree - j)

theorem homogenization_mul_mul : hm f μ (r * x) (r * y) = r ^ μ.natDegree * hm f μ x y := by
  rw [hm, hm, mul_sum]
  exact sum_congr rfl fun j hj => by rw [← pow_mul_pow_sub r (mem_range_succ_iff.1 hj)]; ring

theorem hm_eq : hm f μ (x * y) y = y ^ μ.natDegree * μ.eval₂ f x := by
  have := homogenization_mul_mul (f := f) (μ := μ) (r := y) (x := x) (y := 1)
  rw [mul_one, mul_comm] at this
  rw [this]; simp [hm, Polynomial.eval₂_eq_sum_range]

theorem map_homogenization (g : R' →+* R'') : g (hm f μ x y) = hm (g.comp f) μ (g x) (g y) := by simp [hm]

theorem eval_homogenization_X (v : Fin 2 → R') : MvPolynomial.eval₂ f v (hm MvPolynomial.C μ (.X 0) (.X 1)) = hm f μ (v 0) (v 1) := by simp [hm]

theorem hm_scaleRoots [Nontrivial R] {μ : Polynomial Λ} (h : μ.Monic) (g : Λ →+* R) (v) :
    hm f ((μ.map g).scaleRoots v) x y = hm (f.comp g) μ x (f v * y) := by
  rw [hm, hm, Polynomial.natDegree_scaleRoots, h.natDegree_map]
  exact sum_congr rfl fun j _ => by simp [h.natDegree_map]; ring

theorem exists_root_of_hm_eq_zero [IsDomain R'] [IsIntegrallyClosed R'] (m : μ.Monic) (y0 : y ≠ 0) (h : hm f μ x y = 0) : ∃ r, x = r * y ∧ μ.eval₂ f r = 0 := by
  let i := algebraMap R' (FractionRing R')
  have i0 : i y ≠ 0 := by simpa [i]
  have := congrArg i h
  rw [map_homogenization, ← div_mul_cancel₀ (i x) i0, hm_eq, map_zero] at this
  obtain ⟨r, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R') (x := i x / i y)).1 ⟨_, m.map f, by simpa [i0, Polynomial.eval₂_map] using this⟩
  obtain rfl : r * y = x := IsFractionRing.injective R' (FractionRing R') (by rw [map_mul, e, div_mul_cancel₀ _ i0])
  exact ⟨r, rfl, by simpa [hm_eq, y0] using h⟩

theorem exists_irreducible [IsDomain Λ] (j : Λ →+* R) (hj : j.IsIntegral) (tw : R →+* 𝔽) {r : 𝔽} (h : tw.IsIntegralElem r) :
    ∃ ν : Polynomial Λ, ν.Monic ∧ Irreducible ν ∧ (ν.map j).eval₂ tw r = 0 := by
  algebraize [j, tw, tw.comp j]
  have i : IsIntegral Λ r := isIntegral_trans (A := R) r h
  exact ⟨_, minpoly.monic i, minpoly.irreducible i, by rw [Polynomial.eval₂_map]; exact minpoly.aeval Λ r⟩

theorem root_norm [CA.IsCNL R] (m : μ.Monic) (irr : Irreducible μ) (f : R →+* 𝕌 p) (le : ∀ x, ‖f x‖ ≤ 1) (lt : ∀ x, ¬ IsUnit x → ‖f x‖ < 1)
    {z} (h : μ.eval₂ f z = 0) : ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → IsUnit (μ.coeff 0)) := by
  rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at h
  obtain ⟨i, hi, b⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty (t := range μ.natDegree)
    ⟨0, mem_range.2 (m.natDegree_pos.2 irr.ne_one)⟩ fun i => f (μ.coeff i) * z ^ i
  rw [h, norm_neg, norm_mul, norm_pow, norm_pow] at b
  exact ⟨not_lt.1 fun n => (pow_lt_pow_right₀ n (mem_range.1 hi)).not_ge (b.trans (mul_le_of_le_one_left (by positivity) (le _))),
    fun e => by_contra fun n => (lt _ ((Integral.distinguished m irr n).mem (mem_range.1 hi))).not_ge (by simpa [e] using b)⟩

theorem integral_of_valuations [IsDomain Λ] [IsNoetherianRing Λ] [IsIntegrallyClosed Λ] (j : Λ →+* R) (hj : j.IsIntegral) (tw : R →+* 𝔽)
    (inj : Function.Injective (tw.comp j)) {x y : 𝔽}
    (h : ∀ (A : ValuationSubring 𝔽) (f : R →+* A), A.subtype.comp f = tw → (∀ a b, RegPair a b → IsUnit (f a) ∨ IsUnit (f b)) → ∃ a ∈ A, x = a * y) :
    ∃ μ : Polynomial R, μ.Monic ∧ hm tw μ x y = 0 := by
  algebraize [j, tw, tw.comp j]
  have := (faithfulSMul_iff_algebraMap_injective Λ 𝔽).2 inj
  have key : ∀ P : Ideal Λ, P.IsPrime → P.height ≤ 1 → y ∣ x ∧ ∃ s ∉ P, IsIntegral Λ (s • (x / y)) := fun P hP h1 => by
    let O := Localization.AtPrime P
    have hu : ∀ s : P.primeCompl, IsUnit (algebraMap Λ 𝔽 s) := fun s => Ne.isUnit (by
      rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact fun e => s.2 (e ▸ P.zero_mem))
    let _ : Algebra O 𝔽 := (IsLocalization.lift hu : O →+* 𝔽).toAlgebra
    have : IsScalarTower Λ O 𝔽 := .of_algebraMap_eq' (IsLocalization.lift_comp hu).symm
    have good : ∀ A : ValuationSubring 𝔽, (integralClosure O 𝔽).toSubring ≤ A.toSubring → ∃ a ∈ A, x = a * y := fun A hA => by
      let f : R →+* A := tw.codRestrict A fun r => hA ((IsIntegral.algebraMap (R := Λ) (B := 𝔽) (hj r)).tower_top (A := O))
      refine h A f rfl fun a b r => ?_
      by_contra! n
      let Q := (IsLocalRing.maximalIdeal A).comap f
      have le : Q.comap (algebraMap Λ R) ≤ P := fun s hs => by_contra fun n => hs (by
        convert (IsLocalization.map_units O (⟨s, n⟩ : P.primeCompl)).map ((algebraMap O 𝔽).codRestrict A fun r => hA isIntegral_algebraMap) using 1
        exact Subtype.ext (IsScalarTower.algebraMap_apply Λ O 𝔽 s))
      obtain ⟨Q₁, m1, l1⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem Q).2 n.1)
      have := m1.1.1
      obtain ⟨Q₀, m0, l0⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Q₁))
      have := m0.1.1
      have s1 := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := Λ) l1 (x := b) ⟨n.2, fun e => by
        obtain ⟨z, a, b⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes m1 e
        rw [Ideal.mem_span_singleton] at a b; exact a (r.2 z b)⟩ (hj b)
      have s0 := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := Λ) l0 (x := a) ⟨m1.1.2 (Ideal.subset_span rfl), fun e => by
        obtain ⟨z, a, b⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes m0 e; exact a (r.1.1 z b)⟩ (hj a)
      have := (Ideal.height_le_iff (n := 1)).1 h1 _ inferInstance (s1.trans_le le)
      simpa using (Ideal.height_le_iff (n := 0)).1 (ENat.lt_one_iff_eq_zero.1 this).le _ inferInstance s0
    have : IsIntegrallyClosedIn (integralClosure O 𝔽).toSubring 𝔽 := inferInstanceAs (IsIntegrallyClosedIn (integralClosure O 𝔽) 𝔽)
    have hi : IsIntegral O (x / y) := by_contra fun hc => by
      obtain ⟨A, hA, n⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure O 𝔽).toSubring) (x := x / y) hc
      obtain ⟨a, ha, e⟩ := good A hA
      by_cases y0 : y = 0 <;> simp [e, y0, ha] at n
    obtain ⟨s, hs⟩ := hi.exists_multiple_integral_of_isLocalization P.primeCompl
    exact ⟨(good ⊤ fun _ _ => trivial).elim fun a e => Dvd.intro_left a e.2.symm, s, s.2, hs⟩
  obtain ⟨μ, m, e⟩ := (Integral.isIntegral_of_height_one (x / y) fun P a b => (key P a b).2).tower_top (A := R)
  refine ⟨μ, m, ?_⟩
  rw [← div_mul_cancel_of_imp (a := x) (b := y) fun e => zero_dvd_iff.1 (e ▸ (key ⊥ inferInstance (by simp)).1), hm_eq]
  exact mul_eq_zero_of_right _ e

theorem nondeg_of_pairs (am : Ample K.toSubgroup T) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1)
    (rich : ∃ g h : K.toSubgroup, eps p g = 1 ∧ eps p h = 1 ∧ Indep p (toCl _ T g) (toCl _ T h))
    (f : Iwasawa W (Cl K.toSubgroup T) →+* R) [IsDomain R] (np : ∀ a b, RegPair a b → IsUnit (f a) ∨ IsUnit (f b))
    (ram : ∀ w ∈ T \ pPlaces p, ¬ w.IsDeep K → ∃ g : K.toSubgroup, ↑g ∈ w.I ∧ f (1 - of W (toCl _ T g)) ≠ 0) : Nondeg f := by
  have := zpFinite am.level
  have := (algebraMap W (𝕌 p)).charZero
  have two : ∀ {r : K.toSubgroup → Prop} (e : _ ≃+* _), (∃ g h, r g ∧ r h ∧ Indep p (toCl _ T g) (toCl _ T h)) →
      ∃ g, r g ∧ IsUnit (f (e (1 - of W (toCl _ T g)))) := fun e ⟨g, h, a, b, i⟩ =>
    (np _ _ ((i.regPair W).map e)).elim (⟨g, a, ·⟩) (⟨h, b, ·⟩)
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_⟩
  · by_cases c : w ∈ pPlaces p ∨ w.IsDeep K
    · exact two (.refl _) (am.pair w hw c)
    obtain ⟨w1, w2⟩ := not_or.1 c
    have nw : w ∉ T \ w.prime K := fun h => h.2 (w.mem_prime_self _)
    obtain ⟨g, hg, ne⟩ := ram w ⟨hw, w1⟩ w2
    let π := Cl.map (le_refl K.toSubgroup) (Set.diff_subset (s := T) (t := w.prime K))
    have : Finite π.toMonoidHom.ker := finite_ker am.level w1 w2
    obtain ⟨n, n0, (e : toCl _ T g ^ n = 1)⟩ := (π.toMonoidHom.ker.subtype.isOfFinOrder (isOfFinOrder_of_finite
      ⟨toCl _ T g, (map_toCl _ _ g).trans (by rw [← cl_coe]; exact cl_eq_one_of_mem_I nw hg)⟩)).exists_pow_eq_one
    obtain ⟨v, hv, φ, l, hφ, hl⟩ := am.reach _ (am.sdiff w1 w2).level ⟨Set.diff_subset, fun h => nw (h hw)⟩
    obtain ⟨k, hk, rfl⟩ : v ∈ w.prime K := by_contra fun h => hv.2 ⟨hv.1, h⟩
    obtain u | u := np _ _ (regPair_const (l := l.comp π) (g := toCl _ T φ) (by simpa [π] using hl) (Nat.cast_ne_zero.2 n0.ne'))
    · exact ⟨(⟨k, hk⟩ : K.toSubgroup)⁻¹ * φ * ⟨k, hk⟩, Place.mem_D_smul.1 hφ.mem_D, by rwa [map_mul (toCl _ T), map_mul (toCl _ T), map_inv, inv_mul_cancel_comm]⟩
    refine ⟨g, w.I_le_D hg, isUnit_of_dvd_unit ?_ u⟩
    rw [map_sub, map_one] at ne ⊢
    have z : ∑ i ∈ range n, f (of W (toCl _ T g)) ^ i = 0 := mul_left_cancel₀ ne (by rw [mul_neg_geom_sum, ← map_pow, ← map_pow, e]; simp)
    simpa [z] using dvd_sum (s := range n) fun i _ => one_sub_dvd_one_sub_pow (f (of W (toCl _ T g))) i
  · obtain ⟨d, hd⟩ := exists_dagger W mu am.level
    obtain ⟨g, hg, n⟩ := two d.toRingEquiv (am.pair w (am.level.pPlaces_subset hw) (.inl hw))
    refine ⟨g, hg, isUnit_of_dvd_unit (map_dvd f ⟨-of W (toCl _ T g)⁻¹, ?_⟩) n⟩
    change d _ = _
    rw [map_sub, hd, mul_neg, sub_mul, ← map_mul (of W)]; simp
  · obtain ⟨g, h, a, b, i⟩ := rich
    have ⟨l, m, l1, _, m1⟩ := i
    exact (np _ _ (i.regPair W)).elim (⟨g, a, fun h => l1 (l.toMonoidHom.isOfFinOrder h).eq_one', ·⟩)
      (⟨h, b, fun h => m1 (m.toMonoidHom.isOfFinOrder h).eq_one', ·⟩)

end
end ArtinSoluble.C.Mix.Wt0
