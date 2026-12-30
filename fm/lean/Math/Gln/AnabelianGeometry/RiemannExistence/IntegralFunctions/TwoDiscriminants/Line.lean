import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.TwoDiscriminants.FibreDiscriminant

noncomputable section

namespace NonPolarizableAndCovers

open Polynomial
open scoped Classical

section line

variable {m : ℕ}

def lineMap (x v : Fin m → ℂ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval (fun i => C (x i) + X * C (v i))

theorem eval_lineMap (x v : Fin m → ℂ) (q : MvPolynomial (Fin m) ℂ) (z : ℂ) :
    (lineMap x v q).eval z = MvPolynomial.eval (fun i => x i + z * v i) q := by
  have h1 : (Polynomial.aeval z).comp (lineMap x v) = MvPolynomial.aeval (fun i => x i + z * v i) := by
    rw [lineMap, MvPolynomial.comp_aeval]
    congr 1
    funext i
    simp
    ring
  have h2 := congrArg (fun φ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ => φ q) h1
  simpa [Polynomial.coe_aeval_eq_eval, MvPolynomial.coe_aeval_eq_eval] using h2

end line

section generic

variable {n : ℕ} (k : Subfield ℂ) (s : Fin n → ℂ)

abbrev Ak : Subalgebra k ℂ := Algebra.adjoin k (Set.range s)

def vA : Fin (n + 1) → Ak k s := Fin.cons 1 (fun j => ⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)

theorem twoDiscriminants_lemma3 (i : Fin (n + 1)) : ((vA k s i : Ak k s) : ℂ) = (Fin.cons (1 : ℂ) s : Fin (n + 1) → ℂ) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [vA]

variable (xk : Fin (n + 1) → k)

def psiL : MvPolynomial (Fin (n + 1)) k →ₐ[k] (Ak k s)[X] :=
  MvPolynomial.aeval (fun i => C (algebraMap k (Ak k s) (xk i)) + X * C (vA k s i))

theorem map_psiL (q : MvPolynomial (Fin (n + 1)) k) :
    (psiL k s xk q).map (Ak k s).val.toRingHom =
      lineMap (fun i => (xk i : ℂ)) (Fin.cons 1 s) (MvPolynomial.map k.subtype q) := by
  have : (Polynomial.mapRingHom (Ak k s).val.toRingHom).comp (psiL k s xk).toRingHom =
      (lineMap (fun i => (xk i : ℂ)) (Fin.cons 1 s)).toRingHom.comp (MvPolynomial.map k.subtype) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [psiL, lineMap]
      rfl
    · intro i
      simp [psiL, lineMap, twoDiscriminants_lemma3]
      rfl
  exact congrArg (fun φ => φ q) this

def w0m : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X 0 - MvPolynomial.C (xk 0)

abbrev Lw := Localization.Away (w0m k xk)

variable {k s}

theorem aevalEquiv_symm_s (hs : AlgebraicIndependent k s) (j : Fin n) :
    hs.aevalEquiv.symm (⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Ak k s) = MvPolynomial.X j := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  simp [AlgebraicIndependent.aevalEquiv_apply_coe]

def thetaA (hs : AlgebraicIndependent k s) : Ak k s →ₐ[k] Lw k xk :=
  (MvPolynomial.aeval (fun j : Fin n => algebraMap (MvPolynomial (Fin (n + 1)) k) (Lw k xk)
      (MvPolynomial.X j.succ - MvPolynomial.C (xk j.succ)) * IsLocalization.Away.invSelf (w0m k xk))).comp
    (hs.aevalEquiv.symm : Ak k s →ₐ[k] MvPolynomial (Fin n) k)

def thetaL (hs : AlgebraicIndependent k s) : (Ak k s)[X] →+* Lw k xk :=
  Polynomial.eval₂RingHom (thetaA xk hs).toRingHom (algebraMap _ (Lw k xk) (w0m k xk))

theorem theta_psi (hs : AlgebraicIndependent k s) :
    (thetaL xk hs).comp (psiL k s xk).toRingHom = algebraMap (MvPolynomial (Fin (n + 1)) k) (Lw k xk) := by
  have hinv := IsLocalization.Away.mul_invSelf (S := Lw k xk) (w0m k xk)
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [thetaL, psiL, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (n + 1)) k) (Lw k xk)]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [thetaL, psiL, vA, w0m]
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (n + 1)) k) (Lw k xk), MvPolynomial.algebraMap_eq]
      ring
    · simp [thetaL, psiL, vA, thetaA, aevalEquiv_symm_s]
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (n + 1)) k) (Lw k xk), MvPolynomial.algebraMap_eq]
      linear_combination ((algebraMap (MvPolynomial (Fin (n + 1)) k) (Lw k xk)) (MvPolynomial.X j.succ) -
        (algebraMap (MvPolynomial (Fin (n + 1)) k) (Lw k xk)) (MvPolynomial.C (xk j.succ))) * hinv

end generic

section evalpt

variable {n : ℕ} {k : Subfield ℂ} (xk : Fin (n + 1) → k) (s : Fin n → ℂ)

def ptL (z : ℂ) : Fin (n + 1) → ℂ := fun i => (xk i : ℂ) + z * (Fin.cons (1 : ℂ) s : Fin (n + 1) → ℂ) i

def evU (z : ℂ) : MvPolynomial (Fin (n + 1)) k →+* ℂ := MvPolynomial.eval₂Hom k.subtype (ptL xk s z)

theorem evU_w0m (z : ℂ) : evU xk s z (w0m k xk) = z := by
  simp [evU, w0m, ptL]

theorem evU_eq (z : ℂ) (q : MvPolynomial (Fin (n + 1)) k) :
    evU xk s z q = MvPolynomial.eval (ptL xk s z) (MvPolynomial.map k.subtype q) := by
  rw [MvPolynomial.eval_map]; rfl

def evL (z : ℂ) (hz : z ≠ 0) : Lw k xk →+* ℂ :=
  IsLocalization.Away.lift (w0m k xk) (g := evU xk s z) (by rw [evU_w0m]; exact hz.isUnit)

theorem evL_alg (z : ℂ) (hz : z ≠ 0) (a : MvPolynomial (Fin (n + 1)) k) :
    evL xk s z hz (algebraMap _ _ a) = evU xk s z a := by
  unfold evL IsLocalization.Away.lift
  exact IsLocalization.lift_eq _ _

theorem evL_inv (z : ℂ) (hz : z ≠ 0) :
    evL xk s z hz (IsLocalization.Away.invSelf (w0m k xk)) = z⁻¹ := by
  have h1 := congrArg (evL xk s z hz) (IsLocalization.Away.mul_invSelf (S := Lw k xk) (w0m k xk))
  rw [map_mul, map_one, evL_alg, evU_w0m] at h1
  exact eq_inv_of_mul_eq_one_right h1

theorem evL_thetaA (hs : AlgebraicIndependent k s) (z : ℂ) (hz : z ≠ 0) (a : Ak k s) :
    evL xk s z hz (thetaA xk hs a) = (a : ℂ) := by
  have key : (evL xk s z hz).comp (MvPolynomial.aeval (fun j : Fin n =>
      algebraMap (MvPolynomial (Fin (n + 1)) k) (Lw k xk)
        (MvPolynomial.X j.succ - MvPolynomial.C (xk j.succ)) *
          IsLocalization.Away.invSelf (w0m k xk))).toRingHom =
      (MvPolynomial.aeval s : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (n + 1)) k) (Lw k xk), evL_alg,
        MvPolynomial.algebraMap_eq]
      simp [evU]
      rfl
    · intro j
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, map_mul, evL_alg, evL_inv, map_sub]
      simp [evU, ptL]
      field_simp
  obtain ⟨q, rfl⟩ := hs.aevalEquiv.surjective a
  have h2 := congrArg (fun φ => φ q) key
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
  rw [thetaA, AlgHom.comp_apply]
  have h4 : ((hs.aevalEquiv.symm : Ak k s →ₐ[k] MvPolynomial (Fin n) k) (hs.aevalEquiv q)) = q :=
    hs.aevalEquiv.symm_apply_apply q
  rw [h4, h2, AlgebraicIndependent.aevalEquiv_apply_coe]

theorem evL_thetaL (hs : AlgebraicIndependent k s) (z : ℂ) (hz : z ≠ 0) (F : (Ak k s)[X]) :
    evL xk s z hz (thetaL xk hs F) = (F.map (Ak k s).val.toRingHom).eval z := by
  have key : (evL xk s z hz).comp (thetaL xk hs) =
      (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (Ak k s).val.toRingHom) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [thetaL, evL_thetaA]
    · simp [thetaL, evL_alg, evU_w0m]
  exact congrArg (fun φ => φ F) key

end evalpt

section clear

variable {n : ℕ} (k : Subfield ℂ) (s : Fin n → ℂ)

abbrev Ek : IntermediateField k ℂ := IntermediateField.adjoin k (Set.range s)

def iotaAE : Ak k s →+* Ek k s where
  toFun a := ⟨a.1, IntermediateField.algebra_adjoin_le_adjoin k _ a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem iotaAE_injective : Function.Injective (iotaAE k s) :=
  fun _ _ h => Subtype.ext (congrArg (fun e : Ek k s => (e : ℂ)) h)

theorem aeval_map_iota (F : (Ak k s)[X]) (z : ℂ) :
    aeval z (F.map (iotaAE k s)) = (F.map (Ak k s).val.toRingHom).eval z := by
  rw [aeval_def, eval₂_map, eval_map]
  rfl

theorem clear_denoms (F : (Ek k s)[X]) :
    ∃ d : Ak k s, (d : ℂ) ≠ 0 ∧ ∃ F' : (Ak k s)[X], F'.map (iotaAE k s) = C (iotaAE k s d) * F := by
  refine Polynomial.induction_on F ?_ ?_ ?_
  · intro e
    obtain ⟨r, hr, t, ht, he⟩ := IntermediateField.mem_adjoin_iff_div.mp e.2
    by_cases ht0 : t = 0
    · refine ⟨1, one_ne_zero, 0, ?_⟩
      have : e = 0 := Subtype.ext (by rw [he, ht0, div_zero]; rfl)
      simp [this]
    · refine ⟨⟨t, ht⟩, ht0, C ⟨r, hr⟩, ?_⟩
      rw [Polynomial.map_C, ← C_mul]
      congr 1
      apply Subtype.ext
      change (r : ℂ) = (t : ℂ) * (e : ℂ)
      rw [he]
      field_simp
  · rintro F G ⟨d1, hd1, F1, hF1⟩ ⟨d2, hd2, G1, hG1⟩
    refine ⟨d1 * d2, by simpa using mul_ne_zero hd1 hd2, C d2 * F1 + C d1 * G1, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      hF1, hG1, map_mul, C_mul]
    ring
  · rintro j e ⟨d, hd, F1, hF1⟩
    refine ⟨d, hd, F1 * X, ?_⟩
    rw [Polynomial.map_mul, hF1, Polynomial.map_X, pow_succ]
    ring

end clear

section lemma6

variable {n : ℕ} {k : Subfield ℂ} {s : Fin n → ℂ}

theorem twoDiscriminants_lemma1 (xk : Fin (n + 1) → k) (y : Lw k xk) : ∃ N : ℕ, ∃ a : MvPolynomial (Fin (n + 1)) k,
    y * algebraMap _ (Lw k xk) (w0m k xk) ^ N = algebraMap _ _ a :=
  IsLocalization.Away.surj (w0m k xk) y

theorem w0m_ne_zero (xk : Fin (n + 1) → k) : w0m k xk ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => xk 0 + 1)) h
  simp [w0m] at this

theorem twoDiscriminants_lemma2 (xk : Fin (n + 1) → k) :
    Function.Injective (algebraMap (MvPolynomial (Fin (n + 1)) k) (Lw k xk)) :=
  IsLocalization.injective (Lw k xk) (powers_le_nonZeroDivisors_of_noZeroDivisors (w0m_ne_zero xk))

theorem eval_psiL (xk : Fin (n + 1) → k) (q : MvPolynomial (Fin (n + 1)) k) (z : ℂ) :
    ((psiL k s xk q).map (Ak k s).val.toRingHom).eval z = evU xk s z q := by
  rw [map_psiL, eval_lineMap, evU_eq]
  rfl

theorem ptL_zero (xk : Fin (n + 1) → k) : ptL xk s 0 = fun i => (xk i : ℂ) := by
  funext i; simp [ptL]

theorem line_no_common_root (hs : AlgebraicIndependent k s) (xk : Fin (n + 1) → k)
    (pk gk : MvPolynomial (Fin (n + 1)) k)
    (hpr : Prime (MvPolynomial.map k.subtype pk))
    (hpg : ¬ MvPolynomial.map k.subtype pk ∣ MvPolynomial.map k.subtype gk)
    (hpx : MvPolynomial.eval (fun i => (xk i : ℂ)) (MvPolynomial.map k.subtype pk) ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (hp : evU xk s z pk = 0) (hg : evU xk s z gk = 0) : False := by
  have hPz0 : (psiL k s xk pk).map (iotaAE k s) ≠ 0 := by
    intro h0
    have h2 : psiL k s xk pk = 0 := (Polynomial.map_eq_zero_iff (iotaAE_injective k s)).mp h0
    have h1 := eval_psiL (s := s) xk pk 0
    rw [evU_eq, ptL_zero, h2, Polynomial.map_zero, eval_zero] at h1
    exact hpx h1.symm
  have hPzE : aeval z ((psiL k s xk pk).map (iotaAE k s)) = 0 := by
    rw [aeval_map_iota, eval_psiL]; exact hp
  have hGzE : aeval z ((psiL k s xk gk).map (iotaAE k s)) = 0 := by
    rw [aeval_map_iota, eval_psiL]; exact hg
  obtain ⟨ν, hν⟩ := minpoly.dvd (Ek k s) z hPzE
  obtain ⟨ν', hν'⟩ := minpoly.dvd (Ek k s) z hGzE
  obtain ⟨d1, hd1, π, hπ⟩ := clear_denoms k s (minpoly (Ek k s) z)
  obtain ⟨d2, hd2, ρ, hρ⟩ := clear_denoms k s ν
  obtain ⟨d3, hd3, τ, hτ⟩ := clear_denoms k s ν'
  have e1 : C (d1 * d2) * psiL k s xk pk = π * ρ := by
    apply Polynomial.map_injective _ (iotaAE_injective k s)
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hπ, hρ, hν, map_mul, C_mul]
    ring
  have e2 : C (d1 * d3) * psiL k s xk gk = π * τ := by
    apply Polynomial.map_injective _ (iotaAE_injective k s)
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hπ, hτ, hν', map_mul, C_mul]
    ring
  have hπz : (π.map (Ak k s).val.toRingHom).eval z = 0 := by
    rw [← aeval_map_iota, hπ, map_mul, aeval_C, minpoly.aeval, mul_zero]
  have tψ : ∀ q, thetaL xk hs (psiL k s xk q) = algebraMap _ (Lw k xk) q :=
    fun q => congrArg (fun φ => φ q) (theta_psi xk hs)
  obtain ⟨N1, a1, ha1⟩ := twoDiscriminants_lemma1 xk (thetaL xk hs π)
  obtain ⟨N2, a2, ha2⟩ := twoDiscriminants_lemma1 xk (thetaL xk hs ρ)
  obtain ⟨N3, a3, ha3⟩ := twoDiscriminants_lemma1 xk (thetaL xk hs τ)
  obtain ⟨N4, a4, ha4⟩ := twoDiscriminants_lemma1 xk (thetaL xk hs (C (d1 * d2)))
  obtain ⟨N5, a5, ha5⟩ := twoDiscriminants_lemma1 xk (thetaL xk hs (C (d1 * d3)))
  have t1 : thetaL xk hs (C (d1 * d2)) * algebraMap _ (Lw k xk) pk = thetaL xk hs π * thetaL xk hs ρ := by
    rw [← tψ, ← map_mul, ← map_mul, e1]
  have t2 : thetaL xk hs (C (d1 * d3)) * algebraMap _ (Lw k xk) gk = thetaL xk hs π * thetaL xk hs τ := by
    rw [← tψ, ← map_mul, ← map_mul, e2]
  have q1 : a4 * pk * w0m k xk ^ (N1 + N2) = a1 * a2 * w0m k xk ^ N4 := by
    apply twoDiscriminants_lemma2 xk
    simp only [map_mul, map_pow]
    rw [← ha4, ← ha1, ← ha2]
    linear_combination (algebraMap _ (Lw k xk) (w0m k xk) ^ N4 *
      algebraMap _ (Lw k xk) (w0m k xk) ^ (N1 + N2)) * t1
  have q2 : a5 * gk * w0m k xk ^ (N1 + N3) = a1 * a3 * w0m k xk ^ N5 := by
    apply twoDiscriminants_lemma2 xk
    simp only [map_mul, map_pow]
    rw [← ha5, ← ha1, ← ha3]
    linear_combination (algebraMap _ (Lw k xk) (w0m k xk) ^ N5 *
      algebraMap _ (Lw k xk) (w0m k xk) ^ (N1 + N3)) * t2
  have hev : ∀ (F : (Ak k s)[X]) (N : ℕ) (a : MvPolynomial (Fin (n + 1)) k),
      thetaL xk hs F * (algebraMap _ (Lw k xk) (w0m k xk)) ^ N = algebraMap _ _ a →
      evU xk s z a = (F.map (Ak k s).val.toRingHom).eval z * z ^ N := by
    intro F N a h
    rw [← evL_alg xk s z hz, ← h, map_mul, map_pow, evL_thetaL, evL_alg, evU_w0m]
  have ev1 : evU xk s z a1 = 0 := by rw [hev π N1 a1 ha1, hπz, zero_mul]
  have ev4 : evU xk s z a4 ≠ 0 := by
    rw [hev _ N4 a4 ha4, Polynomial.map_C, eval_C]
    exact mul_ne_zero (by simpa using mul_ne_zero hd1 hd2) (pow_ne_zero _ hz)
  have ev5 : evU xk s z a5 ≠ 0 := by
    rw [hev _ N5 a5 ha5, Polynomial.map_C, eval_C]
    exact mul_ne_zero (by simpa using mul_ne_zero hd1 hd3) (pow_ne_zero _ hz)
  have hpu : MvPolynomial.eval (ptL xk s z) (MvPolynomial.map k.subtype pk) = 0 := by
    rw [← evU_eq]; exact hp
  have vanish : ∀ q, MvPolynomial.map k.subtype pk ∣ q → MvPolynomial.eval (ptL xk s z) q = 0 := by
    rintro q ⟨t, rfl⟩
    rw [map_mul, hpu, zero_mul]
  have hWpow : ∀ N, ¬ MvPolynomial.map k.subtype pk ∣ MvPolynomial.map k.subtype (w0m k xk) ^ N := by
    intro N h
    have := vanish _ (hpr.dvd_of_dvd_pow h)
    rw [← evU_eq, evU_w0m] at this
    exact hz this
  have Q1 := congrArg (MvPolynomial.map k.subtype) q1
  have Q2 := congrArg (MvPolynomial.map k.subtype) q2
  simp only [map_mul, map_pow] at Q1 Q2
  have hdvd1 : MvPolynomial.map k.subtype pk ∣ MvPolynomial.map k.subtype a1 *
      MvPolynomial.map k.subtype a2 * MvPolynomial.map k.subtype (w0m k xk) ^ N4 :=
    ⟨MvPolynomial.map k.subtype a4 * MvPolynomial.map k.subtype (w0m k xk) ^ (N1 + N2), by rw [← Q1]; ring⟩
  rcases hpr.dvd_or_dvd hdvd1 with h12 | hw
  · rcases hpr.dvd_or_dvd h12 with h1 | h2
    · have hdvd2 : MvPolynomial.map k.subtype pk ∣ MvPolynomial.map k.subtype a5 *
          MvPolynomial.map k.subtype gk * MvPolynomial.map k.subtype (w0m k xk) ^ (N1 + N3) := by
        rw [Q2]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h1 _) _
      rcases hpr.dvd_or_dvd hdvd2 with h5g | hw
      · rcases hpr.dvd_or_dvd h5g with h5 | hg'
        · have := vanish _ h5
          rw [← evU_eq] at this
          exact ev5 this
        · exact hpg hg'
      · exact hWpow _ hw
    · obtain ⟨t, ht⟩ := h2
      have Q1' : MvPolynomial.map k.subtype a4 * MvPolynomial.map k.subtype (w0m k xk) ^ (N1 + N2) =
          MvPolynomial.map k.subtype a1 * t * MvPolynomial.map k.subtype (w0m k xk) ^ N4 := by
        apply mul_left_cancel₀ hpr.ne_zero
        linear_combination Q1 + (MvPolynomial.map k.subtype a1 *
          MvPolynomial.map k.subtype (w0m k xk) ^ N4) * ht
      have := congrArg (MvPolynomial.eval (ptL xk s z)) Q1'
      simp only [map_mul, map_pow, ← evU_eq, ev1, evU_w0m, zero_mul] at this
      exact mul_ne_zero ev4 (pow_ne_zero _ hz) this
  · exact hWpow _ hw

end lemma6

section lemma6a

variable {n : ℕ} {k : Subfield ℂ} {s : Fin n → ℂ}

theorem eval0_psiL (xk : Fin (n + 1) → k) (q : MvPolynomial (Fin (n + 1)) k) :
    (psiL k s xk q).eval 0 = algebraMap k (Ak k s) (MvPolynomial.eval xk q) := by
  have key : (Polynomial.evalRingHom (0 : Ak k s)).comp (psiL k s xk).toRingHom =
      (algebraMap k (Ak k s)).comp (MvPolynomial.eval xk) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [psiL]
    · intro i; simp [psiL]
  exact congrArg (fun φ => φ q) key

theorem line_exists_root (hs : AlgebraicIndependent k s) (xk : Fin (n + 1) → k)
    (pk : MvPolynomial (Fin (n + 1)) k) (hirr : Irreducible (MvPolynomial.map k.subtype pk))
    (hpx : MvPolynomial.eval (fun i => (xk i : ℂ)) (MvPolynomial.map k.subtype pk) ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ evU xk s z pk = 0 := by
  have hF0 : ((psiL k s xk pk).map (Ak k s).val.toRingHom).eval 0 ≠ 0 := by
    rw [eval_psiL, evU_eq, ptL_zero]; exact hpx
  by_cases hdeg : ((psiL k s xk pk).map (Ak k s).val.toRingHom).degree = 0
  · exfalso
    have hinj : Function.Injective (Ak k s).val.toRingHom := Subtype.val_injective
    rw [degree_map_eq_of_injective hinj] at hdeg
    have hC := eq_C_of_degree_eq_zero hdeg
    rw [coeff_zero_eq_eval_zero, eval0_psiL] at hC
    have h1 : algebraMap _ (Lw k xk) pk =
        algebraMap (MvPolynomial (Fin (n + 1)) k) (Lw k xk) (MvPolynomial.C (MvPolynomial.eval xk pk)) := by
      rw [← congrArg (fun φ => φ pk) (theta_psi xk hs)]
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hC]
      simp [thetaL]
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (n + 1)) k) (Lw k xk),
        MvPolynomial.algebraMap_eq]
    have hpk : pk = MvPolynomial.C (MvPolynomial.eval xk pk) := twoDiscriminants_lemma2 xk h1
    rw [hpk, MvPolynomial.map_C] at hirr hpx
    have hc : (k.subtype (MvPolynomial.eval xk pk) : ℂ) ≠ 0 := by simpa using hpx
    exact hirr.not_isUnit (hc.isUnit.map MvPolynomial.C)
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨z, ?_, ?_⟩
    · intro h0
      apply hF0
      subst h0
      exact hz
    · exact (eval_psiL xk pk z).symm.trans hz

end lemma6a

end NonPolarizableAndCovers

end
