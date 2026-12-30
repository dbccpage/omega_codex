import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains

namespace ArtinSoluble.C.Integral
open Finset Polynomial IsLocalRing

variable {V : Type} [Fintype V] [DecidableEq V] {m n : V → ℕ}

def pl {R : Type} [CommRing R] (h : ∀ v, Matrix (Fin (m v)) (Fin (n v)) R) (I : ∀ v, Fin (m v) → Fin (n v)) : R :=
  ∏ v, ((h v).submatrix id (I v)).det

variable {Λ R R' F : Type} [CommRing Λ] [CommRing R] [CommRing R'] [Field F]

def ev (z : (∀ v, Fin (m v) → Fin (n v)) → Λ) (f : Λ →+* R) (h : ∀ v, Matrix (Fin (m v)) (Fin (n v)) R) : R :=
  ∑ I, f (z I) * pl h I

omit [DecidableEq V] in
theorem map_pl_matrix (g : R →+* R') (h : ∀ v, Matrix (Fin (m v)) (Fin (n v)) R) (I) :
    g (pl h I) = pl (fun v => (h v).map g) I := by
  simp only [pl, map_prod, RingHom.map_det]; rfl

theorem primitive_one (A : ValuationSubring F) {m n : ℕ} (b : Matrix (Fin m) (Fin n) F) (I₀ : Fin m → Fin n)
    (h0 : (b.submatrix id I₀).det ≠ 0) : ∃ (h : Matrix (Fin m) (Fin n) A) (I : Fin m → Fin n),
      (b.submatrix id I).det ≠ 0 ∧
      ∀ J, ((h.map A.subtype).submatrix id J).det = (b.submatrix id I).det⁻¹ * (b.submatrix id J).det := by
  have : Nonempty (Fin m → Fin n) := ⟨I₀⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin m → Fin n => A.valuation (b.submatrix id I).det
  have hne : (b.submatrix id I).det ≠ 0 := fun e => h0 (by simpa [e] using hI I₀)
  set M := b.submatrix id I
  have mem : ∀ i j, (M⁻¹ * b) i j ∈ A := by
    intro i j
    have e : (M⁻¹ * b) i j = M.det⁻¹ * (b.submatrix id (Function.update I i j)).det := by
      have := congrFun (M.det_smul_inv_mulVec_eq_cramer (fun k => b k j) hne.isUnit) i
      rw [eq_inv_mul_iff_mul_eq₀ hne]
      refine this.trans ?_
      rw [Matrix.cramer_apply]; congr 1; ext a c
      by_cases h : c = i <;> simp [h, M]
    rw [← A.valuation_le_one_iff, e, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hI _) zero_le
  refine ⟨fun i j => ⟨_, mem i j⟩, I, hne, fun J => ?_⟩
  change (M⁻¹ * b.submatrix id J).det = _
  simp [M]

omit [DecidableEq V] in
theorem primitive (A : ValuationSubring F) (b : ∀ v, Matrix (Fin (m v)) (Fin (n v)) F) (hb : pl b ≠ 0) :
    ∃ (h : ∀ v, Matrix (Fin (m v)) (Fin (n v)) A) (t : F), (∃ I, pl h I = 1) ∧ ∀ I, A.subtype (pl h I) = t * pl b I := by
  obtain ⟨I₀, h0⟩ := Function.ne_iff.1 hb
  choose h I hI e using fun v => primitive_one A (b v) (I₀ v) (prod_ne_zero_iff.1 h0 v (mem_univ _))
  have : ∀ J, A.subtype (pl h J) = (pl b I)⁻¹ * pl b J := fun J => by
    rw [map_pl_matrix]; simp only [pl, e, prod_mul_distrib, prod_inv_distrib]
  exact ⟨h, _, ⟨I, Subtype.ext ((this I).trans (inv_mul_cancel₀ (prod_ne_zero_iff.2 fun v _ => hI v)))⟩, this⟩

theorem isIntegral_local [Algebra R F] (φ : Λ →+* R) {L : Type} (Z Ξ : L → (∀ v, Fin (m v) → Fin (n v)) → Λ)
    (C2_4a : ∀ (κ : Type) [Field κ] (f : R →+* κ) (h), pl h ≠ 0 → ∃ l, ev (Ξ l) (f.comp φ) h ≠ 0)
    (b : ∀ v, Matrix (Fin (m v)) (Fin (n v)) F) (hb : pl b ≠ 0) (c : F)
    (eq : ∀ l, ev (Z l) ((algebraMap R F).comp φ) b = c * ev (Ξ l) ((algebraMap R F).comp φ) b) : IsIntegral R c := by
  by_contra hc
  have : IsIntegrallyClosedIn (integralClosure R F).toSubring F :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure R F) F)
  obtain ⟨A, hA, hcA⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure R F).toSubring) (x := c) hc
  let g : R →+* A := (algebraMap R F).codRestrict A fun r => hA isIntegral_algebraMap
  obtain ⟨h, t, ⟨I, hI⟩, ht⟩ := primitive A b hb
  obtain ⟨l, hl⟩ := C2_4a _ ((residue A).comp g) (fun v => (h v).map (residue A))
    (Function.ne_iff.2 ⟨I, by simp [← map_pl_matrix, hI]⟩)
  obtain ⟨u, hu⟩ := ((residue_ne_zero_iff_isUnit (ev (Ξ l) (g.comp φ) h)).1
    (by simpa only [ev, map_sum, map_mul, map_pl_matrix, RingHom.comp_apply] using hl)).exists_right_inv
  have e : ∀ z, A.subtype (ev z (g.comp φ) h) = t * ev z ((algebraMap R F).comp φ) b := fun z => by
    simp only [ev, map_sum, map_mul, ht, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have : c = A.subtype (ev (Z l) (g.comp φ) h * u) := by
    have := congrArg A.subtype hu
    rw [map_mul, e, map_one] at this
    rw [map_mul, e, eq]; linear_combination -c * this
  exact hcA (this ▸ (ev (Z l) (g.comp φ) h * u).2)

theorem isIntegral_of_height_one [IsDomain Λ] [IsNoetherianRing Λ] [IsIntegrallyClosed Λ] [Algebra Λ F]
    [FaithfulSMul Λ F] (c : F) (h : ∀ P : Ideal Λ, P.IsPrime → P.height ≤ 1 → ∃ s ∉ P, IsIntegral Λ (s • c)) :
    IsIntegral Λ c := by
  let K := FractionRing Λ
  let _ : Algebra K F := FractionRing.liftAlgebra Λ F
  have hK : IsIntegral K c := by
    obtain ⟨s, hs, hi⟩ := h ⊥ inferInstance (by simp)
    exact ((IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero hs) hi.isAlgebraic).extendScalars
      (IsFractionRing.injective Λ K)).isIntegral
  have : minpoly K c ∈ lifts (algebraMap Λ K) := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    obtain ⟨⟨b, a⟩, e⟩ := IsLocalization.surj (nonZeroDivisors Λ) ((minpoly K c).coeff i)
    have ha : (a : Λ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
    obtain ⟨x, rfl⟩ := CA.dvd_of_height_one (b := b) ha fun P hP h1 _ => by
      obtain ⟨s, hs, hi⟩ := h P hP h1.le
      have hs0 : algebraMap Λ K s ≠ 0 := by
        rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; rintro rfl; simp at hs
      have e2 := IsIntegrallyClosed.minpoly_smul hs0 hK
      rw [algebraMap_smul, minpoly.isIntegrallyClosed_eq_field_fractions' K hi] at e2
      have e3 := congrArg (coeff · i) e2
      simp only [coeff_map, coeff_scaleRoots] at e3 e
      refine ⟨s ^ ((minpoly K c).natDegree - i), fun h => hs (hP.mem_of_pow_mem _ h),
        (minpoly Λ (s • c)).coeff i, IsFractionRing.injective Λ K ?_⟩
      rw [map_mul, map_mul, e3, ← e, map_pow]; ring
    refine ⟨x, mul_right_cancel₀ (b := algebraMap Λ K a) (by simp) ?_⟩
    simp only at e
    rw [e, map_mul, mul_comm]
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic this (minpoly.monic hK)
  exact ⟨q, hm, by rw [← aeval_def, ← aeval_map_algebraMap K, hq, minpoly.aeval]⟩

theorem C9_1 [IsDomain Λ] [IsNoetherianRing Λ] [IsIntegrallyClosed Λ] [Algebra Λ F] [FaithfulSMul Λ F] (c : F)
    {L : Type} (H : ∀ P : Ideal Λ, P.IsPrime → P.height ≤ 1 →
      ∃ (Z Ξ : L → (∀ v, Fin (m v) → Fin (n v)) → Λ) (b : ∀ v, Matrix (Fin (m v)) (Fin (n v)) F), pl b ≠ 0 ∧
        (∀ l, ev (Z l) (algebraMap Λ F) b = c * ev (Ξ l) (algebraMap Λ F) b) ∧
        ∀ (κ : Type) [Field κ] (f : Λ →+* κ), RingHom.ker f ≤ P → ∀ h, pl h ≠ 0 → ∃ l, ev (Ξ l) f h ≠ 0) :
    IsIntegral Λ c := by
  refine isIntegral_of_height_one c fun P hP h1 => ?_
  obtain ⟨Z, Ξ, b, hb, eq, nd⟩ := H P hP h1
  let R := Localization.AtPrime P
  have hu : ∀ s : P.primeCompl, IsUnit (algebraMap Λ F s) := fun s => Ne.isUnit (by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact fun e => s.2 (e ▸ P.zero_mem))
  let _ : Algebra R F := (IsLocalization.lift hu : R →+* F).toAlgebra
  have : IsScalarTower Λ R F := .of_algebraMap_eq' (IsLocalization.lift_comp hu).symm
  have hi : IsIntegral R c := isIntegral_local (algebraMap Λ R) Z Ξ (fun κ _ f => nd κ _ fun x hx => by
    by_contra hn
    exact ((IsLocalization.map_units R (⟨x, hn⟩ : P.primeCompl)).map f).ne_zero hx) b hb c
    (by rwa [← IsScalarTower.algebraMap_eq])
  obtain ⟨s, hs⟩ := hi.exists_multiple_integral_of_isLocalization P.primeCompl
  exact ⟨s, s.2, hs⟩

variable [IsLocalRing Λ]

theorem distinguished [IsAdicComplete (maximalIdeal Λ) Λ] {q : Λ[X]} (hm : q.Monic) (hi : Irreducible q)
    (h0 : q.coeff 0 ∈ maximalIdeal Λ) : q.IsDistinguishedAt (maximalIdeal Λ) := by
  obtain ⟨f, u, H⟩ := PowerSeries.exists_isWeierstrassFactorization (g := (q : PowerSeries Λ)) fun e => by
    simpa [hm] using congrArg (PowerSeries.coeff q.natDegree) e
  have hd : f ∣ q := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    apply H.isDistinguishedAt.algEquivQuotient.injective
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨u, H.eq_mul⟩)
  rcases hi.dvd_iff.1 hd with h | h
  · refine absurd ?_ h0
    have := H.eq_mul
    rw [H.isDistinguishedAt.monic.eq_one_of_isUnit h, Polynomial.coe_one, one_mul] at this
    simpa [← this] using H.isUnit.map PowerSeries.constantCoeff
  · exact eq_of_monic_of_associated hm H.isDistinguishedAt.monic h ▸ H.isDistinguishedAt

theorem C9_2 [IsAdicComplete (maximalIdeal Λ) Λ] [IsLocalRing R] {q : Λ[X]} (hm : q.Monic) (hi : Irreducible q)
    (f : Λ →+* R) [IsLocalHom f] {c : R} (hc : q.eval₂ f c = 0) (hu : IsUnit c)
    (f' : Λ →+* R') {c' : R'} (hc' : q.eval₂ f' c' = 0) : IsUnit c' := by
  have h0 : IsUnit (q.coeff 0) := by
    by_contra h0
    have D := distinguished hm hi h0
    rw [eval₂_eq_sum_range, sum_range_succ, hm.coeff_natDegree, map_one, one_mul] at hc
    refine (?_ : c ^ q.natDegree ∈ maximalIdeal R) (hu.pow _)
    rw [eq_neg_of_add_eq_zero_right hc]
    exact neg_mem (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (map_nonunit f _ (D.mem (mem_range.1 hi))))
  refine isUnit_of_dvd_unit ?_ (h0.map f')
  simpa using IsRoot.dvd_coeff_zero (p := q.map f') (x := c') (by simpa [eval_map] using hc')

theorem C9_3 [IsAdicComplete (maximalIdeal Λ) Λ] [IsDomain Λ] [IsLocalRing R] [Algebra Λ F] {ι : Type} [Fintype ι]
    (cb : ι → F) (hi : ∀ δ, IsIntegral Λ (cb δ)) (f : Λ →+* R) [IsLocalHom f] (c : ι → R)
    (root : ∀ δ, (minpoly Λ (cb δ)).eval₂ f (c δ) = 0) (pole : IsUnit (∏ δ, c δ))
    (δ : ι) (f' : Λ →+* R') {c' : R'} (hc' : (minpoly Λ (cb δ)).eval₂ f' c' = 0) : IsUnit c' :=
  C9_2 (minpoly.monic (hi δ)) (minpoly.irreducible (hi δ)) f (root δ) (IsUnit.prod_univ_iff.1 pole δ) f' hc'

end ArtinSoluble.C.Integral
