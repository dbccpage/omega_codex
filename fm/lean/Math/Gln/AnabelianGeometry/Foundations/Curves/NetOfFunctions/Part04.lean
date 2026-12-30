import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNetReduction
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G

open MvPolynomial

theorem isHomogeneous_eq_C_mul_X_pow {L : Type} [Field L] {Q : MvPolynomial (Fin 1) L} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : Q = C (eval 1 Q) * X 0 ^ n := by
  classical
  have key : ∀ m : Fin 1 →₀ ℕ, coeff m Q ≠ 0 → m = Finsupp.single 0 n := by
    intro m hm
    have h := hQ hm
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    refine Finsupp.ext fun i => ?_
    fin_cases i
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one] at h
    simpa using h
  set a := coeff (Finsupp.single 0 n) Q with ha
  have hQ' : Q = monomial (Finsupp.single 0 n) a := by
    ext m
    (first | (unfold MvPolynomial.coeff at *; (rw [coeff_monomial])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_monomial])) | ((first | rewrite [coeff_monomial] | (unfold MvPolynomial.coeff; rewrite [coeff_monomial]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_monomial]) | (have hh_ := coeff_monomial; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_monomial; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_monomial] | simp only [coeff_monomial] | skip); (try with_reducible rfl)))
    split_ifs with h
    · rw [← h]
    · by_contra hne
      exact h (key m hne).symm
  rw [hQ', eval_monomial, C_mul_X_pow_eq_monomial]
  simp

section Core

variable {σ k L : Type} [Field k] [Field L] [Algebra k L]

noncomputable def LineRestrictionHom (c : σ → L) : MvPolynomial σ k →ₐ[k] MvPolynomial (Fin 1) L :=
  aeval fun i => C (c i) * X 0

theorem eval_Phi (c : σ → L) (G : MvPolynomial σ k) :
    eval 1 (LineRestrictionHom c G) = aeval c G := by
  have : ((aeval (1 : Fin 1 → L) : MvPolynomial (Fin 1) L →ₐ[L] L).restrictScalars k).comp
      (LineRestrictionHom c) = aeval c := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [LineRestrictionHom]
  rw [← this]
  simp

theorem lineRestrictionHom_hom (c : σ → L) {G : MvPolynomial σ k} {n : ℕ} (hG : G.IsHomogeneous n) :
    LineRestrictionHom c G = C (aeval c G) * X 0 ^ n := by
  have h1 : (LineRestrictionHom c G).IsHomogeneous n := by
    have := hG.aeval (fun i => (C (c i) * X 0 : MvPolynomial (Fin 1) L)) (n := 1)
      (fun i => isHomogeneous_C_mul_X (σ := Fin 1) _ _)
    simpa [LineRestrictionHom] using this
  rw [isHomogeneous_eq_C_mul_X_pow h1, eval_Phi]

theorem aeval_homogeneousComponent_eq_zero_of_lineRestriction (c : σ → L) {G : MvPolynomial σ k} (hG : LineRestrictionHom c G = 0) (n : ℕ) :
    aeval c (homogeneousComponent n G) = 0 := by
  classical
  have h := congrArg (homogeneousComponent n) hG
  rw [← sum_homogeneousComponent G, map_sum, map_sum] at h
  have hterm : ∀ j, homogeneousComponent n (LineRestrictionHom c (homogeneousComponent j G)) =
      if n = j then C (aeval c (homogeneousComponent j G)) * X 0 ^ j else 0 := by
    intro j
    rw [lineRestrictionHom_hom c (homogeneousComponent_isHomogeneous j G)]
    exact homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_C_mul_X_pow _ _ _))
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_range, map_zero] at h
  split_ifs at h with hn
  · rcases mul_eq_zero.1 h with h | h
    · exact C_eq_zero.1 h
    · exact absurd h (pow_ne_zero _ (X_ne_zero 0))
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem eq_zero_of_isHomogeneous_aeval_eq_zero {b : L} (hb : Transcendental k b) {P : MvPolynomial (Fin 2) k} {n : ℕ}
    (hP : P.IsHomogeneous n) (h0 : aeval ![b, 1] P = 0) : P = 0 := by
  classical
  set Q := finSuccEquiv k 1 P with hQ
  let Q1 : Polynomial k := Polynomial.map (eval (1 : Fin 1 → k)) Q
  have hev : Polynomial.aeval b Q1 = aeval ![b, 1] P := by
    have : ((Polynomial.aeval b).comp ((Polynomial.mapAlgHom
        (aeval (1 : Fin 1 → k) : MvPolynomial (Fin 1) k →ₐ[k] k)).comp
        (finSuccEquiv k 1).toAlgHom)) = aeval ![b, 1] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [finSuccEquiv_X_zero]
      · have : (X 1 : MvPolynomial (Fin 2) k) = X (Fin.succ 0) := rfl
        simp [this, finSuccEquiv_X_succ]
    rw [← this]
    simp [Q1, hQ, MvPolynomial.coe_aeval_eq_eval]
  have hQ1 : Q1 = 0 := by
    by_contra hne
    exact hb ⟨Q1, hne, by rw [hev, h0]⟩
  have hQ0 : Q = 0 := by
    ext1 i
    rw [Polynomial.coeff_zero]
    by_cases hi : i ≤ n
    · have hh := hP.finSuccEquiv_coeff_isHomogeneous i (n - i) (by omega)
      rw [← hQ] at hh
      rw [isHomogeneous_eq_C_mul_X_pow hh]
      have : eval 1 (Q.coeff i) = 0 := by
        have := congrArg (fun p => Polynomial.coeff p i) hQ1
        simp only [Q1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
        exact this
      rw [this, map_zero, zero_mul]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [hQ, natDegree_finSuccEquiv]
      exact lt_of_le_of_lt ((degreeOf_le_totalDegree P 0).trans hP.totalDegree_le) (by omega)
  have := congrArg (finSuccEquiv k 1).symm hQ0
  simpa [hQ] using this

theorem eq_zero_of_lineRestrictionHom_transcendental {b : L} (hb : Transcendental k b) {r : MvPolynomial (Fin 2) k}
    (hr : LineRestrictionHom ![b, 1] r = 0) : r = 0 := by
  rw [← sum_homogeneousComponent r]
  exact Finset.sum_eq_zero fun n _ =>
    eq_zero_of_isHomogeneous_aeval_eq_zero hb (homogeneousComponent_isHomogeneous n r) (aeval_homogeneousComponent_eq_zero_of_lineRestriction _ hr n)

open Polynomial in
theorem gauss_exists_prime_generator_ker {R T : Type} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [CommRing T] [IsDomain T] (Ψ : R[X] →+* T) (hinj : ∀ r, Ψ (Polynomial.C r) = 0 → r = 0)
    (hne : ∃ f : R[X], f ≠ 0 ∧ Ψ f = 0) :
    ∃ f : R[X], Prime f ∧ ∀ h, Ψ h = 0 ↔ f ∣ h := by
  classical
  have hex : ∃ n, ∃ f : R[X], f ≠ 0 ∧ Ψ f = 0 ∧ f.natDegree = n := by
    obtain ⟨f, h1, h2⟩ := hne
    exact ⟨_, f, h1, h2, rfl⟩
  obtain ⟨f, hf0, hfΨ, hfn⟩ := Nat.find_spec hex
  have hmin : ∀ g : R[X], g ≠ 0 → Ψ g = 0 → Nat.find hex ≤ g.natDegree :=
    fun g h1 h2 => Nat.find_min' hex ⟨g, h1, h2, rfl⟩
  have hf'Ψ : Ψ f.primPart = 0 := by
    have h := hfΨ
    rw [f.eq_C_content_mul_primPart, map_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (content_eq_zero_iff.1 (hinj _ h)) hf0
    · exact h
  have hf'n : f.primPart.natDegree = Nat.find hex := by rw [natDegree_primPart, hfn]
  have hdvd : ∀ h, Ψ h = 0 → f.primPart ∣ h := by
    intro h hh
    apply (isPrimitive_primPart f).dvd_of_fraction_map_dvd_fraction_map (K := FractionRing R)
    set F := f.primPart.map (algebraMap R (FractionRing R)) with hFdef
    set H := h.map (algebraMap R (FractionRing R)) with hHdef
    have hinjK := IsFractionRing.injective R (FractionRing R)
    have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff hinjK).2 (primPart_ne_zero f)
    rw [← EuclideanDomain.mod_eq_zero]
    by_contra hρ
    have hdiv : F * (H / F) + H % F = H := EuclideanDomain.div_add_mod H F
    obtain ⟨β1, hβ1⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors R) (H / F)
    obtain ⟨β2, hβ2⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors R) (H % F)
    set q' := IsLocalization.integerNormalization (nonZeroDivisors R) (H / F)
    set ρ' := IsLocalization.integerNormalization (nonZeroDivisors R) (H % F)
    have hβ1c : q'.map (algebraMap R (FractionRing R)) =
        Polynomial.C (algebraMap R (FractionRing R) β1) * (H / F) := by
      rw [hβ1, ← algebraMap_smul (FractionRing R) (β1 : R), Polynomial.smul_eq_C_mul]
    have hβ2c : ρ'.map (algebraMap R (FractionRing R)) =
        Polynomial.C (algebraMap R (FractionRing R) β2) * (H % F) := by
      rw [hβ2, ← algebraMap_smul (FractionRing R) (β2 : R), Polynomial.smul_eq_C_mul]
    have key : Polynomial.C ((β1 : R) * β2) * h =
        f.primPart * (Polynomial.C (β2 : R) * q') + Polynomial.C (β1 : R) * ρ' := by
      apply Polynomial.map_injective _ hinjK
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, hβ1c, hβ2c, map_mul]
      rw [← hHdef, ← hFdef]
      linear_combination (Polynomial.C (algebraMap R (FractionRing R) β1) *
        Polynomial.C (algebraMap R (FractionRing R) β2)) * hdiv.symm
    have hβ1' : (β1 : R) ≠ 0 := nonZeroDivisors.coe_ne_zero β1
    have hβ2' : (β2 : R) ≠ 0 := nonZeroDivisors.coe_ne_zero β2
    have hρ'Ψ : Ψ ρ' = 0 := by
      have := congrArg Ψ key
      simp only [map_mul, map_add, hh, hf'Ψ, mul_zero, zero_mul, zero_add] at this
      rcases mul_eq_zero.1 this.symm with h1 | h1
      · exact absurd (hinj _ h1) hβ1'
      · exact h1
    have hρ'0 : ρ' ≠ 0 := by
      rw [Ne, IsFractionRing.integerNormalization_eq_zero_iff]
      exact hρ
    have hdeg : ρ'.natDegree < Nat.find hex := by
      have e1 : ρ'.natDegree = (ρ'.map (algebraMap R (FractionRing R))).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective hinjK _).symm
      have e2 : (ρ'.map (algebraMap R (FractionRing R))).natDegree = (H % F).natDegree := by
        rw [hβ2c, Polynomial.natDegree_C_mul]
        exact (map_ne_zero_iff _ hinjK).2 hβ2'
      have e3 : F.natDegree = Nat.find hex := by
        rw [hFdef, Polynomial.natDegree_map_eq_of_injective hinjK, hf'n]
      rw [e1, e2, ← e3]
      exact Polynomial.natDegree_lt_natDegree hρ (Polynomial.degree_mod_lt _ hF0)
    exact absurd (hmin ρ' hρ'0 hρ'Ψ) (not_le.2 hdeg)
  refine ⟨f.primPart, ?_, fun h => ⟨hdvd h, fun ⟨m, hm⟩ => by rw [hm, map_mul, hf'Ψ, zero_mul]⟩⟩
  have hspan : Ideal.span {f.primPart} = RingHom.ker Ψ := by
    ext h
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    exact ⟨fun ⟨m, hm⟩ => by rw [hm, map_mul, hf'Ψ, zero_mul], hdvd h⟩
  have hp : (Ideal.span {f.primPart}).IsPrime := by rw [hspan]; exact RingHom.ker_isPrime Ψ
  exact (Ideal.span_singleton_prime (primPart_ne_zero f)).1 hp

theorem prime_of_map_eq_zero_iff_dvd {A T : Type} [CommRing A] [CommRing T] [IsDomain T] (Φ : A →+* T) {D : A}
    (hD0 : D ≠ 0) (h : ∀ G, Φ G = 0 ↔ D ∣ G) : Prime D := by
  have hspan : Ideal.span {D} = RingHom.ker Φ := by
    ext G
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, h]
  have hp : (Ideal.span {D}).IsPrime := by rw [hspan]; exact RingHom.ker_isPrime Φ
  exact (Ideal.span_singleton_prime hD0).1 hp

theorem exists_prime_homogeneous_aeval_iff_dvd (a b : L) (hb : Transcendental k b)
    (hdep : ∃ P : MvPolynomial (Fin 2) k, P ≠ 0 ∧ aeval ![a, b] P = 0) :
    ∃ De : MvPolynomial (Fin 3) k, Prime De ∧ (∃ d, De.IsHomogeneous d) ∧
      ∀ G : MvPolynomial (Fin 3) k, (∃ d, G.IsHomogeneous d) →
        (aeval ![a, b, 1] G = 0 ↔ De ∣ G) := by
  classical
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin 2) k) := Nonempty.some inferInstance
  set c : Fin 3 → L := ![a, b, 1] with hc
  set Φ := LineRestrictionHom (k := k) c with hΦ
  set e := finSuccEquiv k 2 with he
  let Ψ : Polynomial (MvPolynomial (Fin 2) k) →+* MvPolynomial (Fin 1) L :=
    (Φ.comp e.symm.toAlgHom).toRingHom
  have hΨ : ∀ h, Ψ h = Φ (e.symm h) := fun h => rfl
  have hΨC : ∀ r, Ψ (Polynomial.C r) = LineRestrictionHom ![b, 1] r := by
    intro r
    have : (Φ.comp e.symm.toAlgHom).comp (Polynomial.CAlgHom) = LineRestrictionHom (k := k) ![b, 1] := by
      apply MvPolynomial.algHom_ext
      intro j
      have hj : e.symm (Polynomial.C (X j)) = X j.succ :=
        (AlgEquiv.symm_apply_eq _).2 (finSuccEquiv_X_succ).symm
      change Φ (e.symm (Polynomial.C (X j))) = _
      rw [hj]
      fin_cases j <;> simp [hΦ, LineRestrictionHom, hc]
    exact congrArg (fun φ => φ r) this
  have hinj : ∀ r, Ψ (Polynomial.C r) = 0 → r = 0 := fun r h => eq_zero_of_lineRestrictionHom_transcendental hb (by rw [← hΨC]; exact h)
  obtain ⟨P, hP0, hP⟩ := hdep
  set N := P.totalDegree
  have hsum : ∑ j ∈ Finset.range (N + 1), homogeneousComponent j P = P :=
    sum_homogeneousComponent P
  let ι : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k := rename Fin.castSucc
  let E : MvPolynomial (Fin 3) k :=
    ∑ j ∈ Finset.range (N + 1), ι (homogeneousComponent j P) * X 2 ^ (N - j)
  have hΦι : ∀ Q, Φ (ι Q) = LineRestrictionHom ![a, b] Q := by
    intro Q
    simp only [ι, hΦ, LineRestrictionHom, aeval_rename]
    have hf : (fun i => C (c i) * X 0) ∘ Fin.castSucc =
        fun i : Fin 2 => (C (![a, b] i) * X 0 : MvPolynomial (Fin 1) L) := by
      funext i; fin_cases i <;> simp [hc]
    rw [hf]
  have hEΦ : Φ E = 0 := by
    simp only [E, map_sum, map_mul, map_pow, hΦι]
    have h2 : Φ (X 2) = C 1 * X 0 := by simp [hΦ, LineRestrictionHom, hc]
    rw [h2]
    have : ∀ j ∈ Finset.range (N + 1), LineRestrictionHom ![a, b] (homogeneousComponent j P) *
        (C 1 * X 0) ^ (N - j) = C (aeval ![a, b] (homogeneousComponent j P)) * X 0 ^ N := by
      intro j hj
      rw [lineRestrictionHom_hom _ (homogeneousComponent_isHomogeneous j P), map_one, one_mul, mul_assoc,
        ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum, ← map_sum,
      hsum, hP, map_zero, zero_mul]
  have hE0 : E ≠ 0 := by
    intro h0
    let ε : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![X 0, X 1, 1]
    have hει : ∀ Q, ε (ι Q) = Q := by
      intro Q
      simp only [ε, ι, aeval_rename]
      have : (![X 0, X 1, 1] : Fin 3 → MvPolynomial (Fin 2) k) ∘ Fin.castSucc = X := by
        funext i; fin_cases i <;> rfl
      rw [this, aeval_X_left_apply]
    have := congrArg ε h0
    simp only [E, map_sum, map_mul, map_pow, hει, map_zero] at this
    have h2 : ε (X 2) = 1 := by simp [ε]
    simp only [h2, one_pow, mul_one] at this
    rw [hsum] at this
    exact hP0 this
  obtain ⟨f, hf, hfk⟩ := gauss_exists_prime_generator_ker Ψ hinj ⟨e E, by simpa using hE0, by rw [hΨ]; simpa using hEΦ⟩
  set De := e.symm f with hDe
  have hD : ∀ G, Φ G = 0 ↔ De ∣ G := by
    intro G
    have h1 : Φ G = Ψ (e G) := by rw [hΨ]; simp
    rw [h1, hfk]
    constructor
    · intro h
      have := map_dvd e.symm h
      simpa [hDe] using this
    · intro h
      have := map_dvd e h
      simpa [hDe] using this
  have hD0 : De ≠ 0 := by simpa [hDe] using hf.ne_zero
  refine ⟨De, prime_of_map_eq_zero_iff_dvd Φ.toRingHom hD0 hD, ?_, ?_⟩
  · refine ⟨De.totalDegree, ?_⟩
    have hcomp : ∀ j, De ∣ homogeneousComponent j De := by
      intro j
      rw [← hD, lineRestrictionHom_hom _ (homogeneousComponent_isHomogeneous j De),
        aeval_homogeneousComponent_eq_zero_of_lineRestriction c ((hD De).2 dvd_rfl) j, map_zero, zero_mul]
    have hz : ∀ j, j ≠ De.totalDegree → homogeneousComponent j De = 0 := by
      intro j hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · by_contra hne
        obtain ⟨m, hm⟩ := hcomp j
        have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hne hm
        have := congrArg totalDegree hm
        rw [totalDegree_mul_of_isDomain hD0 hm0,
          (homogeneousComponent_isHomogeneous j De).totalDegree hne] at this
        omega
      · exact homogeneousComponent_eq_zero _ _ hgt
    have : De = homogeneousComponent De.totalDegree De := by
      conv_lhs => rw [← sum_homogeneousComponent De]
      rw [Finset.sum_eq_single De.totalDegree (fun j _ hj => hz j hj)
        (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h)]
    have hhom := homogeneousComponent_isHomogeneous De.totalDegree De
    rw [← this] at hhom
    exact hhom
  · rintro G ⟨d, hG⟩
    rw [← hD, lineRestrictionHom_hom c hG]
    constructor
    · intro h
      rw [h, map_zero, zero_mul]
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact C_eq_zero.1 h
      · exact absurd h (pow_ne_zero _ (X_ne_zero 0))

end Core

open PadicSections.B

open IntermediateField IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_eq_one_of_isFunField {k F : Type} [Field k] [Field F] [Algebra k F] (hF : IsFunField k F) :
    Algebra.trdeg k F = 1 := by
  obtain ⟨-, ⟨x, hx, hxa⟩, -⟩ := hF
  have hbx : IsTranscendenceBasis k ![x] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr hx, ?_⟩
    rw [show Set.range ![x] = {x} by simp]
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F
  simpa [eq_comm] using hbx.lift_cardinalMk_eq_trdeg

theorem dualCurveFormExistsOfGen_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) : DualCurveFormExistsOfGen k F p := by
  intro y g Z B0 W δ H hG hδ hadj hgg
  have hFF : IsFunField k F := H.1
  have hb : Transcendental k (-(δ g)) := by
    intro halg
    have h2 : IsAlgebraic k (δ g) := by simpa using halg.neg
    obtain ⟨c, hc⟩ := hFF.2.2 _ h2
    apply hgg
    rw [← hc, Derivation.map_algebraMap]
  have hdep : ∃ P : MvPolynomial (Fin 2) k, P ≠ 0 ∧
      MvPolynomial.aeval ![-(g - y * δ g), -(δ g)] P = 0 := by
    by_contra hno
    push_neg at hno
    have hind : AlgebraicIndependent k ![-(g - y * δ g), -(δ g)] :=
      (algebraicIndependent_iff).2 fun P hP => by
        by_contra h
        exact hno P h hP
    have h3 := hind.cardinalMk_le_trdeg
    rw [trdeg_eq_one_of_isFunField hFF] at h3
    simp at h3
  obtain ⟨De, hpr, ⟨d, hd⟩, hiff⟩ := exists_prime_homogeneous_aeval_iff_dvd _ _ hb hdep
  refine ⟨De, hpr.irreducible, ⟨d, ?_, hd⟩, hiff⟩
  by_contra hlt
  push_neg at hlt
  interval_cases d
  · apply hpr.not_unit
    have h0 : De.totalDegree = 0 := hd.totalDegree hpr.ne_zero
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0]
    refine IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.2 ?_)
    intro hc
    apply hpr.ne_zero
    rw [h0, hc, map_zero]
  · have hmem : De ∈ Submodule.span k (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)) := by
      rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).2 hd
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
    have hz := (hiff De ⟨1, hd⟩).2 dvd_rfl
    rw [← hα, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Algebra.smul_def, mul_one] at hz
    set u := δ g with hu
    have hdm : ∀ (c : k) (w : F), δ (algebraMap k F c * w) = algebraMap k F c * δ w := by
      intro c w
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    have e1 : δ (-(g - y * u)) = y * δ u := by
      rw [map_neg, map_sub, Derivation.leibniz, hδ, ← hu, smul_eq_mul, smul_eq_mul]
      ring
    have h1 := congrArg δ hz
    rw [map_add, map_add, hdm, hdm, Derivation.map_algebraMap, e1, map_neg, map_zero] at h1
    have h2 : (algebraMap k F (α 0) * y - algebraMap k F (α 1)) * δ u = 0 := by
      linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_right hgg
    have ha0 : α 0 = 0 := by
      by_contra h0
      have hy : y = algebraMap k F (α 1 / α 0) := by
        rw [map_div₀]
        field_simp [(map_ne_zero_iff _ (algebraMap k F).injective).2 h0]
        linear_combination h3
      have := hδ
      rw [hy, Derivation.map_algebraMap] at this
      exact zero_ne_one this
    have ha1 : α 1 = 0 := by
      rw [ha0, map_zero, zero_mul, zero_sub, neg_eq_zero] at h3
      exact (map_eq_zero_iff _ (algebraMap k F).injective).1 h3
    have ha2 : α 2 = 0 := by
      rw [ha0, ha1, map_zero, zero_mul, zero_mul, zero_add, zero_add] at hz
      exact (map_eq_zero_iff _ (algebraMap k F).injective).1 hz
    apply hpr.ne_zero
    rw [← hα, Fin.sum_univ_three, ha0, ha1, ha2]
    simp

end G
end PadicSections
