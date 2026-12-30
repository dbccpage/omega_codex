import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.PrimitiveElement

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

def IntegersInclusion₄ (K : IntermediateField ℚ ℂ) : IntegersAwayFrom₂ K 1 →+* K where
  toFun x := ⟨x.1, (mem_localizedIntegers_one_iff.1 x.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coordinate_mem_regularSubring (i : Fin n) : yy Φ i ∈ RegK Φ K := pol_le (Subring.subset_closure (Or.inr ⟨i, rfl⟩))

theorem polynomialFunction_eq_aeval_map (r : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (τ : Φ.T) :
    pol Φ K r τ = MvPolynomial.aeval (Φ.y τ) (MvPolynomial.map (IntegersInclusion₄ K) r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [pol, cst, IntegersInclusion₄]
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Pi.mul_apply, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
    simp [pol, yy]

theorem totalDegree_map_of_injective₂ {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Injective f)
    (p : MvPolynomial (Fin n) R) : (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective p hf]

theorem regularFunction_growth (h : Std Φ K l) (f : RegK Φ K) :
    letI := polAlg (pol_le (Φ := Φ) (K := K)); IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) f →
    ∃ M : ℕ, ∀ φ : RegK Φ K →+* ℂ, ‖φ f‖ ≤ (2 + ‖fun i => φ ⟨yy Φ i, coordinate_mem_regularSubring i⟩‖) ^ M := by
  intro hf
  obtain ⟨M, hM⟩ := int_growth h ((polAlg_int pol_le f).1 hf)
  exact ⟨M, fun φ => hM (RegK Φ K) pol_le f.2 coordinate_mem_regularSubring φ⟩

theorem exists_tower_ringHom_extends (h : Std Φ K l) {N : ℕ} (X : Tow Φ K N) (φ : RegK Φ K →+* ℂ) (hφ : Function.Injective φ) :
    ∃ ψ : X.S →+* ℂ, ∀ f : RegK Φ K, ψ (Subring.inclusion X.le f) = φ f := by
  letI : Algebra (RegK Φ K) X.S := (Subring.inclusion X.le).toAlgebra
  haveI : IsDomain (RegK Φ K) := isDomain_of_le_analyticSubring h.fam (regularSubring_le_analyticSubring h.fam)
  haveI : IsDomain X.S := isDomain_of_le_analyticSubring h.fam fun f hf => X.an f hf
  haveI : FaithfulSMul (RegK Φ K) X.S :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective X.le)
  haveI : Algebra.IsAlgebraic (RegK Φ K) X.S := by
    refine ⟨fun x => ?_⟩
    let AH : X.S →ₐ[RegK Φ K] BaseFunction Φ := { X.S.subtype with commutes' := fun _ => rfl }
    exact ((isIntegral_algHom_iff AH Subtype.val_injective).1 (X.int x.1 x.2)).isAlgebraic
  obtain ⟨ψ, -, hψ⟩ := hom_ext (S := X.S) φ hφ
  exact ⟨ψ, hψ⟩

theorem exists_common_denominator_coeff_isIntegral [FiniteDimensional ℚ K] {ι : Type} [Fintype ι] (P : ι → MvPolynomial (Fin n) K) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ i μ, IsIntegral ℤ ((D : ℂ) * ((P i).coeff μ : ℂ)) := by
  have h1 : ∀ x : K, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : ℂ) * (x : ℂ)) := by
    intro x
    have hx : IsAlgebraic ℚ (algebraMap K ℂ x) := (Algebra.IsAlgebraic.isAlgebraic x).algebraMap
    have hx' : IsAlgebraic ℤ (algebraMap K ℂ x) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hx
    obtain ⟨d, hd, hi⟩ := hx'.exists_integral_multiple
    exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩
  choose d hd hdi using h1
  refine ⟨∏ p ∈ Finset.univ.sigma fun i => (P i).support, d ((P p.1).coeff p.2),
    Finset.prod_ne_zero_iff.2 fun p _ => hd _, fun i μ => ?_⟩
  by_cases hμ : μ ∈ (P i).support
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun p : (Σ _ : ι, Fin n →₀ ℕ) => d ((P p.1).coeff p.2))
      (show (⟨i, μ⟩ : Σ _ : ι, Fin n →₀ ℕ) ∈ Finset.univ.sigma fun i => (P i).support from
        Finset.mem_sigma.2 ⟨Finset.mem_univ i, hμ⟩)
    rw [he]
    have := (hdi ((P i).coeff μ)).mul (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := e))
    convert this using 1
    simp only [eq_intCast, Int.cast_mul]
    ring
  · rw [MvPolynomial.notMem_support_iff.1 hμ]
    simpa using (isIntegral_zero (R := ℤ) (B := ℂ))

theorem exists_map_eq_of_coeff_isIntegral (p : MvPolynomial (Fin n) K) (hp : ∀ μ, IsIntegral ℤ ((p.coeff μ : K) : ℂ)) :
    ∃ Q : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1), MvPolynomial.map (IntegersInclusion₄ K) Q = p := by
  have : p ∈ Set.range (MvPolynomial.map (IntegersInclusion₄ K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, mem_localizedIntegers_one_iff.2 ⟨(p.coeff μ).2, hp μ⟩⟩, rfl⟩
  exact this

theorem isIntegral_natCast_complex (m : ℕ) : IsIntegral ℤ (m : ℂ) := by
  simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (m : ℤ))

theorem add_mul_le_mul_succ_linear (A B M0 Q s : ℕ) : M0 + Q * s ≤ (A + B + 2 * M0 + 2 * Q) * (s + 1) := by
  have h1 : Q * s ≤ (A + B + 2 * M0 + 2 * Q) * s := Nat.mul_le_mul_right _ (by omega)
  have h2 : (A + B + 2 * M0 + 2 * Q) * (s + 1) = (A + B + 2 * M0 + 2 * Q) * s + (A + B + 2 * M0 + 2 * Q) := by ring
  linarith

theorem pow_mul_three_pow_le_two_pow (b k δ i M0 Q s : ℕ) (hb : b ≠ 0) (hi : i < δ) :
    b ^ (k * i) * (δ * 3 ^ (M0 + Q * s)) ≤ 2 ^ ((b * k * δ + δ + 2 * M0 + 2 * Q) * (s + 1)) := by
  have h1 : b ^ (k * i) ≤ (2 ^ b) ^ (k * δ) :=
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hb) (Nat.mul_le_mul_left k hi.le)).trans
      (Nat.pow_le_pow_left b.lt_two_pow_self.le _)
  have h2 : δ ≤ 2 ^ δ := δ.lt_two_pow_self.le
  have h3 : 3 ^ (M0 + Q * s) ≤ (2 ^ 2) ^ (M0 + Q * s) := Nat.pow_le_pow_left (by norm_num) _
  calc b ^ (k * i) * (δ * 3 ^ (M0 + Q * s)) ≤ (2 ^ b) ^ (k * δ) * (2 ^ δ * (2 ^ 2) ^ (M0 + Q * s)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = 2 ^ (b * (k * δ) + (δ + 2 * (M0 + Q * s))) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le ((b * k * δ + δ + 2 * M0) * s)])

theorem functionField_regular_element_lemma (h : Std Φ K l) {k : ℕ} (θ : RegK Φ K) (hθ : θ.1 = fun τ : Φ.T => Φ.b ^ k * Φ.a τ) :
    letI := polAlg (pol_le (Φ := Φ) (K := K)); IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) θ →
    ∀ P : Fin (minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) θ).natDegree → MvPolynomial (Fin n) K,
    (∀ τ ∈ Φ.T, ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ) = 0) → P = 0 := by
  letI := polAlg (pol_le (Φ := Φ) (K := K))
  set δ := (minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) θ).natDegree with hδ
  intro hθi P hP
  haveI := h.fin
  haveI : IsDomain (RegK Φ K) := isDomain_of_le_analyticSubring h.fam (regularSubring_le_analyticSubring h.fam)
  haveI : IsIntegrallyClosed (IntegersAwayFrom₂ K 1) := isIntegrallyClosed_integersAwayFrom_one
  haveI : IsIntegrallyClosed (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) := mv_closed _ n
  haveI : FaithfulSMul (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K) := polynomialAlgebra_faithful h.fam pol_le
  haveI : Module.IsTorsionFree (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K) :=
    Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  have hb : Φ.b ≠ 0 := h.fam.toBase.b_dvd.2.1
  funext i0
  have hδ0 : 0 < δ := i0.pos
  obtain ⟨D, hD0, hD⟩ := exists_common_denominator_coeff_isIntegral P
  have hlift : ∀ i : Fin δ, ∃ Q : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1), MvPolynomial.map (IntegersInclusion₄ K) Q =
      MvPolynomial.C ((D : K) * (Φ.b : K) ^ (k * (δ - 1 - i))) * P i := by
    intro i
    refine exists_map_eq_of_coeff_isIntegral _ fun μ => ?_
    rw [MvPolynomial.coeff_C_mul]
    have e : ((((D : K) * (Φ.b : K) ^ (k * (δ - 1 - i)) * (P i).coeff μ : K)) : ℂ) =
        (Φ.b : ℂ) ^ (k * (δ - 1 - i)) * ((D : ℂ) * ((P i).coeff μ : ℂ)) := by
      push_cast; ring
    rw [e]
    exact ((isIntegral_natCast_complex Φ.b).pow _).mul (hD i μ)
  choose Q hQ using hlift
  let q : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) := ∑ i : Fin δ, Polynomial.monomial (i : ℕ) (Q i)
  have hq : Polynomial.aeval θ q = 0 := by
    apply Subtype.ext
    funext τ
    simp only [q, map_sum, Polynomial.aeval_monomial, Algebra.smul_def]
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, Pi.mul_apply, Pi.pow_apply, ZeroMemClass.coe_zero,
      Pi.zero_apply]
    have e1 : ∀ i : Fin δ, ((algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K) (Q i) : RegK Φ K) : BaseFunction Φ) τ *
        θ.1 τ ^ (i : ℕ) = (D : ℂ) * (Φ.b : ℂ) ^ (k * (δ - 1)) *
          (MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ)) := by
      intro i
      have e2 : k * (δ - 1 - i) + k * i = k * (δ - 1) := by
        rw [← mul_add]; congr 1; have := i.2; omega
      change pol Φ K (Q i) τ * θ.1 τ ^ (i : ℕ) = _
      rw [polynomialFunction_eq_aeval_map, hQ i, hθ]
      simp only [map_mul, MvPolynomial.aeval_C, IntermediateField.algebraMap_apply]
      push_cast
      rw [← e2, pow_add, pow_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, hP τ τ.2, mul_zero]
  have hdvd := minpoly.isIntegrallyClosed_dvd hθi hq
  have hq0 : q = 0 := by
    by_contra hne
    have h1 := (minpoly.monic hθi).natDegree_le_of_dvd hne hdvd
    have h2 : q.natDegree ≤ δ - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_monomial_le _).trans (by have := i.2; omega)
    omega
  have hQ0 : Q i0 = 0 := by
    have := congrArg (fun p => Polynomial.coeff p (i0 : ℕ)) hq0
    simpa [q, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  have hQ' := hQ i0
  rw [hQ0, map_zero] at hQ'
  rcases mul_eq_zero.1 hQ'.symm with h0 | h0
  · rw [MvPolynomial.C_eq_zero] at h0
    simp [hD0, hb] at h0
  · simpa using h0

theorem base_two (h : Std Φ K l) : ∃ δ C₀ C : ℕ,
  (∀ P : Fin δ → MvPolynomial (Fin n) K, (∀ τ ∈ Φ.T, ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ) = 0) → P = 0) ∧
  ∀ N (X : Tow Φ K N) s (f : X.S), f.1 ∈ RegK Φ K → X.HasIntegralSize s f → ∃ P : Fin δ → MvPolynomial (Fin n) K,
    (∀ τ, (bd Φ ^ (s + C₀) * f.1) τ = ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ)) ∧
    ∀ i, (P i).totalDegree ≤ C * (s + 1) ∧ ∀ μ, IsSmallAlgebraicInteger (2 ^ (C * (s + 1))) ((P i).coeff μ) := by
  haveI := h.fin
  letI := polAlg (pol_le (Φ := Φ) (K := K))
  haveI : IsDomain (RegK Φ K) := isDomain_of_le_analyticSubring h.fam (regularSubring_le_analyticSubring h.fam)
  haveI : IsIntegrallyClosed (IntegersAwayFrom₂ K 1) := isIntegrallyClosed_integersAwayFrom_one
  haveI : IsIntegrallyClosed (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) := mv_closed _ n
  haveI : FaithfulSMul (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K) := polynomialAlgebra_faithful h.fam pol_le
  haveI : Algebra.IsAlgebraic (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K) :=
    polAlg_alg h pol_le fun f hf => isIntegral_algebraMap (R := RegK Φ K) (x := (⟨f, hf⟩ : RegK Φ K))
  have hb : Φ.b ≠ 0 := h.fam.toBase.b_dvd.2.1
  obtain ⟨k, C₁, θ, W, hθ, hθi, hWi, hW, hadj⟩ := reg_prim h
  set δ := (minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) θ).natDegree with hδ
  obtain ⟨c, hci, hco⟩ := coord hθi
  obtain ⟨MW, hMW⟩ := regularFunction_growth h W hWi
  choose Mc hMc using fun i => regularFunction_growth h (c i) (hci i)
  refine ⟨δ, C₁, Φ.b * k * δ + δ + 2 * (MW + ∑ i, Mc i) + 2 * (cc Φ ^ 2 + 1),
    functionField_regular_element_lemma h θ hθ hθi, ?_⟩
  intro N X s f hfr hsz
  obtain ⟨hh, hh1, hhi, hhb⟩ := hsz
  have hbd : bd Φ ∈ RegK Φ K := by
    obtain ⟨D', hD', -⟩ := bd_pol h
    rw [← hD']
    apply pol_le
    rw [← pol_range]
    exact RingHom.mem_range_self _ _
  let h' : RegK Φ K := ⟨hh.1, by rw [hh1]; exact mul_mem (pow_mem hbd s) hfr⟩
  have hh'i : IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h' := (polAlg_int pol_le h').2 hhi
  obtain ⟨P', hP'eq, hP'b⟩ := hco (W * h') (hWi.mul hh'i) (hadj _)
  refine ⟨fun i => MvPolynomial.C ((Φ.b : K) ^ (k * (i : ℕ))) * MvPolynomial.map (IntegersInclusion₄ K) (P' i), ?_, ?_⟩
  · have key : bd Φ ^ (s + C₁) * f.1 =
        ((∑ i, P' i • θ ^ (i : ℕ) : RegK Φ K) : BaseFunction Φ) := by
      rw [← hP'eq, pow_add, mul_comm (bd Φ ^ s), mul_assoc, ← hh1, ← hW]
      change (((W * Polynomial.aeval θ (Polynomial.derivative (minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) θ))) * h' :
        RegK Φ K) : BaseFunction Φ) = _
      congr 1
      ring
    intro τ
    rw [key, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Subring.coe_mul, SubmonoidClass.coe_pow, Pi.mul_apply, Pi.pow_apply]
    change pol Φ K (P' i) τ * θ.1 τ ^ (i : ℕ) = _
    rw [polynomialFunction_eq_aeval_map, hθ]
    simp only [map_mul, MvPolynomial.aeval_C, IntermediateField.algebraMap_apply]
    push_cast
    rw [mul_pow, ← pow_mul]
    ring
  · intro i
    have E : ∀ σ : ℂ ≃+* ℂ,
        (MvPolynomial.map (σ.toRingHom.comp (IntegersAwayFrom₂ K 1).subtype) (P' i)).totalDegree ≤
          (MW + ∑ i, Mc i) + (cc Φ ^ 2 + 1) * s ∧
        ∀ μ, ‖(MvPolynomial.map (σ.toRingHom.comp (IntegersAwayFrom₂ K 1).subtype) (P' i)).coeff μ‖ ≤
          δ * 3 ^ ((MW + ∑ i, Mc i) + (cc Φ ^ 2 + 1) * s) := by
      intro σ
      apply mv_growth
      intro y hy
      have hj := gen_inj K σ.toRingHom hy
      rw [MvPolynomial.eval_map]
      refine hP'b _ hj i _ fun φ hφ hφj => ?_
      have hyφ : (fun t => φ ⟨yy Φ t, coordinate_mem_regularSubring t⟩) = y := by
        funext t
        have e : algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K) (MvPolynomial.X t) =
            ⟨yy Φ t, coordinate_mem_regularSubring t⟩ := Subtype.ext (MvPolynomial.eval₂Hom_X' _ _ _)
        rw [← e, hφj]
        exact MvPolynomial.eval₂Hom_X' _ _ _
      obtain ⟨ψ, hψ⟩ := exists_tower_ringHom_extends h X φ hφ
      have b1 := hMW φ
      have b2 := hMc i φ
      rw [hyφ] at b1 b2
      have b3 : ‖φ h'‖ ≤ (2 + ‖y‖) ^ ((cc Φ ^ 2 + 1) * s) := by
        have := hhb ψ
        have e1 : hh = Subring.inclusion X.le h' := Subtype.ext rfl
        have e2 : (fun t => ψ (X.y t)) = y := by
          funext t
          rw [show X.y t = Subring.inclusion X.le ⟨yy Φ t, coordinate_mem_regularSubring t⟩ from Subtype.ext rfl, hψ]
          exact congrFun hyφ t
        rw [e1, hψ, e2] at this
        exact this
      have E1 : (1 : ℝ) ≤ 2 + ‖y‖ := by linarith [norm_nonneg y]
      have hMi : Mc i ≤ ∑ j, Mc j := Finset.single_le_sum (fun j _ => Nat.zero_le (Mc j)) (Finset.mem_univ i)
      rw [map_mul, map_mul, norm_mul, norm_mul]
      calc ‖φ W‖ * ‖φ h'‖ * ‖φ (c i)‖
          ≤ (2 + ‖y‖) ^ MW * (2 + ‖y‖) ^ ((cc Φ ^ 2 + 1) * s) * (2 + ‖y‖) ^ (Mc i) := by gcongr
        _ = (2 + ‖y‖) ^ (MW + (cc Φ ^ 2 + 1) * s + Mc i) := by rw [pow_add, pow_add]
        _ ≤ (2 + ‖y‖) ^ ((MW + ∑ i, Mc i) + (cc Φ ^ 2 + 1) * s) := pow_le_pow_right₀ E1 (by omega)
    have hinj : ∀ σ : ℂ ≃+* ℂ, Function.Injective (σ.toRingHom.comp (IntegersAwayFrom₂ K 1).subtype) :=
      fun σ => σ.injective.comp Subtype.val_injective
    refine ⟨?_, fun μ => ⟨?_, fun σ => ?_⟩⟩
    · calc _ ≤ (MvPolynomial.C ((Φ.b : K) ^ (k * (i : ℕ)))).totalDegree +
            (MvPolynomial.map (IntegersInclusion₄ K) (P' i)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = (MvPolynomial.map ((RingEquiv.refl ℂ).toRingHom.comp (IntegersAwayFrom₂ K 1).subtype) (P' i)).totalDegree := by
          rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_map_of_injective₂ (hinj _), totalDegree_map_of_injective₂]
          intro x y hxy
          exact Subtype.ext (congrArg (fun z : K => (z : ℂ)) hxy)
        _ ≤ _ := (E _).1.trans (add_mul_le_mul_succ_linear _ _ _ _ _)
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      change IsIntegral ℤ ((Φ.b : ℂ) ^ (k * (i : ℕ)) * ((P' i).coeff μ : ℂ))
      exact ((isIntegral_natCast_complex Φ.b).pow _).mul (mem_localizedIntegers_one_iff.1 ((P' i).coeff μ).2).2
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      change ‖σ ((Φ.b : ℂ) ^ (k * (i : ℕ)) * ((P' i).coeff μ : ℂ))‖ ≤ _
      have hc := (E σ).2 μ
      rw [MvPolynomial.coeff_map] at hc
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have hN := pow_mul_three_pow_le_two_pow Φ.b k δ i (MW + ∑ i, Mc i) (cc Φ ^ 2 + 1) s hb i.2
      calc (Φ.b : ℝ) ^ (k * (i : ℕ)) * ‖σ ((P' i).coeff μ : ℂ)‖
          ≤ (Φ.b : ℝ) ^ (k * (i : ℕ)) * (δ * 3 ^ ((MW + ∑ i, Mc i) + (cc Φ ^ 2 + 1) * s)) := by gcongr; exact hc
        _ ≤ _ := by exact_mod_cast hN
theorem functionFieldBase_holds : SizedFunctionsAreSmallPolynomials := fun _ _ _ _ _ _ _ a b c _ => base_two ⟨a, b, c⟩

end MumfordTateTateForms.LG
