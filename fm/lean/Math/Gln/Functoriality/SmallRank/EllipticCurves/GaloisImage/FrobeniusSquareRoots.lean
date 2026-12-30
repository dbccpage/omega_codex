import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.LangTheorem
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open scoped Nat
noncomputable section
namespace EllipticTateModule
namespace InertPlaceTraceZero

theorem exists_field_frobenius_sqrt_of_split (hI : T.AbelianInertiaImages) (a q : ℤ) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], SplC l N →
    ∃ x : ZMod l, (x ^ 2) ^ 2 - a * x ^ 2 + q = 0 := by
  let f : ℤ[X] := X ^ 4 - C a * X ^ 2 + C q
  have hm : f.Monic := by simp only [f]; monicity!
  have hdg : f.natDegree = 4 := by simp only [f]; compute_degree!
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_aeval_eq_zero Qb f (by
    rw [degree_eq_natDegree hm.ne_zero, hdg]; decide)
  have hγ' : γ ^ 4 - a * γ ^ 2 + q = 0 := by simpa [f] using hγ
  have hint : IsIntegral ℤ γ := ⟨f, hm, by rwa [← aeval_def]⟩
  refine ⟨IntermediateField.adjoin ℚ {γ}, IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral γ), fun l _ hS => ?_⟩
  have lp : l.Prime := Fact.out
  obtain ⟨P, hP, hl⟩ := TotallyRealFunctoriality.V4.ex_P lp
  obtain ⟨fr, hφ⟩ := hI.2.2.1 ⊥ P inferInstance hP
  have hφD := (hI.2.2.2 ⊥ ⊥ P fr inferInstance inferInstance hP hφ).1.1
  have hfix : fr γ = γ := mem_Gal_adjoin.1 (hS P hP hl hφD)
  let y : Zb := ⟨γ, hint⟩
  have hy : fr • y = y := RingOfIntegers.ext hfix
  have h2 := hφ.2 y
  rw [card_bot lp hP hl, hy] at h2
  letI := Ideal.Quotient.field P
  have hc : CharP (Zb ⧸ P) l := (CharP.charP_iff_prime_eq_zero lp).2
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem.2 hl))
  have e1 : (Ideal.Quotient.mk P y) ^ l = Ideal.Quotient.mk P y := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 h2
    rw [map_sub, map_pow, sub_eq_zero] at this; exact this.symm
  obtain ⟨z, hz⟩ := PerfectRingCohomology.PhiModuleAlgebra.int_of_pow (p := l) e1
  refine ⟨z, ?_⟩
  have e2 : y ^ 4 - a * y ^ 2 + q = 0 := RingOfIntegers.ext (by
    have yy : algebraMap Zb Qb y = γ := rfl
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero, yy]; exact hγ')
  have e3 : ((z ^ 4 - a * z ^ 2 + q : ℤ) : Zb) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := congrArg (Ideal.Quotient.mk P) e2
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero, hz] at this
    push_cast; simpa using this
  have e4 := (int_mem lp hP hl _).1 e3
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 e4
  push_cast at this
  linear_combination this

theorem tot_dvd {D n : ℕ} (hn : n ≠ 0) (h : n.totient ≤ D) : n ∣ ((D + 1)!) ^ D := by
  have hf : (D + 1)! ≠ 0 := Nat.factorial_ne_zero _
  rw [← Nat.factorization_prime_le_iff_dvd hn (pow_ne_zero _ hf)]
  intro p hp
  by_cases hpn : p ∣ n
  · have ha : 0 < n.factorization p := hp.factorization_pos_of_dvd hn hpn
    have h1 : (p ^ n.factorization p).totient ∣ n.totient := Nat.totient_dvd_of_dvd (Nat.ordProj_dvd n p)
    rw [Nat.totient_prime_pow hp ha] at h1
    have h2 := (Nat.le_of_dvd (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)) h1).trans h
    have p1 : 0 < p - 1 := by have := hp.two_le; omega
    have h3 := (Nat.le_mul_of_pos_right (p ^ (n.factorization p - 1)) p1).trans h2
    have h4 := (Nat.le_mul_of_pos_left (p - 1) (pow_pos hp.pos (n.factorization p - 1))).trans h2
    have h5 : n.factorization p - 1 < p ^ (n.factorization p - 1) := Nat.lt_pow_self hp.one_lt
    have hpd : p ∣ (D + 1)! := Nat.dvd_factorial hp.pos (by omega)
    have h6 : 1 ≤ ((D + 1)!).factorization p := hp.factorization_pos_of_dvd hf hpd
    rw [Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact (by omega : n.factorization p ≤ D * 1).trans (Nat.mul_le_mul_left _ h6)
  · rw [Nat.factorization_eq_zero_of_not_dvd hpn]; exact Nat.zero_le _

theorem deg_le (F : Fld) [FiniteDimensional ℚ F] (z t : Qb) (ht : t ∈ F) (hz : z ^ 2 - t * z + 1 = 0) :
    (minpoly ℚ z).natDegree ≤ 2 * Module.finrank ℚ F := by
  let p : F[X] := X ^ 2 - C (⟨t, ht⟩ : F) * X + 1
  have pm : p.Monic := by simp only [p]; monicity!
  have pd : p.natDegree = 2 := by simp only [p]; compute_degree!
  have pz : aeval z p = 0 := by simpa [p] using hz
  have iz : IsIntegral F z := ⟨p, pm, by rwa [← aeval_def]⟩
  have h1 : (minpoly F z).natDegree ≤ 2 := by
    have := minpoly.min F z pm pz
    rw [degree_eq_natDegree (minpoly.ne_zero iz), degree_eq_natDegree pm.ne_zero, pd] at this
    exact_mod_cast this
  let L := IntermediateField.adjoin F {z}
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional iz
  have : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ F L
  have h2 : Module.finrank F L = (minpoly F z).natDegree := IntermediateField.adjoin.finrank iz
  have h3 := Module.finrank_mul_finrank ℚ F L
  let w : L := ⟨z, IntermediateField.mem_adjoin_simple_self F z⟩
  have h4 : (minpoly ℚ w).natDegree ≤ Module.finrank ℚ L := minpoly.natDegree_le w
  have h5 : minpoly ℚ z = minpoly ℚ w := minpoly.algebraMap_eq (algebraMap L Qb).injective w
  rw [h5]; nlinarith
end InertPlaceTraceZero
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
noncomputable section
namespace EllipticTateModule
namespace InertPlaceTraceZero

theorem pm' {d : ℕ} {δ : Qb} (hδ : δ ^ 2 = -(d : Qb)) (g : G) : g δ = δ ∨ g δ = -δ :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hδ]; simp)

theorem ex_cc : ∃ φ : Qb →+* ℂ, ∃ c : G, ∀ x, φ (c x) = (starRingEnd ℂ) (φ x) := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  exact ⟨φ, exists_conj φ⟩

theorem unit_deg {F M : Fld} [FiniteDimensional ℚ F] (t : IsTotallyReal F) (hQ : IsQuadraticExtensionFld F M) {z : Qb} (hz : z ∈ M)
    {n : ℕ} (hn : n ≠ 0) (h1 : z ^ n = 1) (h2 : z ^ 2 ≠ 1) {φ : Qb →+* ℂ} {c : G}
    (hc : ∀ x, φ (c x) = (starRingEnd ℂ) (φ x)) :
    c ∉ Gal M ∧ c z = z⁻¹ ∧ (minpoly ℚ z).natDegree ≤ 2 * Module.finrank ℚ F := by
  have z0 : z ≠ 0 := fun e => by simp [e, hn] at h1
  have cz : c z = z⁻¹ := φ.injective (by
    have hw : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h1, map_one]) hn
    have w0 : φ z ≠ 0 := (map_ne_zero φ).2 z0
    rw [hc, map_inv₀]
    apply eq_inv_of_mul_eq_one_left
    rw [Complex.conj_mul', hw]; simp)
  have cM : c ∉ Gal M := fun m => h2 (by
    have := mem_Gal.1 m z hz
    rw [cz] at this
    rw [sq]; nth_rewrite 1 [← this]; exact inv_mul_cancel₀ z0)
  have cF := SolubleTowers.Tw.complexConj_mem_gal_of_isTotallyReal t hc
  have fx : ∀ g ∈ Gal F, g (z + z⁻¹) = z + z⁻¹ := fun g hg => by
    by_cases gm : g ∈ Gal M
    · simp [mem_Gal.1 gm z hz]
    · have e := mem_Gal.1 (hQ.two g hg c cF gm cM) z hz
      simp only [AlgEquiv.mul_apply, cz, map_inv₀] at e
      have e' : g z = z⁻¹ := by rw [← inv_inv (g z), e]
      rw [map_add, map_inv₀, e', inv_inv, add_comm]
  have tF : z + z⁻¹ ∈ F := by
    have : z + z⁻¹ ∈ IntermediateField.fixedField F.fixingSubgroup :=
      (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => fx g hg
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
  exact ⟨cM, cz, deg_le F z _ tF (by field_simp; ring)⟩

theorem exists_field_rootsOfUnity_sq_eq_one (F : Fld) (h : TR F) : (∃ c ∈ Gal F, IsComplexConjugation₄ c) ∧ (∀ c, IsComplexConjugation₄ c → c ∈ Gal F) ∧ ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ M, IsQuadraticExtensionFld F M → (∃ g ∈ Gal (F ⊔ N), g ∉ Gal M) → ∀ z ∈ M, ∀ n : ℕ, n ≠ 0 → z ^ n = 1 → z ^ 2 = 1 := by
  obtain ⟨hF, t⟩ := h
  obtain ⟨φ, c, hc⟩ := ex_cc
  have all : ∀ c, IsComplexConjugation₄ c → c ∈ Gal F := fun c ⟨φ, hc⟩ => SolubleTowers.Tw.complexConj_mem_gal_of_isTotallyReal t hc
  refine ⟨⟨c, SolubleTowers.Tw.complexConj_mem_gal_of_isTotallyReal t hc, φ, hc⟩, all, ?_⟩
  let D := 2 * Module.finrank ℚ F
  have n0 : 0 < (D + 1).factorial ^ D := pow_pos (Nat.factorial_pos _) _
  refine ⟨cyc ((D + 1).factorial ^ D), fd_cyc n0, fun M hQ ⟨g, hg, hgM⟩ z hz n hn h1 => ?_⟩
  by_contra h2
  obtain ⟨cM, cz, hd⟩ := unit_deg t hQ hz hn h1 h2 hc
  have hpr : IsPrimitiveRoot z (orderOf z) := IsPrimitiveRoot.orderOf z
  have o0 : 0 < orderOf z := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h1⟩)
  have ht : (orderOf z).totient ≤ D := by
    rw [← natDegree_cyclotomic (orderOf z) ℚ, cyclotomic_eq_minpoly_rat hpr o0]; exact hd
  obtain ⟨m, hm⟩ := tot_dvd o0.ne' ht
  have zN : z ^ ((D + 1).factorial ^ D) = 1 := by rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]
  have gz : g z = z := mem_Gal_cyc.1 (mem_Gal_sup.1 hg).2 z zN
  have gF := (mem_Gal_sup.1 hg).1
  have e := mem_Gal.1 (hQ.two g gF c (SolubleTowers.Tw.complexConj_mem_gal_of_isTotallyReal t hc) hgM cM) z hz
  simp only [AlgEquiv.mul_apply, cz, map_inv₀, gz] at e
  exact h2 (by rw [sq]; nth_rewrite 1 [← e]; exact inv_mul_cancel₀ (fun e0 => by simp [e0, hn] at h1))

theorem quadratic_adjoin_sqrt_imaginary_or_real (F : Fld) (d : ℕ) (δ : Qb) (h : TR F) (d0 : 0 < d) : (δ ^ 2 = -(d : Qb) →
    IsQuadraticExtensionFld F (F ⊔ IntermediateField.adjoin ℚ {δ}) ∧ ∀ c, IsComplexConjugation₄ c → c ∉ Gal (IntermediateField.adjoin ℚ {δ})) ∧
    (δ ^ 2 = (d : Qb) → TR (F ⊔ IntermediateField.adjoin ℚ {δ})) := by
  obtain ⟨hF, t⟩ := h
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
  refine ⟨fun hδ => ?_, fun hδ => ⟨inferInstance, ?_⟩⟩
  · have nc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal (IntermediateField.adjoin ℚ {δ}) := fun c ⟨φ, hc⟩ m => by
      have e := hc δ
      rw [mem_Gal_adjoin.1 m] at e
      obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 e.symm
      have e2 := congrArg φ hδ
      rw [map_pow, hr, map_neg, map_natCast] at e2
      have e3 : r ^ 2 = -(d : ℝ) := by exact_mod_cast e2
      have : (0 : ℝ) < d := by exact_mod_cast d0
      nlinarith [sq_nonneg r]
    refine ⟨⟨le_sup_left, inferInstance, fun g hg h hh a b => mem_Gal_sup.2 ⟨mul_mem hg hh, ?_⟩, ?_⟩, nc⟩
    · have na : ∀ {x : G}, x ∈ Gal F → x ∉ Gal (F ⊔ IntermediateField.adjoin ℚ {δ}) → x δ = -δ := fun {x} hx hn =>
        (pm' hδ x).resolve_left fun e => hn (mem_Gal_sup.2 ⟨hx, mem_Gal_adjoin.2 e⟩)
      rw [mem_Gal_adjoin]
      simp [AlgEquiv.mul_apply, na hh b, na hg a]
    · obtain ⟨φ, c, hc⟩ := ex_cc
      exact ⟨c, SolubleTowers.Tw.complexConj_mem_gal_of_isTotallyReal t hc, fun m => nc c ⟨φ, hc⟩ (mem_Gal_sup.1 m).2⟩
  · have : NumberField (F ⊔ IntermediateField.adjoin ℚ {δ} : Fld) := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    refine SolubleTowers.Tw.tr_of fun x hx φ => ?_
    obtain ⟨c, hc⟩ := exists_conj φ
    have hr : (starRingEnd ℂ) (φ δ) = φ δ := by
      have e2 : (φ δ) ^ 2 = ((Real.sqrt d : ℝ) : ℂ) ^ 2 := by
        rw [← map_pow, hδ, map_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with e | e <;> rw [e] <;> simp
    have m : c ∈ Gal (F ⊔ IntermediateField.adjoin ℚ {δ}) := mem_Gal_sup.2 ⟨SolubleTowers.Tw.complexConj_mem_gal_of_isTotallyReal t hc,
      mem_Gal_adjoin.2 (φ.injective (by rw [hc, hr]))⟩
    rw [← hc, mem_Gal.1 m x hx]
end InertPlaceTraceZero
end EllipticTateModule
end
end
