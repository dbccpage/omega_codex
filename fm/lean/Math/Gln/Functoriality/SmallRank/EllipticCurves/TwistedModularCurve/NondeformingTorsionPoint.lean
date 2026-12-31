import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve IsLocalRing
noncomputable section
namespace TotallyRealModularity.P.D
section core
variable {κ : Type} [Field κ]

lemma spec (l : ℕ) (h : κ[X][X]) (hψ : (cv (1 : κ[X]) X).preΨ' l = expand κ[X] l h) (s : κ) :
    (cv (1 : κ) s).preΨ' l = expand κ l (h.map (evalRingHom s)) := by
  have e : (cv (1 : κ[X]) X).map (evalRingHom s) = cv 1 s := by
    simp [cv, WeierstrassCurve.map]
  rw [← e, map_preΨ', hψ, map_expand]

lemma divisionFamily_eq_taylor_of_expand (l : ℕ) (h : κ[X][X]) (hψ : (cv (1 : κ[X]) X).preΨ' l = expand κ[X] l h) (s x₀ : κ) :
    fam l 1 s x₀ = taylor s (h.eval (C (x₀ ^ l))) := by
  have e : (cv (1 : κ[X]) X).map (compRingHom (X + C s)) = cv (C 1) (C s + X) := by
    simp [cv, WeierstrassCurve.map, add_comm]
  have e2 : (C x₀ : κ[X]) = compRingHom (X + C s) (C x₀) := by simp
  rw [fam, ← e, map_preΨ', hψ, e2, eval_map, eval₂_at_apply, expand_eval, ← C_pow]
  simp [taylor_apply]

lemma eval_eval_C_eq_sum_and_derivative (h : κ[X][X]) (m : ℕ) (hd : h.natDegree ≤ m) (y s : κ) :
    (h.eval (C y)).eval s = ∑ i ∈ Finset.range (m + 1), (h.coeff i).eval s * y ^ i ∧
    (derivative (h.eval (C y))).eval s = ∑ i ∈ Finset.range (m + 1), (derivative (h.coeff i)).eval s * y ^ i := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp_rw [← C_pow]
  simp only [derivative_sum, eval_finsetSum, derivative_mul, derivative_C, eval_add, eval_mul, eval_C, mul_zero, add_zero, and_self]

lemma core_coeff (h : κ[X][X]) (m : ℕ) (hm : 0 < m) (hd : h.natDegree ≤ m) (s : κ) (Y : Finset κ) (hY : Y.card = m)
    (hr : ∀ y ∈ Y, (h.eval (C y)).eval s = 0 ∧ (derivative (h.eval (C y))).eval s = 0) :
    ((h.coeff m) * derivative (h.coeff 0) - derivative (h.coeff m) * h.coeff 0).eval s = 0 := by
  set g : ℕ → κ := fun i => (h.coeff m).eval s * (derivative (h.coeff i)).eval s -
    (derivative (h.coeff m)).eval s * (h.coeff i).eval s with hg
  set G : κ[X] := ∑ i ∈ Finset.range m, C (g i) * X ^ i with hG
  have hdeg : G.natDegree ≤ m - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have := Finset.mem_range.1 hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hz : G = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' G Y
    · intro y hy
      obtain ⟨a, b⟩ := eval_eval_C_eq_sum_and_derivative h m hd y s
      obtain ⟨r1, r2⟩ := hr y hy
      have e : G.eval y = (h.coeff m).eval s * (derivative (h.eval (C y))).eval s -
          (derivative (h.coeff m)).eval s * (h.eval (C y)).eval s := by
        rw [a, b, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
        have : (h.coeff m).eval s * ((derivative (h.coeff m)).eval s * y ^ m) -
            (derivative (h.coeff m)).eval s * ((h.coeff m).eval s * y ^ m) = 0 := by ring
        rw [this, add_zero, hG, eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hg]; ring
      rw [e, r1, r2]; simp
    · omega
  have h0 : G.eval 0 = g 0 := by
    rw [hG, eval_finsetSum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hm)]
    · simp
    · intro i _ hi; simp [hi]
  rw [hz] at h0
  simpa [hg] using h0.symm

lemma last (H h₀ : κ[X]) (e N : ℕ) (hN : 0 < N) (h0 : h₀ = (-1) ^ e * X ^ N) (hH : H.eval 0 ≠ 0) (hNκ : (N : κ) ≠ 0)
    (hP : H * derivative h₀ - derivative H * h₀ = 0) : False := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hu : ((-1 : κ[X]) ^ e) * X ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (pow_ne_zero _ X_ne_zero)
  have e1 : ((-1 : κ[X]) ^ e * X ^ n) * (H * C ((n + 1 : ℕ) : κ) - derivative H * X) = 0 := by
    rw [← hP, h0]
    simp [derivative_pow]
    ring
  have e2 := (mul_eq_zero.1 e1).resolve_left hu
  have e3 := congrArg (eval 0) e2
  simp at e3
  exact e3.elim hH (fun h => hNκ (by simpa using h))

lemma eval_eval_C_eq_eval_map_evalRingHom (h : κ[X][X]) (y s : κ) : (h.eval (C y)).eval s = (h.map (evalRingHom s)).eval y := by
  have e2 : y = evalRingHom s (C y) := by simp
  conv_rhs => rw [e2, eval_map, eval₂_at_apply]
  simp

theorem der_core (κ : Type) [Field κ] [Infinite κ] (l : ℕ) [CharP κ l] (hl : l.Prime) (h5 : 5 ≤ l)
    (fac : ∀ a₂ a₄ : κ, (cv a₂ a₄).Δ ≠ 0 → ∃ (c : κ) (Z : Finset κ), c ≠ 0 ∧
      (cv a₂ a₄).preΨ' l = C c * ∏ x ∈ Z, (X - C x) ^ l ∧ (Z.card = 0 ∨ Z.card = (l - 1) / 2))
    (e : Exp) (t : Two) : ∃ a₄ x₀ : κ, (cv 1 a₄).Δ ≠ 0 ∧ hs l (cv 1 a₄) ≠ 0 ∧
      (fam l 1 a₄ x₀).coeff 0 = 0 ∧ (fam l 1 a₄ x₀).coeff 1 ≠ 0 := by
  classical
  by_contra hno
  push_neg at hno
  have : Fact l.Prime := ⟨hl⟩
  have hodd : Odd l := hl.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hodd
  have hm' : (l - 1) / 2 = m := by omega
  obtain ⟨h, χ, hψ0, hd⟩ := e l κ[X] 1 X hl h5
  have hψ : (cv (1 : κ[X]) X).preΨ' l = expand κ[X] l h := by
    rw [hψ0, show ((l : ℕ) : κ[X]) = 0 from CharP.cast_eq_zero _ l]; simp
  rw [hm'] at hd
  set H := h.coeff m with hHd
  have hsH : ∀ s, hs l (cv (1 : κ) s) = H.eval s := by
    intro s
    rw [hs, spec l h hψ, hm', mul_comm, coeff_expand_mul hl.pos, coeff_map]
    simp [hHd]
  have hH0 : H.eval 0 ≠ 0 := by rw [← hsH]; exact t.2 l κ hl (by omega)
  have h2κ : (2 : κ) ≠ 0 := by
    intro h2
    have h' : ((2 : ℕ) : κ) = 0 := by exact_mod_cast h2
    have := (CharP.cast_eq_zero_iff κ l 2).1 h'
    have := Nat.le_of_dvd two_pos this
    omega
  have hΔ : ∀ s : κ, s ≠ 0 → 4 * s ≠ 1 → (cv (1 : κ) s).Δ ≠ 0 := by
    intro s h0 h4
    have e1 : (cv (1 : κ) s).Δ = 2 ^ 4 * s ^ 2 * (1 - 4 * s) := by
      simp [WeierstrassCurve.Δ, cv, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2κ) (pow_ne_zero _ h0)) (sub_ne_zero.2 (Ne.symm h4))
  have hP : ∀ s : κ, H.eval s ≠ 0 → s ≠ 0 → 4 * s ≠ 1 →
      (H * derivative (h.coeff 0) - derivative H * h.coeff 0).eval s = 0 := by
    intro s hHs h0 h4
    obtain ⟨c, Z, hc, hf, hZ⟩ := fac 1 s (hΔ s h0 h4)
    rw [hm'] at hZ
    have hcard : Z.card = m := by
      rcases hZ with hz | hz
      · exfalso
        rw [Finset.card_eq_zero] at hz
        apply hHs
        rw [← hsH, hs, hf, hz, hm']
        simp only [Finset.prod_empty, mul_one]
        rw [coeff_C_ne_zero]
        have : 0 < m := by omega
        have := Nat.mul_pos hl.pos this
        omega
      · exact hz
    have hinj : Function.Injective (fun x : κ => x ^ l) := frobenius_inj κ l
    apply core_coeff h m (by omega) hd s (Z.image (fun x : κ => x ^ l))
      (by rw [Finset.card_image_of_injective _ hinj, hcard])
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hr : ((cv (1 : κ) s).preΨ' l).eval x = 0 := by
      rw [hf, eval_mul, eval_prod, Finset.prod_eq_zero hx]
      · simp
      · simp [hl.ne_zero]
    have r1 : (h.eval (C (x ^ l))).eval s = 0 := by
      rw [spec l h hψ, expand_eval] at hr
      rw [eval_eval_C_eq_eval_map_evalRingHom, hr]
    have c0 : (fam l 1 s x).coeff 0 = 0 := by
      rw [divisionFamily_eq_taylor_of_expand l h hψ, taylor_coeff_zero, r1]
    have c1 := hno s x (hΔ s h0 h4) (by rw [hsH]; exact hHs) c0
    rw [divisionFamily_eq_taylor_of_expand l h hψ, taylor_coeff_one] at c1
    exact ⟨r1, c1⟩
  have hH : H ≠ 0 := by
    intro h0; rw [h0] at hH0; simp at hH0
  have hQ : H * X * (1 - C 4 * X) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hH X_ne_zero) ?_
    intro h0
    have := congrArg (eval 0) h0
    simp at this
  have hPQ : (H * derivative (h.coeff 0) - derivative H * h.coeff 0) * (H * X * (1 - C 4 * X)) = 0 := by
    apply Polynomial.funext
    intro s
    rw [eval_mul, eval_zero]
    by_cases a : H.eval s = 0
    · simp [a]
    by_cases b : s = 0
    · simp [b]
    by_cases c : 4 * s = 1
    · simp [c]
    rw [hP s a b c, zero_mul]
  have hP0 := (mul_eq_zero.1 hPQ).resolve_right hQ
  obtain ⟨e', he⟩ := t.1 κ[X] 1 X l ⟨m, hm⟩
  rw [hψ, expand_eval, zero_pow hl.ne_zero, ← coeff_zero_eq_eval_zero] at he
  have hN : (l ^ 2 - 1) / 4 = m * (m + 1) := by
    have : l ^ 2 - 1 = 4 * (m * (m + 1)) := by
      have : l ^ 2 = 4 * (m * (m + 1)) + 1 := by rw [hm]; ring
      omega
    omega
  rw [hN] at he
  refine last H _ e' _ (Nat.mul_pos (by omega) (by omega)) he hH0 ?_ hP0
  intro h0
  have h1 : (l : κ) = 0 := CharP.cast_eq_zero κ l
  rw [hm] at h1
  push_cast at h0 h1
  have : (1 : κ) = 0 := by linear_combination (2 * (m : κ) + 1) * h1 - 4 * h0
  exact one_ne_zero this
end core

lemma resAlgClosed (O : ValuationSubring Qb) : IsAlgClosed (ResidueField O) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hsurj : Function.Surjective (residue O) := residue_surjective
  have hl : p ∈ lifts (residue O) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact hsurj _
  obtain ⟨q, hq, hdeg, hmon⟩ := lifts_and_degree_eq_and_monic hl hp
  have hd0 : (q.map (algebraMap O Qb)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective O Qb), hdeg]
    intro h0
    exact hirr.natDegree_pos.ne' (natDegree_eq_of_degree_eq_some h0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd0
  have hint : IsIntegral O z := ⟨q, hmon, by rwa [IsRoot, eval_map, ] at hz⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue O y, ?_⟩
  have e1 : q.eval y = 0 := by
    apply FaithfulSMul.algebraMap_injective O Qb
    rw [map_zero, ← eval₂_at_apply, ← eval_map]
    exact hz
  rw [← hq, eval_map, eval₂_at_apply, e1, map_zero]

lemma resZero (l : ℕ) (O : ValuationSubring Qb) (hv : O.valuation l < 1) : (l : ResidueField O) = 0 := by
  have e : ((l : O) : Qb) = l := by simp
  have h1 : (l : O) ∈ maximalIdeal O := by
    rw [ValuationSubring.valuation_lt_one_iff, e]
    exact hv
  have := (residue_eq_zero_iff (l : O)).2 h1
  simpa using this
end TotallyRealModularity.P.D
namespace TotallyRealModularity.P

theorem two : Two := D.two'

theorem der (f : Fac) (e : Exp) (t : Two) : Der := by
  intro l O hl h5 hv
  have : IsAlgClosed (ResidueField O) := D.resAlgClosed O
  have : Infinite (ResidueField O) := IsAlgClosed.instInfinite
  have : CharP (ResidueField O) l := (CharP.charP_iff_prime_eq_zero hl).2 (D.resZero l O hv)
  exact D.der_core _ l hl h5 (fun a₂ a₄ h => f l O a₂ a₄ hl h5 hv h) e t
end TotallyRealModularity.P
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve IsLocalRing
open EllipticTateModule (IsValuationRingOf IsIntegralUnitDiscriminant)
open scoped Classical
noncomputable section
namespace TotallyRealModularity.P.T

lemma unram_cyc' {p n : ℕ} (hn : 0 < n) (h : Nat.Coprime p n) : UnramIn p (cyc n) :=
  fun P hP hpP g hg => mem_Gal_cyc.2 fun z hz => by
    let y : Zb := ⟨z, IsIntegral.of_pow hn (hz ▸ isIntegral_one)⟩
    have hnP : (n : Zb) ∉ P := fun c => by
      obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := Zb) h
      exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ c)))
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) hnP (NumberField.RingOfIntegers.ext hz) hg)

section res
variable {l : ℕ} (O : ValuationSubring Qb)

lemma charP_res (hl : l.Prime) (hv : O.valuation l < 1) : CharP (ResidueField O) l :=
  (CharP.charP_iff_prime_eq_zero hl).2 (D.resZero l O hv)

lemma res_alg [Fact l.Prime] [Algebra (ZMod l) (ResidueField O)] :
    Algebra.IsAlgebraic (ZMod l) (ResidueField O) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨w, rfl⟩ := residue_surjective z
  obtain ⟨f, f0, hf⟩ : IsAlgebraic ℤ (w : Qb) := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic (w : Qb))
  have hc : (C f.content : ℤ[X]) ≠ 0 := C_ne_zero.2 (content_eq_zero_iff.not.2 f0)
  have hp : aeval (w : Qb) f.primPart = 0 := by
    have e := f.eq_C_content_mul_primPart
    rw [e, map_mul, aeval_C] at hf
    refine (mul_eq_zero.1 hf).resolve_left ?_
    simpa using content_eq_zero_iff.not.2 f0
  have hO : f.primPart.eval₂ (Int.castRingHom O) w = 0 := Subtype.ext (by
    have := hom_eval₂ f.primPart (Int.castRingHom O) O.subtype w
    rw [Subsingleton.elim (O.subtype.comp (Int.castRingHom O)) (algebraMap ℤ Qb)] at this
    exact this.trans hp)
  refine ⟨f.primPart.map (Int.castRingHom (ZMod l)), fun c => ?_, ?_⟩
  · have hd : (C (l : ℤ)) ∣ f.primPart := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      have := congrArg (coeff · i) c
      simp only [coeff_map, coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    have := Int.isUnit_iff_natAbs_eq.1 (f.isPrimitive_primPart (l : ℤ) hd)
    exact (Fact.out : l.Prime).one_lt.ne' (by simpa using this)
  · rw [aeval_def, eval₂_map, Subsingleton.elim ((algebraMap (ZMod l) _).comp (Int.castRingHom (ZMod l)))
      ((residue O).comp (Int.castRingHom O)), ← hom_eval₂, hO, map_zero]

lemma hom_res {O' : ValuationSubring Qb} (hl : l.Prime) (hv : O.valuation l < 1) (hv' : O'.valuation l < 1) :
    Nonempty (ResidueField O →+* ResidueField O') := by
  have := Fact.mk hl
  have := charP_res O hl hv
  have := charP_res O' hl hv'
  let _ := ZMod.algebra (ResidueField O) l
  let _ := ZMod.algebra (ResidueField O') l
  have := res_alg (l := l) O
  have := D.resAlgClosed O'
  exact ⟨(IsAlgClosed.lift : ResidueField O →ₐ[ZMod l] ResidueField O').toRingHom⟩

lemma pow_res (hl : l.Prime) (hv : O.valuation l < 1) (s : Finset (ResidueField O)) :
    ∃ f : ℕ, 0 < f ∧ ∀ z ∈ s, z ^ (l ^ f) = z := by
  have := Fact.mk hl
  have := charP_res O hl hv
  let _ := ZMod.algebra (ResidueField O) l
  have := res_alg (l := l) O
  let F := IntermediateField.adjoin (ZMod l) (s : Set (ResidueField O))
  have : FiniteDimensional (ZMod l) F := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  have : Finite F := Module.finite_of_finite (ZMod l)
  have := Fintype.ofFinite F
  have : CharP F l := charP_of_injective_algebraMap (algebraMap (ZMod l) F).injective l
  obtain ⟨n, -, hq⟩ := FiniteField.card F l
  refine ⟨n, n.pos, fun z hz => ?_⟩
  have := FiniteField.pow_card (⟨z, IntermediateField.subset_adjoin _ _ hz⟩ : F)
  rw [hq] at this
  exact congrArg Subtype.val this

lemma lift_root {n : ℕ} (hn : 0 < n) (z : ResidueField O) (hz : z ^ n = 1) :
    ∃ (w : O), residue O w = z ∧ (w : Qb) ^ n = 1 := by
  obtain ⟨w, rfl⟩ := residue_surjective z
  have := NeZero.of_pos hn
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  have e := congrArg (eval (w : Qb)) (X_pow_sub_one_eq_prod hn hξ)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at e
  have h1 : O.valuation ((w : Qb) ^ n - 1) < 1 := by
    have : residue O (w ^ n) = residue O 1 := by simpa using hz
    simpa using (S.res_eq O _ _).1 this
  rw [e, map_prod] at h1
  have hu : ∀ t : Qb, t ^ n = 1 → O.valuation t = 1 := fun t ht => by
    have : O.valuation t ^ n = 1 := by rw [← map_pow, ht, map_one]
    exact (pow_eq_one_iff.1 this).resolve_right hn.ne'
  by_contra hc
  refine absurd h1 (not_lt.2 (Finset.one_le_prod' fun t ht => ?_))
  have ht1 : t ^ n = 1 := by simpa [Polynomial.mem_nthRootsFinset hn] using ht
  by_contra hlt
  have tO : t ∈ O := O.mem_of_valuation_le_one _ (hu t ht1).le
  refine hc ⟨⟨t, tO⟩, ?_, ht1⟩
  exact ((S.res_eq O _ _).2 (by rw [← Valuation.map_neg, neg_sub]; exact not_le.1 hlt))

lemma unit_res (w : O) : O.valuation (w : Qb) = 1 ↔ residue O w ≠ 0 := by
  rw [Ne, S.residue_eq_zero_iff_valuation_lt_one₆]
  exact ⟨fun h => by simp [h], fun h => le_antisymm (O.valuation_le_one w) (not_lt.1 h)⟩
end res

section fam
variable {A B : Type} [CommRing A] [CommRing B]

lemma fam_coeff (f : A →+* B) (l n : ℕ) (a b x : A) :
    f ((fam l a b x).coeff n) = (fam l (f a) (f b) (f x)).coeff n := by
  have := S.ev_map (mapRingHom f) l (C a) (C b + X) (C x)
  simp only [coe_mapRingHom, Polynomial.map_add, map_C, map_X] at this
  rw [fam, fam, ← this, coeff_map]

lemma fam_zero (l : ℕ) (a b x : A) : (fam l a b x).coeff 0 = ((cv a b).preΨ' l).eval x := by
  have := S.ev_map (evalRingHom 0) l (C a) (C b + X) (C x)
  simp only [coe_evalRingHom, eval_add, eval_C, eval_X, add_zero] at this
  rw [fam, coeff_zero_eq_eval_zero]
  exact this
end fam

structure LocalDataResidues {K : Type} [Field K] (l : ℕ) (a m x y : K) : Prop where
  Δ : (cv 1 a).Δ ≠ 0
  m0 : m ≠ 0
  mu : m ^ (l - 1) = hs l (cv 1 a)
  hx : ((cv 1 a).preΨ' l).eval x = 0
  hy : y ^ 2 = x ^ 3 + 1 * x ^ 2 + a * x
  c : (fam l 1 a x).coeff 1 ≠ 0

lemma LocalDataResidues.map {K L : Type} [Field K] [Field L] {l : ℕ} {a m x y : K} (h : LocalDataResidues l a m x y) (f : K →+* L) :
    LocalDataResidues l (f a) (f m) (f x) (f y) := by
  have i := fun z => map_ne_zero (f := f) (a := z)
  refine ⟨?_, (i _).2 h.m0, ?_, ?_, ?_, ?_⟩
  · have := (i _).2 h.Δ
    rwa [S.Δ_map, map_one] at this
  · rw [← map_pow, h.mu, S.hs_map, map_one]
  · rw [← map_one f, ← S.ev_map, h.hx, map_zero]
  · have := congrArg f h.hy
    simpa only [map_add, map_mul, map_pow, map_one] using this
  · have := (i _).2 h.c
    rwa [fam_coeff, map_one f] at this

theorem ordinaryReductionData_and_valuation_coeff_one {l : ℕ} {O : ValuationSubring Qb} {ζ : Qb} (hl : l.Prime) (h5 : 5 ≤ l) (hv : O.valuation l < 1)
    (hz : IsPrimitiveRoot ζ l) (a m x y : O)
    (h : LocalDataResidues l (residue O a) (residue O m) (residue O x) (residue O y)) :
    OrdinaryReductionData l O ζ m x y (cv 1 a) ∧ O.valuation ((fam l 1 (a : Qb) x).coeff 1) = 1 := by
  have eh : hs l (cv (1 : Qb) a) = (hs l (cv 1 a) : O) := (S.hs_map O.subtype l 1 a).symm
  have ee : ((cv (1 : Qb) a).preΨ' l).eval (x : Qb) = (((cv 1 a).preΨ' l).eval x : O) :=
    (S.ev_map O.subtype l 1 a x).symm
  have eD : (cv (1 : Qb) a).Δ = ((cv 1 a).Δ : O) := (S.Δ_map O.subtype 1 a).symm
  have ef : (fam l 1 (a : Qb) x).coeff 1 = ((fam l 1 a x).coeff 1 : O) := (fam_coeff O.subtype l 1 1 a x).symm
  have ey : (y : Qb) ^ 2 - (x ^ 3 + (cv (1 : Qb) a).a₂ * x ^ 2 + (cv (1 : Qb) a).a₄ * x) =
      (y ^ 2 - (x ^ 3 + 1 * x ^ 2 + a * x) : O) := by simp [cv]
  have em : (m : Qb) ^ (l - 1) = (m ^ (l - 1) : O) := by simp
  have hle := fun w : O => O.valuation_le_one w
  refine ⟨⟨hl, h5, hv, hz, rfl, ⟨by simp [cv], by simp [cv], by simp [cv], hle a, by simp [cv], ?_⟩,
    ⟨(unit_res O m).2 h.m0, ?_⟩, ⟨hle x, ?_⟩, ⟨hle y, ?_⟩⟩, ?_⟩
  · rw [eD, unit_res, S.Δ_map, map_one]; exact h.Δ
  · rw [eh, em, ← S.res_eq, map_pow, S.hs_map, map_one]; exact h.mu
  · rw [ee, ← S.residue_eq_zero_iff_valuation_lt_one₆, S.ev_map, map_one]; exact h.hx
  · rw [ey, ← S.residue_eq_zero_iff_valuation_lt_one₆]
    simp only [map_sub, map_add, map_mul, map_pow, map_one]
    rw [h.hy, sub_self]
  · rw [ef, unit_res, fam_coeff, map_one (residue O)]; exact h.c

lemma lift_q {O : ValuationSubring Qb} {n : ℕ} (hn : 0 < n) (z : ResidueField O) (hz : z ^ (n + 1) = z) :
    ∃ w : O, (w : Qb) ∈ cyc n ∧ residue O w = z := by
  by_cases z0 : z = 0
  · exact ⟨0, by simp, by simp [z0]⟩
  · have : z ^ n = 1 := mul_right_cancel₀ z0 (by rw [← pow_succ, hz, one_mul])
    obtain ⟨w, a, b⟩ := lift_root O hn z this
    exact ⟨w, IntermediateField.subset_adjoin _ _ b, a⟩

theorem dat' (hd : Der) : Dat := by
  intro l hl h5
  by_cases hE : ∃ O : ValuationSubring Qb, O.valuation l < 1
  swap
  · exact ⟨cyc 1, fd_cyc one_pos, unram_cyc' one_pos (Nat.coprime_one_right l),
      fun P O ζ _ hP hc _ => absurd ⟨O, by simpa using (hc l).2.1 hP⟩ hE⟩
  obtain ⟨O₀, hv₀⟩ := hE
  obtain ⟨a, x, hΔ, hh, c0, c1⟩ := hd l O₀ hl h5 hv₀
  have := D.resAlgClosed O₀
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (hs l (cv 1 a)) (n := l - 1) (by omega)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + 1 * x ^ 2 + a * x) (n := 2) two_pos
  have D₀ : LocalDataResidues l a m x y := ⟨hΔ, fun c => hh (by rw [← hm, c, zero_pow (by omega)]), hm,
    by rw [← fam_zero]; exact c0, hy, c1⟩
  obtain ⟨f, f0, hq⟩ := pow_res O₀ hl hv₀ {a, m, x, y}
  obtain ⟨n, hn⟩ : ∃ n, l ^ f = n + 1 := ⟨l ^ f - 1, (Nat.sub_add_cancel (Nat.pow_pos hl.pos)).symm⟩
  have n0 : 0 < n := by
    have := Nat.le_self_pow f0.ne' l
    omega
  have hc : Nat.Coprime l n := (Nat.Prime.coprime_iff_not_dvd hl).2 fun c =>
    hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right c).1 (hn ▸ dvd_pow_self l f0.ne')))
  refine ⟨cyc n, fd_cyc n0, unram_cyc' n0 hc, fun P O ζ hP hlP hO hζ => ?_⟩
  have vO : O.valuation l < 1 := by simpa using (hO l).2.1 hlP
  obtain ⟨φ⟩ := hom_res O₀ hl hv₀ vO
  have lf : ∀ z ∈ ({a, m, x, y} : Finset _), ∃ w : O, (w : Qb) ∈ cyc n ∧ residue O w = φ z := fun z hz =>
    lift_q n0 _ (by rw [← hn, ← map_pow, hq z hz])
  obtain ⟨a', ia, ra⟩ := lf a (by simp)
  obtain ⟨m', im, rm⟩ := lf m (by simp)
  obtain ⟨x', ix, rx⟩ := lf x (by simp)
  obtain ⟨y', iy, ry⟩ := lf y (by simp)
  exact ⟨a', ia, m', im, x', ix, y', iy, ordinaryReductionData_and_valuation_coeff_one hl h5 vO hζ a' m' x' y' (by
    rw [ra, rm, rx, ry]; exact D₀.map φ)⟩
end TotallyRealModularity.P.T
end
end
section
namespace TotallyRealModularity.P

theorem dat (x : Der) (u : Unr) : Dat := T.dat' x

end TotallyRealModularity.P
end
