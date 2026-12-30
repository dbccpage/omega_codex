import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Finiteness.Part03

namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
theorem a3_one {M : Type} [AddCommGroup M] {q N : ℕ} [Fact q.Prime] (nd : ¬ q ∣ N) (o : Module.End ℤ M) (z : aeval o (cyclotomic N ℤ) = 0)
    (h : ∀ ζ : AlgebraicClosure (ZMod q), IsPrimitiveRoot ζ N → ∃ c : M, q • c = 0 ∧ ∀ f : ℤ[X], aeval o f c = 0 → aeval ζ (f3_r q f) = 0) : ∃ c, HasCyclotomicAnnihilator q N o c := by
  classical
  have N0 : 0 < N := Nat.pos_of_ne_zero fun h => nd (h ▸ dvd_zero q)
  have ec : f3_r q (cyclotomic N ℤ) = cyclotomic N (ZMod q) := map_cyclotomic _ _
  have kl {f : ℤ[X]} {c : M} (qc : q • c = 0) (d : cyclotomic N (ZMod q) ∣ f3_r q f) : aeval o f c = 0 := by
    obtain ⟨w, e⟩ := d
    obtain ⟨w, rfl⟩ := polynomial_reduction_mod_surjective w
    simpa [z] using f3_z o (f := f - cyclotomic N ℤ * w) qc (by rw [map_sub, map_mul, ec, e, sub_self])
  have key (S : Finset (AlgebraicClosure (ZMod q))) (hS : ∀ ζ ∈ S, IsPrimitiveRoot ζ N) : ∃ c : M, q • c = 0 ∧ ∀ f : ℤ[X], aeval o f c = 0 → ∀ ζ ∈ S, aeval ζ (f3_r q f) = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, smul_zero _, by simp⟩
    | insert ζ S _ ih =>
      obtain ⟨c, qc, hc⟩ := ih fun s h => hS s (Finset.mem_insert_of_mem h)
      have hζ := hS ζ (Finset.mem_insert_self _ _)
      obtain ⟨d, qd, hd⟩ := h ζ hζ
      obtain ⟨ν, e⟩ := minpoly.dvd _ ζ (aeval_primitiveRoot_eq_zero_of_cyclotomic_dvd N0 dvd_rfl hζ)
      obtain ⟨ν, rfl⟩ := polynomial_reduction_mod_surjective ν
      obtain ⟨μ, m⟩ := polynomial_reduction_mod_surjective (minpoly (ZMod q) ζ)
      have s := (f3_sep nd).of_dvd (_root_.map_dvd _ (cyclotomic.dvd_X_pow_sub_one N ℤ))
      rw [ec, e] at s
      have nz (x : AlgebraicClosure (ZMod q)) := aeval_ne_zero_of_isCoprime s.isCoprime x
      have k {x : M} (qx : q • x = 0) (g) : aeval o (g * (μ * ν)) x = 0 := kl qx (by rw [map_mul, map_mul, m, ← e]; exact dvd_mul_left _ _)
      refine ⟨aeval o μ c + aeval o ν d, by simp [← map_nsmul, qc, qd], fun g hg => ?_⟩
      have g0 : aeval ζ (f3_r q g) = 0 := by
        have a := congrArg (aeval o ν) hg
        rw [map_zero, map_add, map_add, ← f3_mul, ← f3_mul, ← f3_mul, ← f3_mul, show ν * g * μ = g * (μ * ν) by ring, k qc, zero_add] at a
        simpa [-coe_mapRingHom, (nz ζ).resolve_left (by simp)] using hd _ a
      refine Finset.forall_mem_insert .. |>.2 ⟨g0, fun s hs => ?_⟩
      have a := congrArg (aeval o μ) hg
      rw [map_zero, map_add, map_add, ← f3_mul, ← f3_mul, ← f3_mul, ← f3_mul, show μ * g * ν = g * (μ * ν) by ring, k qd, add_zero] at a
      by_contra ne
      have := hc _ a s hs
      simp only [map_mul, mul_eq_zero, ne, or_false, or_self, m] at this
      exact ne (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd _ ζ g0) this)
  obtain ⟨c, qc, hc⟩ := key (primitiveRoots N _) fun ζ => (mem_primitiveRoots N0).1
  exact ⟨c, fun f => ⟨fun h => cyclotomic_dvd_of_aeval_primitiveRoot_eq_zero nd fun ζ hζ => hc f h ζ ((mem_primitiveRoots N0).2 hζ), kl qc⟩⟩
theorem exists_common_root_mod_of_aeval_apply_eq_zero {M : Type} [AddCommGroup M] {q : ℕ} [Fact q.Prime] (o : Module.End ℤ M) {c : M} (c0 : c ≠ 0) (qc : q • c = 0) :
    ∃ ζ : AlgebraicClosure (ZMod q), ∀ f : ℤ[X], aeval o f c = 0 → aeval ζ (f3_r q f) = 0 := by
  let I : Ideal ℤ[X] := ⟨⟨⟨{f | aeval o f c = 0}, fun {a b} h k => by simp_all⟩, by simp⟩, fun a b h => (f3_mul o a b c).trans (by rw [show aeval o b c = 0 from h, map_zero])⟩
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (I.map (f3_r q))).principal
  have nu : g.degree ≠ 0 := fun h => by
    obtain ⟨f, hf, e⟩ := (Ideal.mem_map_iff_of_surjective _ polynomial_reduction_mod_surjective).1 (hg ▸ Ideal.mem_span_singleton.2 (isUnit_iff_degree_eq_zero.2 h).dvd : 1 ∈ I.map (f3_r q))
    have := f3_z o (f := 1 - f) qc (by rw [map_sub, e, map_one, sub_self])
    exact c0 (by simpa [show aeval o f c = 0 from hf] using this)
  obtain ⟨ζ, h⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod q)) g nu
  exact ⟨ζ, fun f hf => aeval_eq_zero_of_dvd_aeval_eq_zero (Ideal.mem_span_singleton.1 (hg.le (Ideal.mem_map_of_mem _ hf))) h⟩
variable {p : ℕ} [Fact p.Prime]
theorem a3_ext {F G : Module.End ℤ (DivisorClassGroup₂ p)} (h : ∀ x : QuadraticArtinSchreierPoint p, F (Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) = G (Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ)) : F = G := by
  ext c
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add a b u v => simp only [map_add, u, v]
  | single x n => rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul]; exact congrArg _ (h x)
noncomputable def a3_p (a : PrimeFieldAlgClosure p) (h : (a ^ 2) ^ (p - 1) = 1) (j : ℕ) (x : QuadraticArtinSchreierPoint p) : QuadraticArtinSchreierPoint p := ⟨(a * x.1.1, a ^ 2 * x.1.2 + j), by
  have e : (a ^ 2) ^ p = a ^ 2 := by rw [← pow_sub_one_mul (Fact.out : p.Prime).ne_zero, h, one_mul]
  have : (j : PrimeFieldAlgClosure p) ^ p = j := map_natCast (frobenius (PrimeFieldAlgClosure p) p) j
  show _ = _
  rw [add_pow_char, mul_pow, mul_pow, e, this, ← x.2]; ring⟩
theorem a3_of (a0 : A0) (a2 : A2) : A3 := by
  classical
  intro p _ p2 q hq qp τ mv
  have := Fact.mk hq
  have hp : p.Prime := Fact.out
  let t := a3_p (p := p) 1 (by simp)
  have tk (k : ℕ) x : (τ ^ k) (Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) = (Finsupp.single (t k x) 1 : QuadraticArtinSchreierPoint p →₀ ℤ) := by
    induction k with
    | zero => exact congrArg (fun y => ((Finsupp.single y 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p)) (Subtype.ext (by simp [t, a3_p]))
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; exact mv _ _ (by simp [t, a3_p, add_assoc])
  have z : aeval τ (cyclotomic p ℤ) = 0 := a3_ext fun x => by
    have mo : (X ^ p - X - C (X ^ 2) : (PrimeFieldAlgClosure p)[X][X]).Monic ∧ (X ^ p - X - C (X ^ 2) : (PrimeFieldAlgClosure p)[X][X]).natDegree = p := by
      have l : (X + C (X ^ 2) : (PrimeFieldAlgClosure p)[X][X]).natDegree < p := by rw [natDegree_X_add_C]; exact hp.one_lt
      rw [sub_sub]; exact ⟨monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.2 l)), by rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using l), natDegree_X_pow]⟩
    have nm : Algebra.norm (PrimeFieldAlgClosure p)[X] (AdjoinRoot.mk _ (C (X - C x.1.1)) : Rb p) = (X - C x.1.1) ^ p := by
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' mo.1).basis]; simp [-map_pow, mo.2]
    have := (a0 p p2).2 (AdjoinRoot.mk _ (C (X - C x.1.1))) (∑ k ∈ Finset.range p, Finsupp.single (t k x) 1)
      (AdjoinRoot.mk_ne_zero_of_natDegree_lt mo.1 (C_ne_zero.2 (X_sub_C_ne_zero _)) (by rw [natDegree_C, mo.2]; exact hp.pos)) (Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.2 zero_le_one) (fun y => by
        rw [mE, Finsupp.prod_single_index (by simp), Finsupp.finsetSum_apply]
        by_cases h : ∃ k ∈ Finset.range p, t k x = y
        · obtain ⟨k, hk, rfl⟩ := h
          rw [Finset.sum_eq_single_of_mem k hk fun i hi ne => Finsupp.single_eq_of_ne' fun e => ne
            (CharP.natCast_injOn_Iio (PrimeFieldAlgClosure p) p (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) (add_left_cancel (congrArg (·.1.2) e)))]
          simp only [Finsupp.single_eq_same, Int.toNat_one, pow_one]
          exact Ideal.subset_span (Or.inl (by simp only [t, a3_p, one_mul]))
        · rw [Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne' fun e => h ⟨i, hi, e⟩]; simp) (by rw [nm]; simp [natDegree_pow])
    rw [cyclotomic_prime, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun k _ => by rw [map_pow, aeval_X, tk]]
    exact (map_sum (QuotientAddGroup.mk' (PrincipalDivisors₃ p)) _ _).symm.trans ((QuotientAddGroup.eq_zero_iff _).2 this)
  refine ⟨a3_ext fun x => (tk p x).trans (congrArg (fun y => ((Finsupp.single y 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p)) (Subtype.ext (by simp [t, a3_p]))), ?_⟩
  have nd : ¬ q ∣ p := fun h => qp ((Nat.prime_dvd_prime_iff_eq hq hp).1 h)
  obtain ⟨c, c0, qc⟩ := a2 p p2 q hq qp
  obtain ⟨ζ, hζ⟩ := exists_common_root_mod_of_aeval_apply_eq_zero τ c0 qc
  have : NeZero (p : AlgebraicClosure (ZMod q)) := ⟨mt (CharP.cast_eq_zero_iff _ q p).1 nd⟩
  have pr : IsPrimitiveRoot ζ p := isRoot_cyclotomic_iff.1 (by
    have := hζ _ (by rw [z]; rfl)
    rwa [coe_mapRingHom, map_cyclotomic, ← eval_map_algebraMap, map_cyclotomic] at this)
  refine a3_one nd τ z fun ξ hξ => ?_
  obtain ⟨s, -, co, rfl⟩ := (pr.isPrimitiveRoot_iff).1 hξ
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (s : PrimeFieldAlgClosure p) two_pos
  have s0 : (s : PrimeFieldAlgClosure p) ≠ 0 := mt (CharP.cast_eq_zero_iff _ p s).1 (hp.coprime_iff_not_dvd.1 co.symm)
  have h1 : (a ^ 2) ^ (p - 1) = 1 := mul_right_cancel₀ s0 (by rw [ha, pow_sub_one_mul hp.ne_zero, one_mul]; exact map_natCast (frobenius (PrimeFieldAlgClosure p) p) s)
  have h2 : (a⁻¹ ^ 2) ^ (p - 1) = 1 := by rw [inv_pow, inv_pow, h1, inv_one]
  have an : a ≠ 0 := fun h => s0 (by simp [← ha, h])
  obtain ⟨F, hF, -⟩ := (a0 p p2).1 a 0 0 h1
  obtain ⟨G, hG, -⟩ := (a0 p p2).1 a⁻¹ 0 0 h2
  have e1 : F * G = 1 := a3_ext fun x => by
    rw [Module.End.mul_apply, hG x (a3_p _ h2 0 x) (by simp [a3_p])]; exact hF _ x (by simp [a3_p, an])
  have e2 : F * τ = τ ^ s * F := a3_ext fun x => by
    rw [Module.End.mul_apply, Module.End.mul_apply, mv x (t 1 x) (by simp [t, a3_p]), hF x (a3_p _ h1 0 x) (by simp [a3_p]), tk]
    exact hF _ _ (by simp [t, a3_p, mul_add, ha])
  have e3 (f : ℤ[X]) : F * aeval τ f = aeval (τ ^ s) f * F := by
    induction f using Polynomial.induction_on' with
    | add f g u v => rw [map_add, map_add, mul_add, add_mul, u, v]
    | monomial k b => rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right e2 k).eq]
  refine ⟨G c, by rw [← map_nsmul, qc, map_zero], fun f hf => ?_⟩
  have := hζ (expand ℤ s f) (by
    have e := congrArg (· (G c)) (e3 f)
    simp only [Module.End.mul_apply, hf, map_zero] at e
    rw [expand_aeval, e, ← Module.End.mul_apply F, e1]; rfl)
  rwa [coe_mapRingHom, map_expand, expand_aeval] at this
end ProPGrothendieck.CurvesOverTowers
