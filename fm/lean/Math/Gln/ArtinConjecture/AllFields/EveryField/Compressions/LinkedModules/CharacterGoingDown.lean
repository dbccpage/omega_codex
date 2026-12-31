import Mathlib
namespace ArtinAllFields.EF.Rat

open Polynomial in
theorem char_eq_zero {R B k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Ring B] [Algebra R B] [Module.Finite R B]
    [Module.IsTorsionFree R B] [Field k] (θ : B →+* k) (𝔰 : Ideal R) [𝔰.IsPrime] (le : 𝔰 ≤ RingHom.ker (θ.comp (algebraMap R B)))
    {g : B} {u : R} (hu : u ∉ 𝔰) (h : u • g ∈ 𝔰 • (⊤ : Submodule R B)) : θ g = 0 := by
  let K := FractionRing R
  have int : IsIntegral R g := .of_finite R g
  obtain ⟨P, mo, -, co, ev⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R (Algebra.lmul R B (u • g)) 𝔰 <| by
    rintro _ ⟨b, rfl⟩
    exact Submodule.smul_top_le_comap_smul_top 𝔰 (LinearMap.mulRight R b) h
  rw [aeval_algHom_apply, map_eq_zero_iff _ Algebra.lmul_injective] at ev
  have := θ.domain_nontrivial
  let φ : R[X] →+* B := (aeval g).toRingHom
  have := RingHom.ker_isPrime (θ.comp φ)
  obtain ⟨𝔭, mi, l⟩ := Ideal.exists_minimalPrimes_le (I := RingHom.ker φ) (J := RingHom.ker (θ.comp φ)) fun a (e : φ a = 0) => by simp [e]
  have := mi.1.1
  have : FaithfulSMul R (R[X] ⧸ 𝔭) := (faithfulSMul_iff_algebraMap_injective ..).2 <| (injective_iff_map_eq_zero _).2 fun a e => by
    obtain ⟨y, n, z⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes mi (x := C a) (Ideal.Quotient.eq_zero_iff_mem.1 e)
    exact (smul_eq_zero.1 (show a • φ y = 0 by simpa [φ, Algebra.smul_def] using z)).resolve_right n
  let x := Ideal.Quotient.mkₐ R 𝔭 X
  have mem (Q : R[X]) : aeval x Q = 0 ↔ Q ∈ 𝔭 := by rw [aeval_algHom_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  have ix : IsIntegral R x := int.imp fun Q m => ⟨m.1, (mem Q).2 (mi.1.2 m.2)⟩
  have dv := Polynomial.map_dvd (Ideal.Quotient.mk 𝔰) <| minpoly.isIntegrallyClosed_dvd ix <| (mem (P.comp (C u * X))).2 <| mi.1.2 <| by
    simpa [φ, aeval_comp, Algebra.smul_def] using ev
  have eP : P.map (Ideal.Quotient.mk 𝔰) = X ^ P.natDegree :=
    IsDistinguishedAt.map_eq_X_pow ⟨⟨fun {i} lt => Ideal.pow_le_self (by omega) (co i)⟩, mo⟩
  rw [map_comp, eP, X_pow_comp, Polynomial.map_mul, map_C, map_X, mul_pow, ← C_pow, ← modByMonic_eq_zero_iff_dvd ((minpoly.monic ix).map _),
    C_mul', smul_modByMonic, smul_eq_zero, modByMonic_eq_zero_iff_dvd ((minpoly.monic ix).map _)] at dv
  have := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Ideal.Quotient.lift 𝔰 (θ.comp (algebraMap R B)) fun _ m => le m) (θ g)
    (dv.resolve_left (pow_ne_zero _ (mt Ideal.Quotient.eq_zero_iff_mem.1 hu))) <| by
      rw [eval₂_map]; exact (hom_eval₂ _ (algebraMap R B) θ g).symm.trans (l ((mem _).1 (minpoly.aeval R x)))
  exact eq_zero_of_pow_eq_zero (by rwa [eval₂_X_pow] at this)

open PowerSeries in
theorem dvd_of_rigid {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] (tw : A →+* A⟦X⟧)
    (h0 : ∀ a, coeff 0 (tw a) = a) {F L Z : A} (ne : F ≠ 0) (d : L ∣ F) (c : ∀ h, Prime h → ∃ i, ¬ h ∣ coeff i (tw L))
    (r : tw Z * C F = C Z * tw F) : L ∣ Z := by
  obtain ⟨l, z, e, co, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors L (ne_zero_of_dvd_ne_zero ne d) Z
  have n0 := ne_zero_of_dvd_ne_zero ne d
  refine mul_dvd_mul_left _ (IsUnit.dvd (by_contra fun nu => ?_))
  obtain ⟨h, ir, hl⟩ := WfDvdMonoid.exists_irreducible_factor nu (right_ne_zero_of_mul n0)
  have := (Ideal.span_singleton_prime ir.ne_zero).2 ir.prime
  let I := RingHom.ker ((map (Ideal.Quotient.mk (.span {h}))).comp tw)
  have mem a : a ∈ I ↔ ∀ i, h ∣ coeff i (tw a) := by
    simp [I, PowerSeries.ext_iff, Ideal.Quotient.eq_zero_iff_dvd]
  have hF : F ∈ I := (mem _).2 fun i => hl.trans <| co.dvd_of_dvd_mul_left <| by
    have := congrArg (coeff i) r
    rw [coeff_mul_C, coeff_C_mul, mul_assoc] at this
    exact (mul_dvd_mul_iff_left (left_ne_zero_of_mul n0)).1 (this ▸ d.mul_left _)
  obtain ⟨q, hq, pq⟩ := (RingHom.ker_isPrime _ : I.IsPrime).exists_mem_prime_of_ne_bot (I.ne_bot_iff.2 ⟨F, hF, ne⟩)
  obtain ⟨i, hi⟩ := c h ir.prime
  exact hi ((mem _).1 (I.mem_of_dvd (((ir.dvd_symm pq.irreducible (h0 q ▸ (mem q).1 hq 0)).trans hl).mul_left e) hq) i)

end ArtinAllFields.EF.Rat
