import Gln.ForMathlib.Complements

open NumberField Polynomial

namespace Science.Nagell

private theorem bijective_restrict {O F : Type*} [CommRing O] [Field F] (S : Subalgebra ℤ O) (N : ℤ)
    (hN : ∀ x, (N : O) * x ∈ S) (hF : (N : F) ≠ 0) :
    Function.Bijective fun φ : O →ₐ[ℤ] F => φ.comp S.val := by
  constructor
  · intro φ ψ h
    ext x
    have := DFunLike.congr_fun h ⟨_, hN x⟩
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, map_mul, map_intCast] at this
    exact mul_left_cancel₀ hF this
  · intro ρ
    have key : ∀ (x : O) (s : S), (s : O) = x → ρ ⟨_, hN x⟩ = N * ρ s := by
      rintro _ s rfl
      rw [← map_intCast ρ, ← map_mul]
      congr 1
    let φ : O →+* F :=
      { toFun := fun x => ρ ⟨_, hN x⟩ / N
        map_one' := by rw [key 1 1 rfl]; simp [hF]
        map_zero' := by rw [key 0 0 rfl]; simp
        map_add' := fun x y => by
          rw [← add_div, ← map_add]
          congr 2
          exact Subtype.ext (mul_add _ _ _)
        map_mul' := fun x y => by
          have h1 : ρ ⟨_, hN x⟩ * ρ ⟨_, hN y⟩ = N * ρ ⟨_, hN (x * y)⟩ := by
            rw [← map_intCast ρ, ← map_mul, ← map_mul]
            congr 1
            apply Subtype.ext
            simp only [MulMemClass.coe_mul, SubringClass.coe_intCast]
            ring
          rw [div_mul_div_comm, h1]
          field_simp }
    refine ⟨φ.toIntAlgHom, ?_⟩
    ext s
    change ρ ⟨_, hN s⟩ / N = ρ s
    rw [key s s rfl]
    field_simp

private theorem card_hom_eq_card_prime (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (𝓞 K →ₐ[ℤ] ZMod p) = Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ Ideal.absNorm P = p} := by
  have hs : ∀ φ : 𝓞 K →ₐ[ℤ] ZMod p, Function.Surjective φ := fun φ =>
    ZMod.ringHom_surjective φ.toRingHom
  refine Nat.card_congr (Equiv.ofBijective (fun φ => ⟨RingHom.ker φ, RingHom.ker_isPrime _, ?_⟩) ⟨?_, ?_⟩)
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_congr (Ideal.quotientKerAlgEquivOfSurjective (hs φ)).toEquiv, Nat.card_zmod]
  · intro φ ψ h
    have h' : RingHom.ker φ = RingHom.ker ψ := congrArg Subtype.val h
    ext x
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (φ x)
    have : x - n ∈ RingHom.ker φ := by simp [RingHom.mem_ker, hn]
    rw [h', RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero] at this
    rw [this, hn]
  · rintro ⟨P, hP, hn⟩
    have hc : Nat.card (𝓞 K ⧸ P) = p := by rw [← hn, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (hc ▸ hp.out.ne_zero)
    let _ := Fintype.ofFinite (𝓞 K ⧸ P)
    let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp.out (by rw [← hc, Nat.card_eq_fintype_card])
    refine ⟨(e.symm.toRingHom.comp (Ideal.Quotient.mk P)).toIntAlgHom, Subtype.ext ?_⟩
    ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

private theorem exists_mul_mem_adjoin {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (h : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ x : 𝓞 K, (N : 𝓞 K) * x ∈ Algebra.adjoin ℤ {θ} := by
  classical
  have h1 : ∀ x : 𝓞 K, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Algebra.adjoin ℤ {θ} := by
    intro x
    obtain ⟨t, ht⟩ := multiple_mem_adjoin_of_mem_localization_adjoin (nonZeroDivisors ℤ) ℚ
      {(θ : K)} (x : K) (h ▸ Algebra.mem_top)
    refine ⟨t, nonZeroDivisors.coe_ne_zero t, ?_⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ht ⊢
    obtain ⟨q, hq⟩ := ht
    refine ⟨q, RingOfIntegers.ext ?_⟩
    have : aeval (algebraMap (𝓞 K) K θ) q = algebraMap (𝓞 K) K (aeval θ q) :=
      aeval_algebraMap_apply K θ q
    change algebraMap (𝓞 K) K (aeval θ q) = algebraMap (𝓞 K) K ((t : ℤ) • x)
    rw [← this, map_zsmul]
    exact hq
  choose n hn0 hn using h1
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)
  refine ⟨∏ y ∈ s, n y, Finset.prod_ne_zero_iff.2 fun y _ => hn0 y, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ (s : Set (𝓞 K)) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rw [← Finset.mul_prod_erase s n hy, mul_comm (n y), Int.cast_mul, mul_assoc]
    refine Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
    simpa using hn y
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hx _

theorem exists_field_card_roots_eq (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (N : ℕ), N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      Nat.card {y : ZMod p // aeval y f = 0} = Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ Ideal.absNorm P = p} := by
  have hf0 : f ≠ 0 := hf.ne_zero
  have hprim : f.IsPrimitive := hf.isPrimitive (by omega)
  have hirr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hf
  have : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  let K := AdjoinRoot (f.map (algebraMap ℤ ℚ))
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis hirr.ne_zero
  have : FiniteDimensional ℚ K := pb.finite
  have : CharZero K := algebraRat.charZero K
  have : NumberField K := {}
  let α : K := AdjoinRoot.root _
  have hα : f.eval₂ (algebraMap ℤ K) α = 0 := by
    have := AdjoinRoot.eval₂_root (f.map (algebraMap ℤ ℚ))
    rw [eval₂_map] at this
    rwa [RingHom.ext_int ((AdjoinRoot.of (map (algebraMap ℤ ℚ) f)).comp (algebraMap ℤ ℚ)) (algebraMap ℤ K)] at this
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
  have hg : aeval ((f.leadingCoeff : K) * α) (integralNormalization f) = 0 := by
    have := integralNormalization_eval₂_leadingCoeff_mul hd (algebraMap ℤ K) α
    rw [hα, mul_zero] at this
    simpa [aeval_def] using this
  have hint : IsIntegral ℤ ((f.leadingCoeff : K) * α) := ⟨_, monic_integralNormalization hf0, hg⟩
  let θ : 𝓞 K := ⟨_, hint⟩
  have hadj : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    have h1 : Algebra.adjoin ℚ {α} = ⊤ := pb.adjoin_gen_eq_top
    rw [eq_top_iff, ← h1, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have : α = ((f.leadingCoeff : ℚ)⁻¹) • (θ : K) := by
      change α = _ • ((f.leadingCoeff : K) * α)
      have : (f.leadingCoeff : K) ≠ 0 := by exact_mod_cast ha
      rw [Algebra.smul_def]
      simp only [eq_ratCast, Rat.cast_inv, Rat.cast_intCast]
      rw [inv_mul_cancel_left₀ this]
    rw [this]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
  have hmin : minpoly ℤ θ = integralNormalization f := by
    have e1 : minpoly ℤ θ = minpoly ℤ (θ : K) :=
      (minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 K) K) θ).symm
    rw [e1]
    symm
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_integralNormalization hf0)
      (minpoly.isIntegrallyClosed_dvd hint hg) ?_
    have e2 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    have e3 : (minpoly ℚ (θ : K)).natDegree = Module.finrank ℚ K := by
      rw [← Field.primitive_element_iff_minpoly_natDegree_eq]
      rw [← IntermediateField.toSubalgebra_inj,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _), hadj]
      rfl
    have e4 : Module.finrank ℚ K = f.natDegree := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
    have e5 : (minpoly ℚ (θ : K)).natDegree = (minpoly ℤ (θ : K)).natDegree := by
      change (minpoly ℚ ((f.leadingCoeff : K) * α)).natDegree = _
      rw [e2, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
      rfl
    rw [natDegree_integralNormalization]
    change _ ≤ (minpoly ℤ (θ : K)).natDegree
    omega
  obtain ⟨N, hN0, hN⟩ := exists_mul_mem_adjoin θ hadj
  refine ⟨K, inferInstance, inferInstance, (N * f.leadingCoeff).natAbs,
    Int.natAbs_ne_zero.2 (mul_ne_zero hN0 ha), fun p hp hpN => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hne : ((N * f.leadingCoeff : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => hpN (Int.natCast_dvd.1 h)
  rw [Int.cast_mul, mul_ne_zero_iff] at hne
  rw [← card_hom_eq_card_prime,
    Nat.card_congr (Equiv.ofBijective _ (bijective_restrict _ N hN hne.1)),
    Nat.card_congr (Algebra.adjoin.powerBasis' θ.isIntegral).liftEquiv,
    ← Algebra.adjoin.powerBasis'_minpoly_gen θ.isIntegral, hmin]
  refine Nat.card_congr ((Equiv.mulLeft₀ (f.leadingCoeff : ZMod p) hne.2).subtypeEquiv fun y => ?_)
  have := integralNormalization_eval₂_leadingCoeff_mul hd (algebraMap ℤ (ZMod p)) y
  simp only [algebraMap_int_eq, eq_intCast] at this
  simp only [Equiv.mulLeft₀_apply, aeval_def, algebraMap_int_eq, this, mul_eq_zero, pow_eq_zero_iff', hne.2,
    false_and, false_or]

end Science.Nagell
