import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.CommonPrime
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.DoubleCosets

namespace CellEstimates.HeckeCongruences

section
variable {O : Type} [CommRing O] [IsDedekindDomain O] [Algebra.IsIntegral ℤ O] [Algebra O ℂ]
  {𝕋 : Type} [CommRing 𝕋] [Algebra O 𝕋]

lemma link (hint : (Int.castRingHom 𝕋).IsIntegral) (φ φ' : 𝕋 →ₐ[O] ℂ) (m : Ideal 𝕋)
    [m.IsMaximal] (h : RingHom.ker φ ≤ m) (h' : RingHom.ker φ' ≤ m) :
    ∃ σ σ' : ℂ ≃ₐ[O] ℂ, Congr ((σ : ℂ →ₐ[O] ℂ).comp φ) ((σ' : ℂ →ₐ[O] ℂ).comp φ') := by
  haveI : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective _ _).mpr (inj_of_int _)
  have q : ∀ φ : 𝕋 →ₐ[O] ℂ, (Int.castRingHom (𝕋 ⧸ RingHom.ker φ)).IsIntegral := fun φ x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact int_map _ (hint y)
  have tf : ∀ φ : 𝕋 →ₐ[O] ℂ, Module.IsTorsionFree O (𝕋 ⧸ RingHom.ker φ) := fun φ =>
    Function.Injective.moduleIsTorsionFree (Ideal.kerLiftAlg φ) (Ideal.kerLiftAlg_injective φ)
      (map_smul _)
  haveI := tf φ
  haveI := tf φ'
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  haveI : (RingHom.ker φ').IsPrime := RingHom.ker_isPrime _
  letI := Ideal.Quotient.field m
  obtain ⟨χ, χ', l, hl, H⟩ := glue (k := 𝕋 ⧸ m) (q φ) (q φ') (Ideal.Quotient.factorₐ O h)
    (Ideal.Quotient.factorₐ O h')
  obtain ⟨σ, hσ⟩ := exists_aut_alg (q φ) (Ideal.kerLiftAlg φ) χ
  obtain ⟨σ', hσ'⟩ := exists_aut_alg (q φ') (Ideal.kerLiftAlg φ') χ'
  refine ⟨σ, σ', l, hl, fun t => ?_⟩
  obtain ⟨z, hz, e⟩ := H (Ideal.Quotient.mk _ t) (Ideal.Quotient.mk _ t) rfl
  exact ⟨z, hz, by rw [e, ← hσ, ← hσ']; rfl⟩

lemma allOrNone [Module.Finite O 𝕋] (hint : (Int.castRingHom 𝕋).IsIntegral)
    (htf : ∀ n : ℤ, n ≠ 0 → (n : 𝕋) ∈ nonZeroDivisors 𝕋)
    (hid : ∀ e : 𝕋, e * e = e → e = 0 ∨ e = 1) : AllOrNone O 𝕋 := by
  intro P hσ hc
  classical
  letI := Fintype.ofFinite (𝕋 →ₐ[O] ℂ)
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨φ₀, h₀⟩, φ₁, h₁⟩ := hcon
  let I : Ideal 𝕋 := (Finset.univ.filter P).inf fun φ => RingHom.ker φ
  let J : Ideal 𝕋 := (Finset.univ.filter fun φ => ¬ P φ).inf fun φ => RingHom.ker φ
  have hI : ∀ x ∈ I, ∀ φ, P φ → φ x = 0 := fun x hx φ h =>
    (Finset.inf_le (f := fun φ : 𝕋 →ₐ[O] ℂ => RingHom.ker φ) (by simpa using h) : I ≤ _) hx
  have hJ : ∀ x ∈ J, ∀ φ, ¬ P φ → φ x = 0 := fun x hx φ h =>
    (Finset.inf_le (f := fun φ : 𝕋 →ₐ[O] ℂ => RingHom.ker φ) (by simpa using h) : J ≤ _) hx
  have htop : I ⊔ J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨φ', hφ', k'⟩ := (hm.isPrime.inf_le').mp (le_sup_left.trans hle)
    obtain ⟨φ, hφ, k⟩ := (hm.isPrime.inf_le').mp (le_sup_right.trans hle)
    obtain ⟨σ, σ', hcong⟩ := link hint φ φ' m k k'
    have h1 := hσ σ.symm _ (hc _ _ hcong (hσ σ' _ (by simpa using hφ')))
    have h2 : (σ.symm : ℂ →ₐ[O] ℂ).comp ((σ : ℂ →ₐ[O] ℂ).comp φ) = φ := by ext; simp
    rw [h2] at h1
    exact (by simpa using hφ : ¬ P φ) h1
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : 𝕋)))
  have hnil : IsNilpotent (i * j) := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    haveI : p.IsPrime := hp
    obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := p) bot_le
    obtain ⟨χ, hχ⟩ := min_prime_lift (O := O) hint htf hq
    refine hle ((hχ _).mp ?_)
    rw [map_mul]
    by_cases h : P χ
    · rw [hI i hi χ h, zero_mul]
    · rw [hJ j hj χ h, mul_zero]
  obtain ⟨n, hn⟩ := hnil
  have hcop : IsCoprime i j := ⟨1, 1, by simpa using hij⟩
  obtain ⟨a, b, hab⟩ := hcop.pow (m := n + 1) (n := n + 1)
  have hz : i ^ (n + 1) * j ^ (n + 1) = 0 := by rw [← mul_pow, pow_succ, hn, zero_mul]
  rcases hid (a * i ^ (n + 1)) (by linear_combination (a * i ^ (n + 1)) * hab - a * b * hz)
    with h | h
  · rw [h, zero_add] at hab
    have := congrArg φ₀ hab
    simp [hJ j hj φ₀ h₀] at this
  · have := congrArg φ₁ h
    simp [hI i hi φ₁ h₁] at this

end

theorem cor64Alg : MinimalPrimesChainConnected := by
  intro N hN ζ hζ 𝕋 _ _ _ _ hid
  haveI := cyc_dedekind hN hζ
  haveI := cyc_finite hN hζ.pow_eq_one
  haveI : Module.Finite (cyc ζ) 𝕋 := Module.Finite.of_restrictScalars_finite ℤ _ _
  refine allOrNone (fun x => Algebra.IsIntegral.isIntegral (R := ℤ) x) (fun n hn => ?_) hid
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  rw [← zsmul_eq_mul] at hx
  exact (smul_eq_zero.mp hx).resolve_left hn

lemma cor64Sub {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {M : Type} [AddCommGroup M]
    [Module (cyc ζ) M] [Module.Free (cyc ζ) M] [Module.Finite (cyc ζ) M]
    (S : Set (Module.End (cyc ζ) M)) (hS : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (hid : ∀ e ∈ Algebra.adjoin (cyc ζ) S, e * e = e → e = 0 ∨ e = 1) :
    AllOrNone (cyc ζ) (Algebra.adjoin (cyc ζ) S) := by
  haveI := cyc_dedekind hN hζ
  haveI := cyc_finite hN hζ.pow_eq_one
  letI : CommRing (Algebra.adjoin (cyc ζ) S) :=
    { (inferInstance : Ring (Algebra.adjoin (cyc ζ) S)) with
      mul_comm := fun x y => Subtype.ext (adjoin_comm hS x.2 y.2).eq }
  haveI : Module.Finite (cyc ζ) (Algebra.adjoin (cyc ζ) S) :=
    Module.Finite.of_injective (Algebra.adjoin (cyc ζ) S).val.toLinearMap Subtype.val_injective
  refine allOrNone (fun x => ?_) (fun n hn => ?_) fun e he => ?_
  · have h1 : IsIntegral (cyc ζ) x := Algebra.IsIntegral.isIntegral x
    exact isIntegral_trans (R := ℤ) x h1
  · rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    have h1 : (n : cyc ζ) • (x : Module.End (cyc ζ) M) = 0 := by
      rw [Algebra.smul_def, map_intCast]; exact_mod_cast congrArg Subtype.val hx
    exact Subtype.ext ((smul_eq_zero.mp h1).resolve_left (by exact_mod_cast hn))
  · exact (hid e e.2 (congrArg Subtype.val he)).imp Subtype.ext Subtype.ext

theorem cor64Group : HeckeAlgebraMinimalPrimesConnected := by
  intro t₁ t₂ h1 h2 hne ζ hζ G _ D
  obtain ⟨-, hfree, hfin, hid, -⟩ := thm62Group t₁ t₂ h1 h2 hne ζ hζ G D
  exact cor64Sub (mul_ne_zero h1.ne_zero h2.ne_zero) hζ _
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact D.comm i j) hid

end CellEstimates.HeckeCongruences
