import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime

theorem exists_min_comap_bot {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsNoetherianRing S]
    (J : Ideal S) (hJ : J.radical = J) (f : R →+* S) (hf : ∀ r, f r ∈ J → r = 0) :
    ∃ Q ∈ J.minimalPrimes, Q.comap f = ⊥ := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  have hbot : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  have hinf : hfin.toFinset.inf (fun Q => Q.comap f) ≤ ⊥ := by
    intro r hr
    have hJr : f r ∈ J := by
      rw [← hJ, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro Q hQ
      exact (Finset.inf_le (f := fun Q => Q.comap f) (hfin.mem_toFinset.2 hQ)) hr
    simp [hf r hJr]
  obtain ⟨Q, hQ, hle⟩ := (hbot.inf_le').1 hinf
  exact ⟨Q, hfin.mem_toFinset.1 hQ, le_antisymm hle bot_le⟩

theorem exists_point_over {R S L : Type} [CommRing R] [CommRing S] [Field L] [IsAlgClosed L] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) (x : R →+* L) :
    ∃ z : S →+* L, z.comp (algebraMap R S) = x := by
  classical
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  obtain ⟨Q, -, hQ, hQP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (RingHom.ker x) ⊥ (by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap R S)] at hr
    rw [hinj hr]; exact zero_mem _)
  set P := Q.comap (algebraMap R S) with hP
  have hxP : ∀ r ∈ P, x r = 0 := fun r hr => by rw [hQP] at hr; exact hr
  let xb : R ⧸ P →+* L := Ideal.Quotient.lift P x hxP
  have hxb : Function.Injective xb := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, hQP]
    exact ha
  haveI : IsDomain (S ⧸ Q) := Ideal.Quotient.isDomain Q
  haveI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  letI : Algebra (R ⧸ P) L := xb.toAlgebra
  have hinjq : Function.Injective (algebraMap (R ⧸ P) (S ⧸ Q)) := Ideal.quotientMap_injective
  haveI : FaithfulSMul (R ⧸ P) (S ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinjq
  haveI : FaithfulSMul (R ⧸ P) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hxb
  haveI : Algebra.IsIntegral (R ⧸ P) (S ⧸ Q) := inferInstance
  let g := IsAlgClosed.lift (R := R ⧸ P) (M := L) (S := S ⧸ Q)
  refine ⟨(g : S ⧸ Q →+* L).comp (Ideal.Quotient.mk Q), RingHom.ext fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) = algebraMap (R ⧸ P) (S ⧸ Q) (Ideal.Quotient.mk P r) := rfl
  simp only [RingHom.comp_apply, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl

theorem min_of_comap_bot {A X : Type} [CommRing A] [IsDomain A] [CommRing X] [Algebra A X] [Algebra.IsIntegral A X]
    (P : Ideal X) [P.IsPrime] (hP : P.comap (algebraMap A X) = ⊥) : P ∈ minimalPrimes X := by
  classical
  obtain ⟨Q0, hQ0, hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal X) ≤ P)
  have hQ0p : Q0.IsPrime := hQ0.1.1
  have hc0 : Q0.comap (algebraMap A X) = ⊥ := le_antisymm (hP ▸ Ideal.comap_mono hle) bot_le
  haveI : IsDomain (X ⧸ Q0) := Ideal.Quotient.isDomain Q0
  have hbot : (P.map (Ideal.Quotient.mk Q0)).comap (algebraMap A (X ⧸ Q0)) = ⊥ := by
    refine le_antisymm (fun a ha => ?_) bot_le
    rw [Ideal.mem_comap] at ha
    have e : algebraMap A (X ⧸ Q0) a = Ideal.Quotient.mk Q0 (algebraMap A X a) := rfl
    rw [e, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ha
    obtain ⟨u, hu, hue⟩ := ha
    rw [Ideal.Quotient.eq] at hue
    have : algebraMap A X a ∈ P := by
      have h2 : u - algebraMap A X a ∈ P := hle hue
      have h3 := P.sub_mem hu h2
      simpa using h3
    rw [← Ideal.mem_comap, hP] at this
    exact this
  haveI : Algebra.IsIntegral A (X ⧸ Q0) := inferInstance
  have hPQ := Ideal.eq_bot_of_comap_eq_bot hbot
  have : P ≤ Q0 := by
    intro u hu
    have : Ideal.Quotient.mk Q0 u ∈ P.map (Ideal.Quotient.mk Q0) := Ideal.mem_map_of_mem _ hu
    rw [hPQ, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have hPQ0 : P = Q0 := le_antisymm this hle
  rw [hPQ0]; exact hQ0

theorem exists_avoid {X : Type} [CommRing X] [IsNoetherianRing X] (J Q : Ideal X) (hQ : Q ∈ J.minimalPrimes) :
    ∃ s, s ∉ Q ∧ ∀ P : Ideal X, P.IsPrime → J ≤ P → ¬ Q ≤ P → s ∈ P := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing X J
  have hQp : Q.IsPrime := hQ.1.1
  have hpick : ∀ Q' ∈ hfin.toFinset.erase Q, ∃ a ∈ Q', a ∉ Q := by
    intro Q' hQ'
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ'
    by_contra hn
    push Not at hn
    have hle : Q' ≤ Q := hn
    exact hQ'.1 (le_antisymm hle (hQ.2 hQ'.2.1 hle))
  choose! a ha using hpick
  refine ⟨∏ Q' ∈ hfin.toFinset.erase Q, a Q', ?_, ?_⟩
  · intro hmem
    obtain ⟨Q', hQ', hm⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact (ha Q' hQ').2 hm
  · intro P hP hJP hQP
    obtain ⟨Q', hQ', hQ'P⟩ := Ideal.exists_minimalPrimes_le hJP
    have hne : Q' ≠ Q := fun h => hQP (h ▸ hQ'P)
    have hmem : Q' ∈ hfin.toFinset.erase Q := Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 hQ'⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    exact P.mul_mem_right _ (hQ'P (ha Q' hmem).1)

end ArtinGaloisProofs.DescentMinimalPrime
