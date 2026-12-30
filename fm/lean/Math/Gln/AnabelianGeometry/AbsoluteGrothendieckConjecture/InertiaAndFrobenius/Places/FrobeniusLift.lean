import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.IntegralAtPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.Frobenius

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField

theorem exists_extension_smul_sub_pow_mem {K A : Type} [Field K] [Field A] [Algebra K A] [IsAlgClosed A] [Normal K A]
    (N : IntermediateField K A) [IsGalois N A] (P : Ideal (𝓞 A)) [hP : P.IsPrime] {p : ℕ}
    (h0 : p.Prime) (hp : (p : 𝓞 A) ∈ P) (i : ℕ) (s : N ≃ₐ[K] N)
    (hs : ∀ a : 𝓞 N, algebraMap (𝓞 N) (𝓞 A) (s • a - a ^ p ^ i) ∈ P) :
    ∃ σ : A ≃ₐ[K] A, (∀ x : N, σ (x : A) = (s x : A)) ∧ ∀ b : 𝓞 A, σ • b - b ^ p ^ i ∈ P := by
  let σ' : A ≃ₐ[K] A := s.liftNormal A
  have hσ' : ∀ x : N, σ' (x : A) = (s x : A) := fun x => AlgEquiv.liftNormal_commutes s A x
  have hσ'' : ∀ a : 𝓞 N, σ' • algebraMap (𝓞 N) (𝓞 A) a = algebraMap (𝓞 N) (𝓞 A) (s • a) :=
    fun a => RingOfIntegers.ext (hσ' a)
  let P' : Ideal (𝓞 A) := P.comap (MulSemiringAction.toRingHom (A ≃ₐ[K] A) (𝓞 A) σ')
  have hP' : ∀ b, b ∈ P' ↔ σ' • b ∈ P := fun b => Iff.rfl
  have hq : 0 < p ^ i := pow_pos h0.pos i
  obtain ⟨g, hg⟩ := exists_galois_smul_mem_iff_of_primes_over (F := N) P P' fun a => by
    have h1 := hs a
    rw [map_sub, map_pow] at h1
    rw [hP', hσ'']
    constructor
    · intro h
      simpa using P.add_mem h1 (P.pow_mem_of_mem h _ hq)
    · intro h
      exact hP.mem_of_pow_mem (p ^ i) (by simpa using P.sub_mem h h1)
  let σ1 : A ≃ₐ[K] A := σ' * g.restrictScalars K
  have h1 : ∀ b, σ1 • b ∈ P ↔ b ∈ P := fun b => hg b
  have h1N : ∀ x : N, σ1 (x : A) = (s x : A) := fun x => by
    rw [← hσ']
    exact congrArg σ' (g.commutes x)
  obtain ⟨ρ, hρ⟩ := exists_residue_ringEquiv_of_stabilizes P σ1 h1
  obtain ⟨φ, hφ⟩ := exists_residue_ringEquiv_frobenius_pow P h0 hp i
  obtain ⟨τ, hτ⟩ := exists_galois_lift_residue_aut (F := N) P (φ.trans ρ.symm) fun a => by
    rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hρ, hφ, ← map_pow, eq_comm, Ideal.Quotient.eq]
    have : σ1 • algebraMap (𝓞 N) (𝓞 A) a = algebraMap (𝓞 N) (𝓞 A) (s • a) :=
      RingOfIntegers.ext (h1N a)
    rw [this, ← map_pow, ← map_sub]
    exact hs a
  refine ⟨σ1 * τ.restrictScalars K, fun x => ?_, fun b => ?_⟩
  · rw [← h1N]
    exact congrArg σ1 (τ.commutes x)
  · rw [← Ideal.Quotient.eq, map_pow, ← hφ]
    have : (σ1 * τ.restrictScalars K) • b = σ1 • τ • b := rfl
    rw [this, ← hρ, hτ, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]

theorem frobeniusPowerExtends_holds : FrobeniusPowerExtends := by
  intro K A Ω _ _ _ _ _ _ _ _ _ p h0 hp N _ _ Q hQ hpQ i s hs
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic ℚ K := NumberField.isAlgebraic K
  have : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ K A
  have : IsAlgClosure ℚ A := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure N A := ⟨inferInstance, inferInstance⟩
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  have : IsGalois ℚ A := inferInstance
  have : IsGalois N A := inferInstance
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 A) Q
    (by rw [RingOfIntegers.ker_algebraMap_eq_bot]; exact bot_le)
  have hmem : ∀ a : 𝓞 N, a ∈ Q ↔ algebraMap (𝓞 N) (𝓞 A) a ∈ P := fun a => by
    rw [← hPQ, Ideal.mem_comap]
  have hpP : (p : 𝓞 A) ∈ P := by simpa using (hmem _).1 hpQ
  obtain ⟨σ, h1, h2⟩ := exists_extension_smul_sub_pow_mem N P h0 hpP i s fun a => (hmem _).1 (hs a)
  obtain ⟨j, rfl⟩ := place_place h0 hp P hpP
  exact ⟨j, σ, pw_of_forall_smul_sub_pow_mem j h0 hp σ _ h2, h1, hmem⟩

end AbsoluteGrothendieck.FrobeniusInertiaGalois
