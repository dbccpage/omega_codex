import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionStep

section etale
variable {R X : Type} [CommRing R] [CommRing X] [Algebra R X]

theorem kill_of_unique [IsReduced X] (P Q : Ideal X) [hP : P.IsPrime]
    (huniq : ∀ Q' ∈ minimalPrimes X, Q' ≤ P → Q' = Q) {q : X} (hq : q ∈ Q) :
    ∃ d, d ∉ P ∧ d * q = 0 := by
  have hnil : IsNilpotent (algebraMap X (Localization.AtPrime P) q) := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro 𝔭 h𝔭
    have : 𝔭.IsPrime := h𝔭
    have hle : 𝔭.comap (algebraMap X (Localization.AtPrime P)) ≤ P := by
      intro a ha
      by_contra hn
      have hu : IsUnit (algebraMap X (Localization.AtPrime P) a) :=
        IsLocalization.map_units (Localization.AtPrime P) (⟨a, hn⟩ : P.primeCompl)
      exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)
    have : (𝔭.comap (algebraMap X (Localization.AtPrime P))).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨Q', hQ', hQ'le⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal X) ≤ 𝔭.comap (algebraMap X (Localization.AtPrime P)))
    have := huniq Q' hQ' (hQ'le.trans hle)
    subst this
    exact hQ'le hq
  obtain ⟨n, hn⟩ := hnil
  rw [← map_pow] at hn
  obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).1 hn
  refine ⟨s, hs, ?_⟩
  have : IsNilpotent (s * q) := by
    refine ⟨n + 1, ?_⟩
    have e : (s * q) ^ (n + 1) = (s ^ n * q) * (s * q ^ n) := by ring
    rw [e, hs0, mul_zero]
  exact IsReduced.eq_zero _ this

theorem etale_quot [IsReduced X] (P Q : Ideal X) [hP : P.IsPrime]
    (huniq : ∀ Q' ∈ minimalPrimes X, Q' ≤ P → Q' = Q) (het : Algebra.IsEtaleAt R P)
    (P' : Ideal (X ⧸ Q)) [hP' : P'.IsPrime] (hc : P'.comap (Ideal.Quotient.mk Q) = P) : Algebra.IsEtaleAt R P' := by
  let L' := Localization.AtPrime P'
  have halg : ∀ a : X, algebraMap X L' a = algebraMap (X ⧸ Q) L' (Ideal.Quotient.mk Q a) := fun a => by
    rw [IsScalarTower.algebraMap_apply X (X ⧸ Q) L', Ideal.Quotient.algebraMap_eq]
  have hnot : ∀ a : X, a ∉ P → Ideal.Quotient.mk Q a ∉ P' := fun a ha h => ha (hc ▸ Ideal.mem_comap.2 h)
  have hloc : IsLocalization P.primeCompl L' := by
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨a, ha⟩
      rw [halg]
      exact IsLocalization.map_units L' (⟨Ideal.Quotient.mk Q a, hnot a ha⟩ : P'.primeCompl)
    · intro z
      obtain ⟨⟨a', s'⟩, hz⟩ := IsLocalization.surj P'.primeCompl z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (s' : X ⧸ Q)
      have hsP : s ∉ P := fun h => s'.2 (by rw [← hs]; exact (show s ∈ P'.comap (Ideal.Quotient.mk Q) from hc ▸ h))
      refine ⟨⟨a, ⟨s, hsP⟩⟩, ?_⟩
      simp only [halg]
      rw [hs]
      exact hz
    · intro a b hab
      rw [halg, halg] at hab
      obtain ⟨⟨c', hc'⟩, hcab⟩ := IsLocalization.exists_of_eq (M := P'.primeCompl) hab
      obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c'
      have hc0 : c0 ∉ P := fun h => hc' (hc ▸ h : c0 ∈ P'.comap _)
      have hmem : c0 * (a - b) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
        simpa using hcab
      obtain ⟨d, hd, hd0⟩ := kill_of_unique P Q huniq hmem
      refine ⟨⟨d * c0, P.primeCompl.mul_mem hd hc0⟩, ?_⟩
      show d * c0 * a = d * c0 * b
      rw [← sub_eq_zero, ← mul_sub, mul_assoc, hd0]
  have e : Localization.AtPrime P ≃ₐ[X] L' := IsLocalization.algEquiv P.primeCompl _ _
  have : Algebra.FormallyEtale R (Localization.AtPrime P) := het
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars R)

theorem etale_quot' [IsReduced X] (P Q : Ideal X) [hP : P.IsPrime]
    (huniq : ∀ Q' ∈ minimalPrimes X, Q' ≤ P → Q' = Q) (het : Algebra.IsEtaleAt R P)
    {Y : Type} [CommRing Y] [Algebra R Y] (π : X →+* Y) (hπ : Function.Surjective π) (hker : ∀ a, π a = 0 ↔ a ∈ Q)
    (halgY : ∀ r, algebraMap R Y r = π (algebraMap R X r))
    (P' : Ideal Y) [hP' : P'.IsPrime] (hc : ∀ a, π a ∈ P' ↔ a ∈ P) : Algebra.IsEtaleAt R P' := by
  let L' := Localization.AtPrime P'
  let _ : Algebra X L' := ((algebraMap Y L').comp π).toAlgebra
  have halg : ∀ a : X, algebraMap X L' a = algebraMap Y L' (π a) := fun _ => rfl
  have : IsScalarTower R X L' := IsScalarTower.of_algebraMap_eq (R := R) (S := X) (A := L') fun r => by
    rw [halg, IsScalarTower.algebraMap_apply R Y L', halgY]
  have hnot : ∀ a : X, a ∉ P → π a ∉ P' := fun a ha h => ha ((hc a).1 h)
  have hloc : IsLocalization P.primeCompl L' := by
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨a, ha⟩
      rw [halg]
      exact IsLocalization.map_units L' (⟨π a, hnot a ha⟩ : P'.primeCompl)
    · intro z
      obtain ⟨⟨a', s'⟩, hz⟩ := IsLocalization.surj P'.primeCompl z
      obtain ⟨a, rfl⟩ := hπ a'
      obtain ⟨s, hs⟩ := hπ (s' : Y)
      have hsP : s ∉ P := fun h => s'.2 (by rw [← hs]; exact (hc s).2 h)
      refine ⟨⟨a, ⟨s, hsP⟩⟩, ?_⟩
      simp only [halg]
      rw [hs]
      exact hz
    · intro a b hab
      rw [halg, halg] at hab
      obtain ⟨⟨c', hc'⟩, hcab⟩ := IsLocalization.exists_of_eq (M := P'.primeCompl) hab
      obtain ⟨c0, rfl⟩ := hπ c'
      have hc0 : c0 ∉ P := fun h => hc' ((hc c0).2 h)
      have hmem : c0 * (a - b) ∈ Q := by
        rw [← hker, map_mul, map_sub, mul_sub, sub_eq_zero]
        simpa using hcab
      obtain ⟨d, hd, hd0⟩ := kill_of_unique P Q huniq hmem
      refine ⟨⟨d * c0, P.primeCompl.mul_mem hd hc0⟩, ?_⟩
      show d * c0 * a = d * c0 * b
      rw [← sub_eq_zero, ← mul_sub, mul_assoc, hd0]
  have e : Localization.AtPrime P ≃ₐ[X] L' := IsLocalization.algEquiv P.primeCompl _ _
  have : Algebra.FormallyEtale R (Localization.AtPrime P) := het
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars R)

end etale
end ArtinGaloisProofs.FamilyInductionStep
