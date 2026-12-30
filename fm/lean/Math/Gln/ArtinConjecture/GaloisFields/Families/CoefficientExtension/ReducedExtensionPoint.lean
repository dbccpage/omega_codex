import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.TensorProducts
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.WeightAlgebraDensity

theorem exists_point_of_reduced {S T K : Type} [CommRing S] [IsDomain S] [CommRing T] [IsReduced T] [Field K]
    [IsAlgClosed K] (ι : S →+* T) (hfin : ι.Finite) (htf : ∀ s : S, s ≠ 0 → ι s ∈ T⁰) (Q : (S →+* K) → Prop)
    (hQ : ∀ s : S, s ≠ 0 → ∃ E : S →+* K, Q E ∧ E s ≠ 0) (h : T) (hh : h ≠ 0) :
    ∃ Y : T →+* K, Q (Y.comp ι) ∧ Y h ≠ 0 := by
  obtain ⟨𝔮, h𝔮, hq⟩ : ∃ 𝔮 ∈ minimalPrimes T, h ∉ 𝔮 := by
    by_contra hc
    push_neg at hc
    have hmem : h ∈ sInf (minimalPrimes T) := Submodule.mem_sInf.2 hc
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
    obtain ⟨n, hn⟩ := hmem
    exact hh (IsReduced.eq_zero h ⟨n, hn⟩)
  have hp : 𝔮.IsPrime := Ideal.minimalPrimes_isPrime h𝔮
  let ι' : S →+* T ⧸ 𝔮 := (Ideal.Quotient.mk 𝔮).comp ι
  have hinj : Function.Injective ι' := by
    refine (injective_iff_map_eq_zero ι').2 fun s hs => ?_
    by_contra hs0
    have h1 : ι s ∈ 𝔮 := Ideal.Quotient.eq_zero_iff_mem.1 hs
    exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔮) h1 (htf s hs0)
  have hfin' : ι'.Finite := RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hfin
  have hh' : Ideal.Quotient.mk 𝔮 h ≠ 0 := fun h0 => hq (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨s, hs, b, hb⟩ := ArtinGaloisProofs.F8_zero.exists_mul_eq ι' hfin' _ hh'
  have hs0 : s ≠ 0 := fun h0 => hs (by rw [h0, map_zero])
  obtain ⟨E, hE, hEs⟩ := hQ s hs0
  letI := ι'.toAlgebra
  haveI : Module.Finite S (T ⧸ 𝔮) := hfin'
  obtain ⟨X, hX⟩ := ArtinGaloisProofs.F8_zero.exists_lift (T := T ⧸ 𝔮) hinj E
  refine ⟨X.comp (Ideal.Quotient.mk 𝔮), ?_, fun h0 => hEs ?_⟩
  · have : (X.comp (Ideal.Quotient.mk 𝔮)).comp ι = E := hX
    rw [this]; exact hE
  · rw [← hX, RingHom.comp_apply]
    show X (ι' s) = 0
    rw [← hb, map_mul]
    have : X (Ideal.Quotient.mk 𝔮 h) = 0 := h0
    rw [this, zero_mul]

end ArtinGaloisProofs.WeightAlgebraDensity
