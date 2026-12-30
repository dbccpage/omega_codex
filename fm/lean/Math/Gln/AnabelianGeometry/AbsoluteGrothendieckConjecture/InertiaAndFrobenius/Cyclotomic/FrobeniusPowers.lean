import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Cyclotomic.InertiaAtPrime
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.FrobeniusPowers

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi)

theorem exists_conj_frobenius_zpow_eq_on (K A : Type) [Field K] [NumberField K] [Field A] [Algebra K A] [IsAlgClosure K A]
    (L : IntermediateField K A) [FiniteDimensional K L] [IsGalois K L] (g : A ≃ₐ[K] A) (N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (j : A →+* PadicAlgCl p) (σ τ : A ≃ₐ[K] A) (n : ℤ), N < p ∧ actsAsResiduePow p j σ ∧
      ∀ x ∈ L, (g⁻¹ * (τ * σ ^ n * τ⁻¹)) x = x := by
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨r, v, hr, hN, hv, h⟩ := AbsoluteGrothendieck.GenusZeroProLGluing.co_fin (k := K) (L := L) AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂.th_zero AbsoluteGrothendieck.DegreeOnePrimeRigidity.frobeniusTheoremCyclic_holds
    (AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂.th_zero.1 (Set.Iic N) (Set.finite_Iic N)) (AlgEquiv.restrictNormalHom L g)
  have := Fact.mk hr
  have := v.isPrime
  obtain ⟨Q, -, h1, h2⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) v.asIdeal ⊥
    (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1
          (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]; exact bot_le)
  have h2' : Q.under (𝓞 K) = v.asIdeal := h2
  have h3 : (r : 𝓞 L) ∈ Q := by
    have h4 : (r : 𝓞 K) ∈ Q.comap (algebraMap (𝓞 K) (𝓞 L)) := by
      rw [h2, ← hv]; exact Ideal.absNorm_mem _
    simpa using h4
  have h5 : Q ≠ ⊥ := fun h6 => by
    rw [h6, Ideal.mem_bot] at h3; exact hr.ne_zero (by exact_mod_cast h3)
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q h5
  obtain ⟨φ, hφ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q
  obtain ⟨t, n, ht⟩ := h Q φ h1 h2' hφ
  have h7 : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = r := by
    rw [h2', ← hv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨j, σ, h8, h9, -⟩ := frobeniusPowerExtends_holds K A (PadicAlgCl r) r hr (norm_prime_padicAlgCl_lt_one₂ r) L Q h1 h3 1 φ (fun a => by
    have h10 := hφ a
    rw [h7] at h10
    rw [pow_one]; exact h10)
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) A t
  have h11 : AlgEquiv.restrictNormalHom L σ = φ := AlgEquiv.ext fun x => Subtype.ext (by
    rw [AlgEquiv.restrictNormalHom_apply, h9])
  refine ⟨r, ⟨hr⟩, j, σ, τ, n, not_le.1 hN, by rwa [pow_one] at h8, fun x hx => ?_⟩
  have h12 : AlgEquiv.restrictNormalHom L (g⁻¹ * (τ * σ ^ n * τ⁻¹)) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, hτ, h11, ← ht, inv_mul_cancel]
  have h13 := AlgEquiv.restrictNormalHom_apply L (g⁻¹ * (τ * σ ^ n * τ⁻¹)) ⟨x, hx⟩
  rw [h12] at h13
  exact h13.symm

theorem conjugateToFrobeniusPower_holds : ConjugateToFrobeniusPower := by
  intro k _ _ W U hU hUo hUW g hg N
  have hWo : IsOpen (W : Set (AbsGaloisGroup₂ k)) := Subgroup.isOpen_mono hUW hUo
  have : IsGalois k (Kb k) := {}
  let K := IntermediateField.fixedField W
  let L := IntermediateField.fixedField U
  have eK : K.fixingSubgroup = W :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨W, Subgroup.isClosed_of_isOpen W hWo⟩
  have eL : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, Subgroup.isClosed_of_isOpen U hUo⟩
  have hKL : K ≤ L := fun x hx u => hx ⟨u.1, hUW u.2⟩
  have : FiniteDimensional k K := (InfiniteGalois.isOpen_iff_finite K).1 (by rw [eK]; exact hWo)
  have fL : FiniteDimensional k L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [eL]; exact hUo)
  have gL : IsGalois k L := (InfiniteGalois.normal_iff_isGalois L).1 (by rw [eL]; exact hU)
  have : NumberField K := NumberField.of_module_finite k K
  let L' : IntermediateField K (Kb k) := IntermediateField.extendScalars hKL
  have : FiniteDimensional k L' := fL
  have : IsGalois k L' := gL
  have : FiniteDimensional K L' := Module.Finite.of_restrictScalars_finite k K L'
  have : IsGalois K L' := IsGalois.tower_top_of_isGalois k K L'
  have : IsAlgClosure K (Kb k) := ⟨inferInstance, inferInstance⟩
  let e : (Kb k ≃ₐ[K] Kb k) →* AbsGaloisGroup₂ k := K.fixingSubgroup.subtype.comp K.fixingSubgroupEquiv.symm.toMonoidHom
  have e1 : ∀ s, e s ∈ W := fun s => eK ▸ (K.fixingSubgroupEquiv.symm s).2
  let g' := K.fixingSubgroupEquiv ⟨g, eK ▸ hg⟩
  have e2 : e g' = g := AlgEquiv.ext fun _ => rfl
  obtain ⟨p, hp, j, σ, τ, n, h1, h2, h3⟩ := exists_conj_frobenius_zpow_eq_on K (Kb k) L' g' N
  refine ⟨p, hp, j, e σ, e1 σ, h1, h2, e τ, e1 τ, n, ?_⟩
  rw [← e2, ← map_zpow e, ← map_inv e, ← map_inv e, ← map_mul e, ← map_mul e, ← map_mul e, ← eL,
    IntermediateField.mem_fixingSubgroup_iff]
  exact h3

end AbsoluteGrothendieck.FrobeniusInertiaGalois
