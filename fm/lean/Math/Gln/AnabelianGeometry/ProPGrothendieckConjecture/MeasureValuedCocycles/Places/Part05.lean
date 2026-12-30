import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem nz_field (K Ω D : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [Group D]
    (φ : (Ω ≃ₐ[K] Ω) →* D) (hφ : IsOpen (φ.ker : Set (Ω ≃ₐ[K] Ω))) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsGalois K L) (ι : (L ≃ₐ[K] L) →* D),
      Function.Injective ι ∧ ∀ g, ι (AlgEquiv.restrictNormalHom L g) = φ g := by
  let H : ClosedSubgroup (Ω ≃ₐ[K] Ω) := ⟨φ.ker, Subgroup.isClosed_of_isOpen _ hφ⟩
  let L := IntermediateField.fixedField φ.ker
  have hL : L.fixingSubgroup = φ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have hf : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hL]; exact hφ)
  have hg : IsGalois K L := (InfiniteGalois.normal_iff_isGalois L).1 (by rw [hL]; infer_instance)
  have hk : (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L).ker = φ.ker := by
    rw [IntermediateField.restrictNormalHom_ker, hL]
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L) :=
    AlgEquiv.restrictNormalHom_surjective Ω
  let ι := (MonoidHom.liftOfSurjective _ hs) ⟨φ, hk.le⟩
  have hι : ∀ g, ι (AlgEquiv.restrictNormalHom L g) = φ g := fun g =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  refine ⟨L, hf, hg, ι, ?_, hι⟩
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨g, rfl⟩ := hs a
  rw [hι] at ha
  have : g ∈ φ.ker := ha
  rw [← hk] at this
  exact this

theorem places_lemma_five_of_lemmas : FiniteSubextensionProperty → TM → H9 → TotallyComplexGaloisLemma := by
  intro hIS hTM hH9 p _ K Ω _ _ _ _ _ _ ψ hψ hw
  haveI : IsGalois K Ω := IsAlgClosure.isGalois K Ω
  let φ : ∀ r : ℕ, (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod (p ^ r)) := fun r =>
    (AddMonoidHom.toMultiplicative (PadicInt.toZModPow (p := p) r).toAddMonoidHom).comp ψ
  have hφ : ∀ r, IsOpen ((φ r).ker : Set (Ω ≃ₐ[K] Ω)) := fun r =>
    (((isLocallyConstant_toZModPow₉ (p := p) r).comp_continuous (continuous_toAdd.comp hψ)) {0})
  have key : ∀ (g : Ω ≃ₐ[K] Ω) (m : ℕ), m ≠ 0 → (∀ r, φ r g ^ m = 1) → ψ g = 1 := by
    intro g m hm h
    have h1 : (m : ℤ_[p]) * toAdd (ψ g) = 0 := by
      rw [← PadicInt.ext_of_toZModPow]
      intro r
      have := congrArg toAdd (h r)
      simpa [φ] using this
    have h2 : (m : ℤ_[p]) ≠ 0 := by exact_mod_cast hm
    exact toAdd.injective ((mul_eq_zero.1 h1).resolve_left h2)
  have hw' : ∀ w : Ideal (𝓞 Ω), w.IsMaximal → ∀ g ∈ w.inertia (Ω ≃ₐ[K] Ω), ψ g = 1 := by
    intro w hm g hg
    by_cases hp : (p : 𝓞 Ω) ∈ w
    · exact hw w hm hp g hg
    have hv : (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w
    refine key g (Ideal.absNorm (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) - 1) ?_ fun r => ?_
    · have h0 : Ideal.absNorm (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact Ring.ne_bot_of_isMaximal_of_not_isField hv (RingOfIntegers.not_isField K)
      have h1 : Ideal.absNorm (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        exact hv.ne_top
      omega
    obtain ⟨L, _, _, ι, hι, hr⟩ := nz_field K Ω _ (φ r) (hφ r)
    haveI : NumberField L := NumberField.of_module_finite K L
    have hQ : (w.comap (algebraMap (𝓞 L) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w
    have := hTM K L p r (w.comap (algebraMap (𝓞 L) (𝓞 Ω))) (AlgEquiv.restrictNormalHom L g)
      (fun h => hι (by rw [map_mul, map_mul, mul_comm])) hQ (by simpa using hp)
      (by rw [← hIS K Ω L w hm]; exact Subgroup.mem_map_of_mem _ hg)
      (hι (by
        rw [map_pow, map_one]
        apply toAdd.injective
        rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one]))
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq] at this
    rw [← hr, ← map_pow, this, map_one]
  ext1 g
  refine key g (Nat.factorial (Units.torsionOrder K * classNumber K)) (Nat.factorial_ne_zero _) fun r => ?_
  obtain ⟨L, _, _, ι, hι, hr⟩ := nz_field K Ω _ (φ r) (hφ r)
  haveI : NumberField L := NumberField.of_module_finite K L
  haveI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_injective ι hι
  have hle := hH9 K L (fun Q hQ => by
    obtain ⟨w, hm, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 Ω) Q (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 Ω))]
      exact bot_le)
    rw [← hc, ← hIS K Ω L w hm, eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩
    rw [Subgroup.mem_bot]
    apply hι
    rw [hr, map_one]
    simp [φ, hw' w hm a ha])
  rw [← IsGalois.card_aut_eq_finrank] at hle
  obtain ⟨c, hc⟩ := Nat.dvd_factorial Nat.card_pos hle
  rw [← hr, ← map_pow, hc, pow_mul, pow_card_eq_one', one_pow, map_one]
end ProPGrothendieck.MeasureValuedCocycles
