import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
variable (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

theorem gal_isGalois : IsGalois K Ω := inferInstance

theorem isProfiniteGroup_galoisGroup : Pf (Ω ≃ₐ[K] Ω) := {}

theorem gal_comm : SMulCommClass (Ω ≃ₐ[K] Ω) (𝓞 K) (𝓞 Ω) := ⟨fun g a b => by
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  congr 1
  exact RingOfIntegers.ext (g.commutes (a : K))⟩

theorem gal_inv : Algebra.IsInvariant (𝓞 K) (𝓞 Ω) (Ω ≃ₐ[K] Ω) := ⟨fun b hb => by
  have h : (b : Ω) ∈ (⊥ : IntermediateField K Ω) := by
    rw [← InfiniteGalois.fixedField_bot]
    intro g
    exact congrArg (fun x : 𝓞 Ω => (x : Ω)) (hb g)
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 h
  have : IsIntegral ℤ a := by
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    exact (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Ω).injective).1 (ha ▸ b.isIntegral_coe)
  exact ⟨⟨a, this⟩, RingOfIntegers.ext ha⟩⟩

theorem gal_cont : @ContinuousSMul (Ω ≃ₐ[K] Ω) (𝓞 Ω) _ _ ⊥ := by
  letI : TopologicalSpace (𝓞 Ω) := ⊥
  haveI : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  convert stabilizer_isOpen_of_isIntegral (K := K) (x : Ω) using 1
  ext g
  exact ⟨fun h => congrArg (fun x : 𝓞 Ω => (x : Ω)) h, fun h => RingOfIntegers.ext h⟩

theorem gal_int : Algebra.IsIntegral (𝓞 K) (𝓞 Ω) := inferInstance

theorem gal_trans (w w' : Ideal (𝓞 Ω)) [w.IsPrime] [w'.IsPrime]
    (h : w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = w'.comap (algebraMap (𝓞 K) (𝓞 Ω))) : ∃ g : Ω ≃ₐ[K] Ω, w' = g • w := by
  letI : TopologicalSpace (𝓞 Ω) := ⊥
  haveI : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  haveI := gal_cont K Ω
  haveI := gal_inv K Ω
  haveI := gal_comm K Ω
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 K) w w' h

theorem gal_over (v : Ideal (𝓞 K)) [v.IsMaximal] : ∃ w : Ideal (𝓞 Ω), w.IsMaximal ∧ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v :=
  Ideal.exists_ideal_over_maximal_of_isIntegral v (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 Ω))]; exact bot_le)

theorem gal_inertia {R G : Type*} [CommRing R] [Group G] [MulSemiringAction G R] (w : Ideal R) (h : G) :
    (h • w).inertia G = (w.inertia G).map (MulAut.conj h).toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv]
  change (∀ x, g • x - x ∈ h • w) ↔ ∀ x, (h⁻¹ * g * h) • x - x ∈ w
  simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]
  refine ⟨fun H x => by simpa using H (h • x), fun H x => by simpa using H (h⁻¹ • x)⟩

theorem gal_place (p : ℕ) [Fact p.Prime] : ∃ v : Ideal (𝓞 K), v.IsMaximal ∧ (p : 𝓞 K) ∈ v := by
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal := Ring.DimensionLEOne.maximalOfPrime (by simpa using (Fact.out : p.Prime).ne_zero)
    ((Ideal.span_singleton_prime (by simpa using (Fact.out : p.Prime).ne_zero)).2 (Nat.prime_iff_prime_int.1 Fact.out))
  obtain ⟨v, hv, h⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) (Ideal.span {(p : ℤ)}) (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]; exact bot_le)
  refine ⟨v, hv, ?_⟩
  have : (p : ℤ) ∈ v.comap (algebraMap ℤ (𝓞 K)) := h ▸ Ideal.mem_span_singleton_self _
  simpa using this
end ProPGrothendieck.MeasureValuedCocycles
