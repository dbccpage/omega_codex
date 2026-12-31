import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.MarkedExtensionExistence

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem exists_measure_cocycle_example (p : ℕ) [Fact p.Prime] : ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : IsCMField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosure K Ω)
    (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
    (M : MarkedFreeProPExtension (n := 0) (cy p K Ω) 1 P E) (F : IntermediateField K Ω) (_ : NumberField F), IsCMField F ∧
      F.fixingSubgroup ≤ (1 : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (0 + 2))).ker ∧
      (∃ v : Ideal (𝓞 (maximalRealSubfield K)), v.IsMaximal ∧ (p : 𝓞 (maximalRealSubfield K)) ∈ v) ∧
      ∀ v : Ideal (𝓞 (maximalRealSubfield K)), v.IsMaximal → (p : 𝓞 (maximalRealSubfield K)) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧
        (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v ∧
        J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ Loc M M (fun _ => 1) J := by
  let K := CyclotomicField 4 ℚ
  have hK : NumberField K := inferInstance
  have : IsCyclotomicExtension {4} ℚ K := by
    convert CyclotomicField.isCyclotomicExtension 4 ℚ
    · rfl
  let Ω := AlgebraicClosure K
  obtain ⟨P, E, _, _, _, _, _, _, M, h⟩ := marked_extension_existence p K Ω
  have hF : NumberField (⊥ : IntermediateField K Ω) := NumberField.of_module_finite K _
  have : IsCyclotomicExtension {4} ℚ (⊥ : IntermediateField K Ω) :=
    IsCyclotomicExtension.equiv {4} ℚ K (IntermediateField.botEquiv K Ω).symm.toRingEquiv.toRatAlgEquiv
  refine ⟨K, Ω, _, hK, IsCyclotomicExtension.Rat.isCMField K (S := {4}) ⟨4, rfl, by norm_num⟩, _, _, inferInstance, P, E, _, _, ‹_›, _, _, ‹_›, M, ⊥, hF,
    IsCyclotomicExtension.Rat.isCMField _ (S := {4}) ⟨4, rfl, by norm_num⟩, fun _ _ => rfl, gal_place _ p, fun v hv _ => ?_⟩
  obtain ⟨u, hu, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) v (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 (maximalRealSubfield K)) (𝓞 K))]; exact bot_le)
  obtain ⟨w, hw, rfl⟩ := gal_over K Ω u
  exact ⟨w, w.inertia _, hw, e, by simp, h _⟩
end ProPGrothendieck.MeasureValuedCocycles
