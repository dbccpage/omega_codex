import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Part15

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
theorem exists_ringEquiv_smul_sub_mem_prime {A B H : Type} [CommRing A] [CommRing B] [Algebra A B] [Group H] [MulSemiringAction H B] [SMulCommClass H A B]
    [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H] [TopologicalSpace B] [DiscreteTopology B]
    [ContinuousSMul H B] [Algebra.IsInvariant A B H] (Q : Ideal B) [Q.IsPrime] (e : B ≃+* B)
    (he : ∀ a, e (algebraMap A B a) - algebraMap A B a ∈ Q) : ∃ h : H, ∀ x, e (h • x) - x ∈ Q := by
  obtain ⟨h₁, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := H) Q (Q.comap e) (by
    ext a
    simp only [Ideal.under, Ideal.mem_comap]
    exact ⟨fun h => by simpa using add_mem (he a) h, fun h => by simpa using sub_mem h (he a)⟩)
  let e' : B ≃+* B := (MulSemiringAction.toRingEquiv H B h₁).trans e
  have h1 : ∀ x, e' x ∈ Q ↔ x ∈ Q := fun x => by
    change h₁ • x ∈ Q.comap e ↔ _
    rw [hh, Ideal.smul_mem_pointwise_smul_iff]
  have h2 : Q = Q.map (e' : B →+* B) := by
    ext x
    obtain ⟨y, rfl⟩ := e'.surjective x
    rw [h1]
    exact (Ideal.apply_mem_of_equiv_iff (f := e')).symm
  let σ : (B ⧸ Q) ≃ₐ[A ⧸ Q.under A] (B ⧸ Q) := AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv Q Q e' h2) (by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk Q (e (h₁ • algebraMap A B a)) = Ideal.Quotient.mk Q (algebraMap A B a)
    rw [smul_algebraMap, Ideal.Quotient.eq]
    exact he a)
  obtain ⟨h₂, hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) (Q.under A) Q σ
  refine ⟨h₁ * (h₂ : H)⁻¹, fun x => ?_⟩
  have := DFunLike.congr_fun hs (Ideal.Quotient.mk Q ((h₂ : H)⁻¹ • x))
  change Ideal.Quotient.mk Q ((h₂ : H) • (h₂ : H)⁻¹ • x) = Ideal.Quotient.mk Q (e (h₁ • (h₂ : H)⁻¹ • x)) at this
  rw [smul_inv_smul] at this
  rw [mul_smul, ← Ideal.Quotient.eq, this]
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem continuous_rs₂ (L : IntermediateField K Ω) [FiniteDimensional K L] : Continuous (rs L) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).1 hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  have : FiniteDimensional K (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)) := inferInstanceAs (FiniteDimensional K ↥(L ⊔ E))
  refine ⟨IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E), Module.Finite.of_restrictScalars_finite K _ _, fun g hg => hs ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x ((le_sup_right : E ≤ L ⊔ E) hx)
variable {L : IntermediateField K Ω} [IsGalois K L]
theorem algebraMap_restrictNormalHom_smul_key (g : Ω ≃ₐ[K] Ω) (a : 𝓞 L) : algebraMap (𝓞 L) (𝓞 Ω) (AlgEquiv.restrictNormalHom L g • a) = g • algebraMap (𝓞 L) (𝓞 Ω) a :=
  RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes g L (a : L))
variable [NumberField K]
theorem Fb_restrictNormalHom_comap {g : Ω ≃ₐ[K] Ω} {w : Ideal (𝓞 Ω)} (h : IsFrobeniusElementAt g w) : IsFrobeniusElementAt (AlgEquiv.restrictNormalHom L g) (w.comap (algebraMap (𝓞 L) (𝓞 Ω))) := fun a => by
  rw [Ideal.mem_comap, map_sub, algebraMap_restrictNormalHom_smul_key, map_pow]
  exact h _
variable [IsAlgClosure K Ω]
theorem inertia_comap_le_map_restrictNormalHom (w : Ideal (𝓞 Ω)) [w.IsMaximal] : (w.comap (algebraMap (𝓞 L) (𝓞 Ω))).inertia (L ≃ₐ[K] L) ≤ (w.inertia (Ω ≃ₐ[K] Ω)).map (AlgEquiv.restrictNormalHom L) := by
  intro σ hσ
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := L) (F := K) Ω σ
  letI : TopologicalSpace (𝓞 Ω) := ⊥
  haveI : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  haveI : SMulCommClass (Ω ≃ₐ[L] Ω) (𝓞 L) (𝓞 Ω) := ⟨fun h a x => by
    apply RingOfIntegers.ext
    change h (algebraMap L Ω a * x) = algebraMap L Ω a * h x
    rw [map_mul, h.commutes]⟩
  haveI : ContinuousSMul (Ω ≃ₐ[L] Ω) (𝓞 Ω) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    convert stabilizer_isOpen_of_isIntegral (K := L) (x : Ω) using 2
    ext h
    simp only [MulAction.mem_stabilizer_iff]
    exact ⟨fun H => congrArg (fun y : 𝓞 Ω => (y : Ω)) H, fun H => RingOfIntegers.ext H⟩
  haveI : Algebra.IsInvariant (𝓞 L) (𝓞 Ω) (Ω ≃ₐ[L] Ω) := ⟨fun x hx => by
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (x : Ω)).2 fun h => congrArg (fun y : 𝓞 Ω => (y : Ω)) (hx h)
    have : IsIntegral ℤ y := by
      rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap L Ω).injective, hy]
      exact x.isIntegral_coe
    exact ⟨⟨y, this⟩, RingOfIntegers.ext hy⟩⟩
  obtain ⟨h, hh⟩ := exists_ringEquiv_smul_sub_mem_prime (A := 𝓞 L) (H := Ω ≃ₐ[L] Ω) w (MulSemiringAction.toRingEquiv _ (𝓞 Ω) g) (fun a => by
    have := hσ a
    change algebraMap (𝓞 L) (𝓞 Ω) (_ - a) ∈ w at this
    rw [map_sub, algebraMap_restrictNormalHom_smul_key] at this
    exact this)
  refine ⟨g * h.restrictScalars K, fun x => hh x, ?_⟩
  rw [map_mul]
  convert mul_one _
  ext a
  exact (AlgEquiv.restrictNormal_commutes (h.restrictScalars K) L a).trans (h.commutes a)
theorem frobeniusData_comp_restrictNormalHom_iff {A : Type} [CommGroup A] {m : ℕ} {z : (L ≃ₐ[K] L) →* A} {d} : Fd m z d ↔ Fd m (z.comp (AlgEquiv.restrictNormalHom L : (Ω ≃ₐ[K] Ω) →* _)) d := by
  refine ⟨fun h g w a b c => h _ _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w) (by simpa using b) (Fb_restrictNormalHom_comap c), fun h g q a b c => ?_⟩
  obtain ⟨w, e, rfl⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 Ω) q (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 Ω))]; exact bot_le)
  obtain ⟨k, f⟩ := exists_frobenius_of_isMaximal (K := K) w e
  obtain ⟨t, u, v⟩ := inertia_comap_le_map_restrictNormalHom w (frobenius_mul_inv_mem_inertia (Fb_restrictNormalHom_comap f) c)
  rw [← eq_mul_inv_iff_mul_eq.1 v, ← map_mul]
  exact h _ w e (by simpa using b) (frobenius_inertia_mul f u)
omit [IsGalois K L] in
theorem frobeniusData_unique_of_coprime {A : Type} [CommGroup A] {m : ℕ} {ψ : (Ω ≃ₐ[K] Ω) →* A} {d d'} (h : Fd m ψ d) (h' : Fd m ψ d') {I} (c : IsNonzeroCoprimeIdeal m I) : om d I = om d' I := idealExtension_congr_of_coprime d d' (fun q a b => by
  obtain ⟨w, e, rfl⟩ := gal_over K Ω q
  obtain ⟨g, f⟩ := exists_frobenius_of_isMaximal (K := K) w e
  exact (h g w e (by simpa using b) f).trans (h' g w e (by simpa using b) f).symm) I c
end ProPGrothendieck.NumberFieldCase₂
