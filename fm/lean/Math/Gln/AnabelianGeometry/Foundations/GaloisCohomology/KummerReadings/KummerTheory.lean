import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.KummerStatement

namespace PadicSections
namespace G

open scoped Topology

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]

def fixingSubgroupAlgEquiv (L : IntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : σ ∈ L.fixingSubgroup) :
    Ω ≃ₐ[L] Ω :=
  { σ.toRingEquiv with
    commutes' := fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ a a.2 }

theorem exists_finset_fixes_imp_mem_fixingSubgroup (E : IntermediateField K Ω) [FiniteDimensional K E] :
    ∃ s : Finset Ω, ∀ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ s, σ a = a) → σ ∈ E.fixingSubgroup := by
  classical
  let b := Module.finBasis K E
  refine ⟨Finset.univ.image (fun i => ((b i : E) : Ω)), fun σ hσ => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hb : ∀ i, σ ((b i : E) : Ω) = ((b i : E) : Ω) := fun i =>
    hσ _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  have hx' : (⟨x, hx⟩ : E) = ∑ i, (b.repr ⟨x, hx⟩ i) • b i := (b.sum_repr _).symm
  obtain ⟨c, hc⟩ : ∃ c : Fin (Module.finrank K E) → K, x = ∑ i, c i • ((b i : E) : Ω) := by
    have h2 := congrArg (fun y : E => (y : Ω)) hx'
    simp only at h2
    exact ⟨_, h2.trans (by rw [IntermediateField.coe_sum]; rfl)⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hb]

theorem restrictScalars_mem_fixingSubgroup (L : IntermediateField K Ω) (σ : Ω ≃ₐ[L] Ω) :
    σ.restrictScalars K ∈ L.fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩

theorem exists_kummer_generator_of_character (apply_eq_root_pow_mul : KummerTheoryOrderDividing) (L : IntermediateField K Ω) (r : ℕ) (hr : r.Prime)
    (hrK : (r : K) ≠ 0) (ζ : Ω) (hζL : ζ ∈ L) (hζ : IsPrimitiveRoot ζ r)
    (be : (Ω ≃ₐ[K] Ω) → ZMod r)
    (hadd : ∀ x ∈ L.fixingSubgroup, ∀ y ∈ L.fixingSubgroup, be (x * y) = be x + be y)
    (U : Set (Ω ≃ₐ[K] Ω)) (hU : U ∈ 𝓝 1) (hU0 : ∀ x ∈ U, x ∈ L.fixingSubgroup → be x = 0) :
    ∃ w : Ω, w ≠ 0 ∧ w ^ r ∈ L ∧ ∀ σ ∈ L.fixingSubgroup, σ w = ζ ^ (be σ).val * w := by
  classical
  have hbe1 : be 1 = 0 := by
    have := hadd 1 L.fixingSubgroup.one_mem 1 L.fixingSubgroup.one_mem
    simpa using this
  let χ : (Ω ≃ₐ[L] Ω) →* Multiplicative (ZMod r) :=
    { toFun := fun σ => Multiplicative.ofAdd (be (σ.restrictScalars K))
      map_one' := by
        show Multiplicative.ofAdd (be 1) = 1
        rw [hbe1]; rfl
      map_mul' := fun σ τ => by
        show Multiplicative.ofAdd (be ((σ.restrictScalars K) * (τ.restrictScalars K))) = _
        rw [hadd _ (restrictScalars_mem_fixingSubgroup L σ) _ (restrictScalars_mem_fixingSubgroup L τ)]
        rfl }
  have hAC : IsAlgClosure L Ω :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  have hrL : (r : L) ≠ 0 := by
    intro h
    apply hrK
    have : algebraMap K L (r : K) = 0 := by rw [map_natCast]; exact h
    exact (map_eq_zero_iff _ (algebraMap K L).injective).1 this
  let ζL : L := ⟨ζ, hζL⟩
  have hζL' : IsPrimitiveRoot ζL r := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 hU
  obtain ⟨s, hs⟩ := exists_finset_fixes_imp_mem_fixingSubgroup E
  obtain ⟨w, hw0, hwr, hw⟩ := apply_eq_root_pow_mul L Ω hAC r hr.one_lt.le ζL hζL' χ ⟨s, fun σ hσ => by
    have h1 := hs (σ.restrictScalars K) hσ
    show Multiplicative.ofAdd (be (σ.restrictScalars K)) = 1
    rw [hU0 _ (hEU h1) (restrictScalars_mem_fixingSubgroup L σ)]; rfl⟩
  refine ⟨w, hw0, ?_, fun σ hσ => ?_⟩
  · obtain ⟨c, hc⟩ := hwr
    rw [← hc]; exact c.2
  · have := hw (fixingSubgroupAlgEquiv L σ hσ)
    have e1 : (fixingSubgroupAlgEquiv L σ hσ).restrictScalars K = σ := by ext; rfl
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, e1, toAdd_ofAdd] at this
    exact this

end G
end PadicSections
