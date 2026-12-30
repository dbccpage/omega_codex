import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphismTrace.Cocycles
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphismTrace.ConjugationContinuity

noncomputable section

namespace PadicSections
namespace G
namespace CrossedHomEndomorphism

open B CurveTraceFormula CocycleConjugation

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {O : Type} [CommRing O] {n : ℕ}

def cochainTwistMap (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O)) (b : towerGaloisGroup₂ k L A l S → towerGaloisGroup₂ k L A l S) :
    (towerGaloisGroup₂ k L A l S → Module.Dual O (Fin n → O)) →ₗ[O]
      (towerGaloisGroup₂ k L A l S → Module.Dual O (Fin n → O)) where
  toFun z g' := (Φ.symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap (z (b g'))
  map_add' z w := by funext g'; simp
  map_smul' c z := by funext g'; simp

theorem cochainTwistMap_mem_cocycles (hAlg : Algebra.IsAlgebraic L A)
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O))
    (ph : twT k L A l S ≃+* twT k L A l S) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O))
    (hc : ∀ g g', twIsConj ph g g' → ∀ v, Φ (ρ g v) = ρ g' (Φ v))
    (b : towerGaloisGroup₂ k L A l S → towerGaloisGroup₂ k L A l S) (hb : ∀ g', twIsConj ph (b g') g')
    (z : towerGaloisGroup₂ k L A l S → Module.Dual O (Fin n → O)) (hz : z ∈ Z1 ρ) :
    cochainTwistMap Φ b z ∈ Z1 ρ := by
  obtain ⟨hcoc, hcont⟩ := hz
  refine ⟨fun g' h' => ?_, fun c => ?_⟩
  · have hb' : b (g' * h') = b g' * b h' :=
      towerIsConj_left_unique (hb _) (towerIsConj_mul (hb g') (hb h'))
    simp only [cochainTwistMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hb', hcoc, map_add, dualMap_symm_dualRep ρ ph Φ hc (hb g')]
  · obtain ⟨U, hU, hU'⟩ := hcont c
    obtain ⟨V, hV, hV'⟩ := TowerConjugationContinuity.exists_isOpen_subgroup_conj_mem hAlg ph b hb U hU
    exact ⟨V, hV, fun u hu =>
      map_mem_ideal_smul_top _ (Φ.symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap (hU' _ (hV' u hu))⟩

theorem dual_mem_span_singleton_smul_top (a : O) (φ : Module.Dual O (Fin n → O))
    (h : ∀ w, φ w ∈ Ideal.span {a}) :
    φ ∈ (Ideal.span {a}) • (⊤ : Submodule O (Module.Dual O (Fin n → O))) := by
  have hc : ∀ i, ∃ c : O, φ (Pi.single i 1) = a * c := fun i => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h (Pi.single i 1))
    exact ⟨c, by rw [← hc, mul_comm]⟩
  choose c hc using hc
  have : φ = a • ∑ i, c i • (LinearMap.proj i : (Fin n → O) →ₗ[O] O) := by
    refine LinearMap.pi_ext' fun i => ?_
    refine LinearMap.ext_ring ?_
    simp [hc, Pi.single_apply, Finset.sum_ite_eq']
  rw [this]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) trivial

def dualCoboundary (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O)) :
    Module.Dual O (Fin n → O) →ₗ[O] (towerGaloisGroup₂ k L A l S → Module.Dual O (Fin n → O)) where
  toFun v g := dualRep ρ g v - v
  map_add' v w := by funext g; simp; abel
  map_smul' c v := by funext g; simp [smul_sub]

theorem dualCoboundary_mem (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O))
    (hker : ∀ c : ℕ, ∃ V : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (V : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ V, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin n → O)))
    (v : Module.Dual O (Fin n → O)) : dualCoboundary ρ v ∈ Z1 ρ := by
  refine ⟨fun g h => ?_, fun c => ?_⟩
  · simp only [dualCoboundary, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Module.End.mul_apply,
      map_sub]
    abel
  · obtain ⟨V, hV, hV'⟩ := hker c
    refine ⟨V, hV, fun u hu => dual_mem_span_singleton_smul_top _ _ fun w => ?_⟩
    have h1 := hV' u⁻¹ (V.inv_mem hu) w
    have h2 : v (ρ u⁻¹ w - w) ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O O) := by
      have : (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin n → O)) ≤
          ((Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O O)).comap v := by
        rw [Submodule.smul_le]
        intro r hr m _
        rw [Submodule.mem_comap, map_smul]
        exact Submodule.smul_mem_smul hr trivial
      exact this h1
    have h3 : (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O O) = Ideal.span {(l : O) ^ c} := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [h3] at h2
    simpa [dualCoboundary, dualRep, LinearMap.dualMap_apply] using h2

theorem cochainTwistMap_cob (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O))
    (ph : twT k L A l S ≃+* twT k L A l S) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O))
    (hc : ∀ g g', twIsConj ph g g' → ∀ v, Φ (ρ g v) = ρ g' (Φ v))
    (b : towerGaloisGroup₂ k L A l S → towerGaloisGroup₂ k L A l S) (hb : ∀ g', twIsConj ph (b g') g')
    (v : Module.Dual O (Fin n → O)) :
    cochainTwistMap Φ b (dualCoboundary ρ v) =
      dualCoboundary ρ ((Φ.symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap v) := by
  funext g'
  simp only [cochainTwistMap, dualCoboundary, LinearMap.coe_mk, AddHom.coe_mk, map_sub]
  rw [dualMap_symm_dualRep ρ ph Φ hc (hb g')]

end CrossedHomEndomorphism
end G
end PadicSections
