import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import Gln.AnabelianGeometry.Foundations.Parts.Count

noncomputable section

namespace PadicSections
namespace G

open scoped Pointwise

section Gen

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem forall_apply_mem_iff_iff_smul_valuationSubring_eq (g : K ≃ₐ[F] K) (v v' : ValuationSubring K) :
    (∀ a, g a ∈ v' ↔ a ∈ v) ↔ g • v = v' := by
  constructor
  · intro h
    ext a
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h]
    have : g (g⁻¹ • a) = a := by
      rw [AlgEquiv.smul_def]
      exact AlgEquiv.apply_symm_apply g a
    rw [this]
  · rintro rfl a
    rw [← AlgEquiv.smul_def]
    exact ValuationSubring.smul_mem_pointwise_smul_iff

theorem algebraMap_mem_smul_valuationSubring_iff (g : K ≃ₐ[F] K) (v : ValuationSubring K) (x : F) :
    algebraMap F K x ∈ g • v ↔ algebraMap F K x ∈ v := by
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
  have : (g⁻¹ : K ≃ₐ[F] K) (algebraMap F K x) = algebraMap F K x := AlgEquiv.commutes _ x
  rw [this]

theorem smul_valuationSubring_ne_top (g : K ≃ₐ[F] K) (v : ValuationSubring K) (hv : v ≠ ⊤) :
    g • v ≠ ⊤ := by
  intro h
  apply hv
  ext a
  simp only [ValuationSubring.mem_top, iff_true]
  have h1 : g • a ∈ g • v := by rw [h]; exact ValuationSubring.mem_top _
  exact ValuationSubring.smul_mem_pointwise_smul_iff.1 h1

end Gen

end G
end PadicSections

namespace PadicSections
namespace G

open scoped Pointwise

theorem ncard_fixed_valuationSubring_over_eq {R F K R' F' K' : Type} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] [Field F'] [Field K'] [Algebra F' K'] [IsGalois F' K'] (f : R → F) (f' : R' → F')
    (φ : (K ≃ₐ[F] K) ≃* (K' ≃ₐ[F'] K')) (v₀ : ValuationSubring K) (u₀ : ValuationSubring K')
    (hv₀ : v₀ ≠ ⊤) (hv₀c : ∀ c, algebraMap F K (f c) ∈ v₀)
    (hu₀ : u₀ ≠ ⊤) (hu₀c : ∀ c, algebraMap F' K' (f' c) ∈ u₀)
    (hSt : ∀ σ : K ≃ₐ[F] K, (∀ a, σ a ∈ v₀ ↔ a ∈ v₀) ↔ (∀ b, φ σ b ∈ u₀ ↔ b ∈ u₀))
    (σ : K ≃ₐ[F] K) :
    {v : ValuationSubring K | (v ≠ ⊤ ∧ (∀ c, algebraMap F K (f c) ∈ v) ∧ ∀ a, σ a ∈ v ↔ a ∈ v) ∧
        v.comap (algebraMap F K) = v₀.comap (algebraMap F K)}.ncard =
      {u : ValuationSubring K' | (u ≠ ⊤ ∧ (∀ c, algebraMap F' K' (f' c) ∈ u) ∧ ∀ a, φ σ a ∈ u ↔ a ∈ u) ∧
        u.comap (algebraMap F' K') = u₀.comap (algebraMap F' K')}.ncard := by
  let PX : Set (ValuationSubring K) := {v | v ≠ ⊤ ∧ (∀ c, algebraMap F K (f c) ∈ v) ∧
    v.comap (algebraMap F K) = v₀.comap (algebraMap F K)}
  let PY : Set (ValuationSubring K') := {u | u ≠ ⊤ ∧ (∀ c, algebraMap F' K' (f' c) ∈ u) ∧
    u.comap (algebraMap F' K') = u₀.comap (algebraMap F' K')}
  have hc := ncard_fixedPoints_eq_of_stabilizer_iff φ PX PY v₀ u₀
    (fun x hx => by
      obtain ⟨g, hg⟩ := ValConjTrans.trans x v₀ hx.2.2
      exact ⟨g, (forall_apply_mem_iff_iff_smul_valuationSubring_eq g v₀ x).1 hg⟩)
    (fun y hy => by
      obtain ⟨g, hg⟩ := ValConjTrans.trans y u₀ hy.2.2
      exact ⟨g, (forall_apply_mem_iff_iff_smul_valuationSubring_eq g u₀ y).1 hg⟩)
    (fun g => ⟨smul_valuationSubring_ne_top g v₀ hv₀,
      fun c => (algebraMap_mem_smul_valuationSubring_iff g v₀ _).2 (hv₀c c),
      by ext x; exact algebraMap_mem_smul_valuationSubring_iff g v₀ x⟩)
    (fun g => ⟨smul_valuationSubring_ne_top g u₀ hu₀,
      fun c => (algebraMap_mem_smul_valuationSubring_iff g u₀ _).2 (hu₀c c),
      by ext x; exact algebraMap_mem_smul_valuationSubring_iff g u₀ x⟩)
    (fun g => by rw [← forall_apply_mem_iff_iff_smul_valuationSubring_eq, ← forall_apply_mem_iff_iff_smul_valuationSubring_eq]; exact hSt g)
    σ
  convert hc using 2
  · ext v
    simp only [Set.mem_ofPred_eq, PX]
    rw [← forall_apply_mem_iff_iff_smul_valuationSubring_eq]
    tauto
  · ext u
    simp only [Set.mem_ofPred_eq, PY]
    rw [← forall_apply_mem_iff_iff_smul_valuationSubring_eq]
    tauto

end G
end PadicSections
