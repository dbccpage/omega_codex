import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ValuationSubringLemmas

noncomputable section
namespace PadicSections
namespace G

section
variable {F M L T : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  (B : ValuationSubring M) (r : B →+* T)
  (hB : ∀ (σ : M ≃ₐ[F] M) (x : M), σ x ∈ B ↔ x ∈ B)

include hB in
theorem valuation_algEquiv_lt_one_iff (σ : M ≃ₐ[F] M) (x : M) :
    B.valuation (σ x) < 1 ↔ B.valuation x < 1 := by
  rw [valuation_lt_one_iff_mem_and_mul_ne_one, valuation_lt_one_iff_mem_and_mul_ne_one, hB]
  refine and_congr_right fun _ => ⟨fun h y hy hxy => ?_, fun h y hy hxy => ?_⟩
  · exact h (σ y) ((hB σ y).2 hy) (by rw [← map_mul, hxy, map_one])
  · apply h (σ.symm y) ((hB σ _).1 (by rwa [σ.apply_symm_apply]))
    exact σ.injective (by rw [map_mul, σ.apply_symm_apply, hxy, map_one])

def RestrictAutValuationSubring (σ : M ≃ₐ[F] M) : B →+* B where
  toFun b := ⟨σ b, (hB σ b).2 b.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

variable (hr : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1) (hrs : Function.Surjective r)

include hr in
theorem ker_le_ker_comp_restrictAut (σ : M ≃ₐ[F] M) :
    RingHom.ker r ≤ RingHom.ker (r.comp (RestrictAutValuationSubring B hB σ)) := by
  intro b hb
  rw [RingHom.mem_ker] at hb ⊢
  rw [RingHom.comp_apply, hr]
  show B.valuation (σ b) < 1
  rw [valuation_algEquiv_lt_one_iff B hB]
  exact (hr b).1 hb

def ResidueActionRingHom (σ : M ≃ₐ[F] M) : T →+* T :=
  (r.liftOfSurjective hrs) ⟨r.comp (RestrictAutValuationSubring B hB σ), ker_le_ker_comp_restrictAut B r hB hr σ⟩

theorem residueActionRingHom_r (σ : M ≃ₐ[F] M) (b : B) :
    ResidueActionRingHom B r hB hr hrs σ (r b) = r ⟨σ b, (hB σ b).2 b.2⟩ :=
  RingHom.liftOfSurjective_comp_apply r hrs _ b

end

end G
end PadicSections
