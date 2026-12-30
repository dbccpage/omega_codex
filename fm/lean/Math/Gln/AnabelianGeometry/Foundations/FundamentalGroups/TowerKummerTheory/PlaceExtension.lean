import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.Reduction

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem towerPlace_restricts_to_layer (hAlg : Algebra.IsAlgebraic L A) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (W : towerPlace k L A l S) :
    letI := layerConstantAlgebra H
    ∃ V : HPlace k (towerLayerField H), W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 := by
  letI := layerConstantAlgebra H
  refine ⟨⟨W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)), fun c => W.2.2 c, ?_⟩, rfl⟩
  intro htop
  apply W.2.1
  rw [eq_top_iff]
  intro a _
  have hF : ∀ x : towerLayerField H, algebraMap (towerLayerField H) (twT k L A l S) x ∈ W.1 := fun x => by
    have : x ∈ W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) := by rw [htop]; trivial
    exact this
  have h1 : IsAlgebraic L (a : A) := hAlg.isAlgebraic _
  have h2 : IsAlgebraic L a := IntermediateField.isAlgebraic_iff.2 h1
  have h3 : IsIntegral (towerLayerField H) a := (h2.tower_top (towerLayerField H)).isIntegral
  obtain ⟨p, hp, hpa⟩ := h3
  let φ : towerLayerField H →+* W.1 := (algebraMap (towerLayerField H) (twT k L A l S)).codRestrict W.1 hF
  have hc : (algebraMap W.1 (twT k L A l S)).comp φ = algebraMap (towerLayerField H) (twT k L A l S) :=
    RingHom.ext fun _ => rfl
  have hI : IsIntegral W.1 a := ⟨p.map φ, hp.map φ, by rw [Polynomial.eval₂_map, hc]; exact hpa⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hI
  rw [← hy]; exact y.2

theorem layerPlace_extends_to_tower (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    letI := layerConstantAlgebra H
    ∀ V : HPlace k (towerLayerField H), ∃ W : towerPlace k L A l S,
      W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 := by
  letI := layerConstantAlgebra H
  intro V
  let f : V.1 →+* twT k L A l S := (algebraMap (towerLayerField H) (twT k L A l S)).comp V.1.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hcomap : B.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 := by
    apply le_antisymm
    · intro x hx
      by_contra hxV
      have hx0 : x ≠ 0 := fun h => hxV (h ▸ V.1.zero_mem)
      have hinv : x⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem x).resolve_left hxV
      have hu : IsUnit (f.codRestrict B.toSubring hB ⟨x⁻¹, hinv⟩) := by
        refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap (towerLayerField H) (twT k L A l S) x, hx⟩, ?_⟩
        apply Subtype.ext
        show algebraMap (towerLayerField H) (twT k L A l S) x⁻¹ * algebraMap (towerLayerField H) (twT k L A l S) x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
      obtain ⟨u, hu'⟩ := hloc.map_nonunit _ hu
      have h1 := congrArg (fun y : V.1 => (y : towerLayerField H)) u.inv_mul
      simp only [hu', MulMemClass.coe_mul, OneMemClass.coe_one] at h1
      have h2 : ((u⁻¹ : V.1ˣ) : V.1).1 = x := (mul_inv_eq_one₀ hx0).1 h1
      exact hxV (h2 ▸ ((u⁻¹ : V.1ˣ) : V.1).2)
    · intro x hx
      exact hB ⟨x, hx⟩
  refine ⟨⟨B, ?_, fun c => hB ⟨_, V.2.1 c⟩⟩, hcomap⟩
  intro hBt
  apply V.2.2
  rw [← hcomap, hBt]
  ext x; simp

end G
end PadicSections

end
