import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.TransferTransport

namespace PadicSections
namespace G
namespace MarkedGroupNormProperty

def markedGroupNormProperty₂ (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] {r : ℕ} (c : Fin r → G) : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∃ (H' : Subgroup G) (hle : H' ≤ H), IsOpen (H' : Set G) ∧
      ∃ hfi : (H'.subgroupOf H).FiniteIndex,
        ∀ ch : H' →* Multiplicative (ZMod l), IsOpen (ch.ker : Set H') →
          (∀ (i : Fin r) (w : G), sdEval H' ch (placeElement₂ H' (c i) w) = 0) →
          (letI := hfi; MonoidHom.transfer
            (ch.comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom)) = 1

theorem normProperty_iff_markedGroupNormProperty {l : ℕ} (D : SdDatum l) : sdNm D ↔ markedGroupNormProperty₂ l (DatumQuotientGroup D) (quotientPlaceGenerators D) := Iff.rfl

variable {G G' : Type} [Group G] [Group G']

theorem placeElement_mulEquiv (e : G ≃* G') (H : Subgroup G) (H₁ : Subgroup G')
    (hH : ∀ x, e x ∈ H₁ ↔ x ∈ H) (ga w : G) :
    placeElement₂ H₁ (e ga) (e w) = e (placeElement₂ H ga w) := by
  unfold placeElement₂
  have hs : {n : ℕ | 1 ≤ n ∧ e w * e ga ^ n * (e w)⁻¹ ∈ H₁} = {n : ℕ | 1 ≤ n ∧ w * ga ^ n * w⁻¹ ∈ H} := by
    ext n
    simp only [Set.mem_setOf_eq, ← map_pow, ← map_inv, ← map_mul, hH]
  rw [hs, map_mul, map_mul, map_pow, map_inv]

theorem eval_map {n : ℕ} (e : G ≃* G') (H : Subgroup G) (H₁ : Subgroup G')
    (hH : ∀ x, e x ∈ H₁ ↔ x ∈ H) (ch : H →* Multiplicative (ZMod n))
    (ch₁ : H₁ →* Multiplicative (ZMod n)) (hch : ∀ y : H, ch₁ ⟨e y, (hH y).2 y.2⟩ = ch y)
    (x : G) : sdEval H₁ ch₁ (e x) = sdEval H ch x := by
  unfold sdEval
  by_cases hx : x ∈ H
  · rw [dif_pos ((hH x).2 hx), dif_pos hx, ← hch ⟨x, hx⟩]
  · rw [dif_neg (fun h => hx ((hH x).1 h)), dif_neg hx]

end MarkedGroupNormProperty
end G
end PadicSections
