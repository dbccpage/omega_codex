import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.GeneralStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import Gln.AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem limitIsFunFieldGeneral_holds :
    LimitIsFunFieldGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro _hA h
  obtain ⟨hstd, -, -, -, -, -, -, -, hiota, -⟩ := h
  have hK : IsAlgClosed (UP U k) := ultraproductAlgClosed_U1 U k (fun i => (hstd i).1)
  refine ⟨hK, ?_⟩
  obtain ⟨S', -, hS', ⟨hFF, -⟩, -, -⟩ := ultralimit_function_field U g hstd
  have hrange : ∀ x : Sf, iota x ∈ S' := fun x => by
    have : iota x ∈ (S' : Set (UP U L)) := by rw [hS', ← hiota]; exact ⟨x, rfl⟩
    exact this
  let f : Sf →+* S' :=
    { toFun := fun x => ⟨iota x, hrange x⟩
      map_one' := Subtype.ext (map_one iota)
      map_mul' := fun x y => Subtype.ext (map_mul iota x y)
      map_zero' := Subtype.ext (map_zero iota)
      map_add' := fun x y => Subtype.ext (map_add iota x y) }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => iota.toRingHom.injective (congrArg Subtype.val hxy), fun z => ?_⟩
    have : (z : UP U L) ∈ Set.range iota := by rw [hiota, ← hS']; exact z.2
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Subtype.ext hx⟩
  exact UnivA.isFunField_transfer (RingEquiv.refl _) (RingEquiv.ofBijective f hbij).symm
    (fun c => by
      apply (RingEquiv.ofBijective f hbij).injective
      rw [RingEquiv.apply_symm_apply]
      exact Subtype.ext (iota.commutes c).symm) hFF

end UltralimitFunctionField
end G
end PadicSections
