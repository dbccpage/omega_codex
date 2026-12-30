import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders

noncomputable section

namespace PadicSections
namespace G

open B

theorem ordAt_eq_of_isDivOf₂ {K F : Type} [Field K] [Field F] [Algebra K F]
    (hex : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) {f : F} {D : HDiv K F}
    (hD : IsDivOf K F f D) (V : HPlace K F) : PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V = D V := by
  obtain ⟨t, ht⟩ := hex V
  exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V ht
    ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt_spec ht (hD V t ht) t ht).symm.trans (hD V t ht))

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem isKummerCharacter_unique₂ (z : ℕ → k) (hz : twRoots k l z) (hl : 0 < l)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H) (hf : f ≠ 0) (y : twT k L A l S)
    (hy : y ^ (l ^ 1) = (f : twT k L A l S)) (ch ch' : H →* Multiplicative (ZMod (l ^ 1)))
    (h : IsLayerKummerCharacter z 1 H f ch) (h' : IsLayerKummerCharacter z 1 H f ch') : ch = ch' := by
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl.ne'⟩
  have hζ : IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z 1))) (l ^ 1) :=
    (hz 1).1.map_of_injective (f := (algebraMap L (twT k L A l S)).comp (algebraMap k L))
      (RingHom.injective _)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne')] at hy
    exact hf (Subtype.ext hy.symm)
  ext g
  have e1 := h g y hy
  have e2 := h' g y hy
  rw [e1] at e2
  have e3 := mul_right_cancel₀ hy0 e2
  have e4 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e3
  exact congrArg Multiplicative.ofAdd (ZMod.val_injective _ e4)

theorem towerPlace_lies_over_layer (H : Subgroup (towerGaloisGroup₂ k L A l S)) (W : towerPlace k L A l S) :
    letI := layerConstantAlgebra H
    ∀ V : HPlace k (towerLayerField H), W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 →
      (twOverSet k L S _ W.1 ↔ ∃ V₀ ∈ S, V.1.comap (algebraMap L (towerLayerField H)) = V₀.1) := by
  letI := layerConstantAlgebra H
  intro V hWV
  have e : W.1.comap (algebraMap L (twT k L A l S)) = V.1.comap (algebraMap L (towerLayerField H)) := by
    rw [← hWV, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  unfold twOverSet
  rw [e]

end G
end PadicSections

end
