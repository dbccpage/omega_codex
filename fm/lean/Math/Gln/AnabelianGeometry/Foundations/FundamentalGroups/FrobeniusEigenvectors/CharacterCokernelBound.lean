import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.KummerComputation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.TwistedFrobenius
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Multiplicative
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open B

theorem character_coker_bound_of_kummer (hK : TowerKummerTheory) (hU : LayerUnitCokernelBounded) : CharacterEigenvalueCokernelBounded := by
  intro k L A _ _ _ _ _ l S σ hset H hH hs1 hs2
  obtain ⟨hT, Q, ph, hph, ga, s, hs, hσ⟩ := hset
  have hB : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  have hl : l.Prime := hT.2.2.2.2.2.1
  have : IsAlgClosed k := hT.1
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ l hl hT.2.2.2.2.2.2.1
  obtain ⟨e, he⟩ := hU k L A l S hT Q ph hph ga s hs z hz H hH
    (fun x hx => twistedFrobeniusTowerAut_mem_fixedField ph ga s σ hσ H hs2 x hx)
    (fun x hx => twistedFrobeniusTowerAut_symm_mem_fixedField ph ga s σ hσ H hs1 x hx)
  refine ⟨e, fun c ch hch => ?_⟩
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨hK1, hK2, -, hK4, -, -⟩ := hK k L A l S hB z hz H hH c
  obtain ⟨f, hfU, hf⟩ := hK2 ch hch
  obtain ⟨g, hgU, g0, hg0U, hg0, w, hw⟩ := he c f hfU
  obtain ⟨ch', hch'o, hch'⟩ := hK4 g hgU
  obtain ⟨ch0, -, hch0⟩ := hK4 g0 hg0U
  refine ⟨ch', hch'o, fun x => ?_⟩
  obtain ⟨yf, hyf⟩ := hK1 f hfU
  obtain ⟨yg, hyg⟩ := hK1 g hgU
  obtain ⟨y0, hy0⟩ := hK1 g0 hg0U
  have coe_ne : ∀ u : (towerLayerField H)ˣ, ((u : towerLayerField H) : twT k L A l S) ≠ 0 := fun u h =>
    u.ne_zero (Subtype.ext h)
  have hwT : ((f : towerLayerField H) : twT k L A l S) ^ (l ^ e) =
      ((g0 : towerLayerField H) : twT k L A l S) ^ (Q ^ s) * ((g : towerLayerField H) : twT k L A l S)⁻¹ *
        ((w : towerLayerField H) : twT k L A l S) ^ (l ^ c) := by
    have := congrArg (fun u : towerLayerField H => (u : twT k L A l S)) hw
    simpa [Units.val_inv_eq_inv_val] using this
  have hxW : (x : towerGaloisGroup₂ k L A l S) ((w : towerLayerField H) : twT k L A l S) = (w : twT k L A l S) :=
    ((IntermediateField.mem_fixedField_iff _ _).mp w.2) x x.2
  have hΨy0 : (twistedFrobeniusTowerAut ph ga s y0) ^ (l ^ c) = ((g : towerLayerField H) : twT k L A l S) := by
    rw [← map_pow, hy0, hg0, RingEquiv.apply_symm_apply]
  have core := kummer_exponent_congr_zmod (isPrimitiveRoot_algebraMap_tower (A := A) (S := S) hz c) (twistedFrobeniusTowerAut ph ga s)
    (x : towerGaloisGroup₂ k L A l S).toRingEquiv (σ (x : towerGaloisGroup₂ k L A l S)).toRingEquiv (Q ^ s) (l ^ e)
    (twistedFrobenius_apply_const ph ga Q s hph.2.2.2.1 (z c)) (tower_aut_fixes_const _ _)
    (fun y => twistedFrobeniusTowerAut_conj ph ga s σ hσ x y) _ _ _ _ (coe_ne f) (coe_ne g) (coe_ne g0) hxW hwT
    _ _ _ _ yf yg y0 hyf hyg hy0 (hf x yf hyf) (hch' x yg hyg) (hch0 x y0 hy0)
    (hch' ⟨σ x.1, hs1 x.2⟩ _ hΨy0)
  push_cast [ZMod.natCast_zmod_val] at core
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_div, ← core, nsmul_eq_mul]
  push_cast
  ring

end G
end PadicSections

end
