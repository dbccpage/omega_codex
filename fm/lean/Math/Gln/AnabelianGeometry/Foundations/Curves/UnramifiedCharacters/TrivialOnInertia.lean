import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.KummerCharacter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.LayerDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.InertiaOnUnits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.FiniteLayerSeparation
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.ProperTrace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedKummerConverse

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ} {S : Set (HPlace k L)}

theorem bwd (hb : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {H : Subgroup (towerGaloisGroup₂ k L A l S)} (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    {f : IntermediateField.fixedField H} (hf : f ≠ 0)
    {ch : H →* Multiplicative (ZMod (l ^ 1))} (hch : IsLayerKummerCharacter z 1 H f ch)
    {y : twT k L A l S} (hy : y ^ (l ^ 1) = ((f : IntermediateField.fixedField H) : twT k L A l S))
    (hy1 : y ^ l = ((f : IntermediateField.fixedField H) : twT k L A l S)) (hy0 : y ≠ 0)
    (hR : ∀ D : HDiv (KummerCharacterVanishing.cst (IntermediateField.fixedField H)) (IntermediateField.fixedField H),
      IsDivOf _ _ (f : IntermediateField.fixedField H) D → ∀ V, (l : ℤ) ∣ D V)
    (W : towerPlace k L A l S) (x : H) (hx : (x : towerGaloisGroup₂ k L A l S) ∈ twStab W) : ch x = 1 := by
  obtain ⟨hk, hL, hA, halg, hl, hl0⟩ := id hb
  haveI := halg
  haveI := hk
  letI := layerConstantAlgebra H
  have hF : IsFunField k (towerLayerField H) := isFunField_openLayer hk hL H hH
  obtain ⟨Dk, hDk⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).2 f hf
  let V' : HPlace k (towerLayerField H) := ⟨W.1.comap ((IntermediateField.fixedField H)).val.toRingHom, fun c => W.2.2 c,
    CRdSixC2SecResVal_comap_ne_top ((IntermediateField.fixedField H)) W.1 W.2.1⟩
  let e : HPlace k (towerLayerField H) ≃
      HPlace (KummerCharacterVanishing.cst (IntermediateField.fixedField H)) (IntermediateField.fixedField H) :=
    { toFun := fun V => ⟨V.1, fun c => by
        obtain ⟨c', hc'⟩ := c.2
        show (c : towerLayerField H) ∈ V.1
        rw [← hc']
        exact V.2.1 c', V.2.2⟩
      invFun := fun V => ⟨V.1, fun c => V.2.1 ⟨_, c, rfl⟩, V.2.2⟩
      left_inv := fun V => rfl
      right_inv := fun V => rfl }
  let Ds := Dk.equivMapDomain e
  have hDs : IsDivOf _ _ (f : IntermediateField.fixedField H) Ds := by
    intro V t ht
    rw [Finsupp.equivMapDomain_apply]
    exact hDk (e.symm V) t ht
  obtain ⟨a, ha⟩ := hR Ds hDs (e V')
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at ha
  obtain ⟨t, ht⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).1 V'
  have hvt := hDk V' t ht
  have ht0 : t ≠ 0 := by
    intro h0
    apply Voc_unif_ne_zero V' ht
    rw [h0, map_zero]
  have hWE : ∀ c : towerLayerField H, algebraMap (towerLayerField H) (twT k L A l S) c ∈ W.1 ↔
      c ∈ W.1.comap ((IntermediateField.fixedField H)).val.toRingHom := fun _ => Iff.rfl
  have hfW := valuation_algebraMap_eq_zpow (M := twT k L A l S) hWE ht0 hvt
  set T := algebraMap (towerLayerField H) (twT k L A l S) t with hT
  have hT0 : T ≠ 0 := (map_ne_zero _).2 ht0
  have hγ0 : W.1.valuation T ≠ 0 := (Valuation.ne_zero_iff _).2 hT0
  have hfW' : W.1.valuation ((f : towerLayerField H) : twT k L A l S) = W.1.valuation T ^ ((l : ℤ) * a) := by
    rw [← ha]; exact hfW
  set y' := y / T ^ a with hy'
  have hy'l : W.1.valuation y' = 1 := by
    apply glGeoA6_pow_eq_one hl.ne_zero
    rw [hy', map_div₀, map_zpow₀, div_pow, ← map_pow, hy1, hfW',
      ← zpow_natCast (W.1.valuation T ^ a), ← zpow_mul, mul_comm a (l : ℤ),
      div_self (zpow_ne_zero _ hγ0)]
  have hu := UniformizerRootLayer.unit hb W x hx y' hy'l
  have hxT : (x : towerGaloisGroup₂ k L A l S) T = T :=
    (IntermediateField.mem_fixedField_iff _ _).1 t.2 x x.2
  have hxy := hch x y hy
  set ζ := algebraMap L (twT k L A l S) (algebraMap k L (z 1)) ^
    (Multiplicative.toAdd (ch x)).val with hζ
  have hq : (x : towerGaloisGroup₂ k L A l S) y' / y' = ζ := by
    rw [hy', map_div₀, map_zpow₀, hxT, hxy]
    field_simp
  rw [hq] at hu
  apply KummerCharacterVanishing.zero_of hl hz
  by_contra hne
  have hc0 : z 1 ^ (Multiplicative.toAdd (ch x)).val - 1 ≠ 0 := sub_ne_zero.2 hne
  have hcM : ζ - 1 = algebraMap L (twT k L A l S)
      (algebraMap k L (z 1 ^ (Multiplicative.toAdd (ch x)).val - 1)) := by
    simp [hζ]
  rw [hcM, KummerCharacterVanishing.val_const W.1 ((map_ne_zero _).2 ((map_ne_zero _).2 hc0)) (W.2.2 _)
    (by rw [← map_inv₀, ← map_inv₀]; exact W.2.2 _)] at hu
  exact lt_irrefl _ hu
end UnramifiedKummerConverse
end G
end PadicSections

end
