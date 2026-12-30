import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Lemmas
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.ConstantRootsCard

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem compositumGeneratedByRoots_proof : CompositumGeneratedByRoots := by
  intro p K' _ K2 k _ _ y hB e n he hn hen k3 _ _ hfin hF
  obtain ⟨hp, -, hkchar, -, -, -, -⟩ := hB
  have := Fact.mk hp
  have := hkchar
  have : CharP (Cl K') p := charP_closure_of_charP_constants K2 k p
  have := hfin
  let ι : k3 →+* Cl K' :=
    (constantExtensionInClosure K2 p n).val.toRingHom.comp (algebraMap k3 (constantExtensionInClosure K2 p n))
  have : CharP k3 p := (RingHom.charP_iff_charP ι p).2 inferInstance
  let _ := Fintype.ofFinite k3
  obtain ⟨m, -, hm⟩ := FiniteField.card k3 p
  have hm' : Nat.card k3 = p ^ (m : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hm
  have hnm : n ∣ (m : ℕ) := dvd_of_card_pow_fixed_eq p m n hm'
    (card_pow_eq_self_constants K2 p n hn k3 hF)
  obtain ⟨N, hN⟩ := hen.trans hnm
  obtain ⟨d, hd⟩ := hnm
  have hN1 : 1 ≤ N := by
    by_contra h
    have h0 : N = 0 := by omega
    rw [h0, mul_zero] at hN
    exact m.pos.ne' hN
  refine ⟨N, hN1, by rw [hm', hN], ?_, ?_⟩
  · intro x
    let Kt := galoisConstantCompositum K2 k y p n
    let T : Subfield Kt := Subfield.closure
      ((galoisClosureInCompositum K2 k y p n : Set Kt) ∪ {c | c ^ (p ^ (e * N)) = c})
    let T' : Subfield (Cl K') := T.map Kt.val.toRingHom
    have memT : ∀ z : Kt, (z : Cl K') ∈ T' → z ∈ T := by
      intro z hz
      obtain ⟨w, hw, hwz⟩ := Subfield.mem_map.1 hz
      have hwz' : w = z := Subtype.ext hwz
      rwa [← hwz']
    have hL0 : ∀ z ∈ galoisClosureOverAdjoin K2 k y, z ∈ T' := by
      intro z hz
      have hzK : z ∈ Kt := by
        exact (le_sup_right : galoisClosureOverAdjoin K2 k y ≤
          constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y) hz
      have hz' : (⟨z, hzK⟩ : Kt) ∈ galoisClosureInCompositum K2 k y p n := hz
      exact Subfield.mem_map.2 ⟨⟨z, hzK⟩, Subfield.subset_closure (Or.inl hz'), rfl⟩
    have hR : ∀ r : Cl K', r ^ (p ^ n) = r → r ∈ T' := by
      intro r hr
      have hr3 : r ∈ constantExtensionInClosure K2 p n :=
        (le_sup_right : IntermediateField.adjoin K' {x : Cl K' | x ^ (p ^ n) = x} ≤
          K2 ⊔ IntermediateField.adjoin K' {x : Cl K' | x ^ (p ^ n) = x})
          (IntermediateField.subset_adjoin K' _ hr)
      have hrK : r ∈ Kt := by
        exact (le_sup_left : constantExtensionInClosure K2 p n ≤
          constantExtensionInClosure K2 p n ⊔ galoisClosureOverAdjoin K2 k y) hr3
      have hpow : (⟨r, hrK⟩ : Kt) ^ (p ^ (e * N)) = ⟨r, hrK⟩ := by
        apply Subtype.ext
        show r ^ (p ^ (e * N)) = r
        rw [← hN, hd, pow_mul]
        exact pow_pow_eq_self_of_pow_eq_self₃ r (p ^ n) d hr
      exact Subfield.mem_map.2 ⟨⟨r, hrK⟩, Subfield.subset_closure (Or.inr hpow), rfl⟩
    have hK' : ∀ c : K', algebraMap K' (Cl K') c ∈ T' := fun c =>
      hL0 _ (IntermediateField.algebraMap_mem _ c)
    let W : IntermediateField K' (Cl K') := T'.toIntermediateField hK'
    have hK2 : K2 ≤ W := by
      intro z hz
      refine hL0 z (IntermediateField.subset_adjoin K' _ ⟨⟨z, hz⟩, ?_⟩)
      refine Polynomial.IsRoot.def.2 ?_
      rw [Polynomial.eval_map]
      have h0 := Polynomial.hom_eval₂ (minpoly (IntermediateField.adjoin k {y}) (⟨z, hz⟩ : K2))
        (algebraMap (IntermediateField.adjoin k {y}) K2) K2.val.toRingHom ⟨z, hz⟩
      rw [← Polynomial.aeval_def, minpoly.aeval, map_zero] at h0
      exact h0.symm
    have hK3 : constantExtensionInClosure K2 p n ≤ W :=
      sup_le hK2 (IntermediateField.adjoin_le_iff.2 (fun r hr => hR r hr))
    have hL0W : galoisClosureOverAdjoin K2 k y ≤ W := fun z hz => hL0 z hz
    exact memT x ((sup_le hK3 hL0W) x.2)
  · have h := card_pow_card_fixed_eq_card
      ((algebraMap (constantExtensionInClosure K2 p n) (galoisConstantCompositum K2 k y p n)).comp
        (algebraMap k3 (constantExtensionInClosure K2 p n)))
    rwa [hm', hN] at h

end KummerReductionSourceData
end G
end PadicSections
