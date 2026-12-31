import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Twist
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Restriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem exists_functionField_aut_of_closure_aut {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]
    (hB : IsBaseChangeFunctionField k L A F) (si : A ≃+* A)
    (hL : ∀ a : L, ∃ a' : L, si (algebraMap L A a) = algebraMap L A a')
    (hLs : ∀ a : L, ∃ a' : L, si.symm (algebraMap L A a) = algebraMap L A a')
    (hk : ∀ c : k, ∃ c' : k, si (algebraMap k A c) = algebraMap k A c')
    (hks : ∀ c : k, ∃ c' : k, si.symm (algebraMap k A c) = algebraMap k A c') :
    ∃ σF : F ≃+* F, (∀ a : A, σF (algebraMap A F a) = algebraMap A F (si a)) ∧
      ∃ σL : L ≃+* L, (∀ a : L, algebraMap L A (σL a) = si (algebraMap L A a)) ∧
        ∀ a : L, σF (algebraMap L F a) = algebraMap L F (σL a) := by
  obtain ⟨σL, hσL⟩ := exists_ringEquiv_restrict_of_mapsTo_range (algebraMap L A) si hL hLs
  obtain ⟨κ, hκ⟩ := exists_ringHom_restrict_of_mapsTo_range (algebraMap k A) si.toRingHom hk
  obtain ⟨κ', hκ'⟩ := exists_ringHom_restrict_of_mapsTo_range (algebraMap k A) si.symm.toRingHom hks
  have hσLs : ∀ x : L, algebraMap L A (σL.symm x) = si.symm (algebraMap L A x) := by
    intro x
    have := hσL (σL.symm x)
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, RingEquiv.symm_apply_apply]
  have hh : ∀ c : k, σL.toRingHom (algebraMap k L c) = algebraMap k L (κ c) := by
    intro c
    apply (algebraMap L A).injective
    change algebraMap L A (σL _) = _
    rw [hσL, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact (hκ c).symm
  have hh' : ∀ c : k, σL.symm.toRingHom (algebraMap k L c) = algebraMap k L (κ' c) := by
    intro c
    apply (algebraMap L A).injective
    change algebraMap L A (σL.symm _) = _
    rw [hσLs, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact (hκ' c).symm
  have hc : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c) :=
    hB.2.2.2.2.1
  have hd : ∀ (n : ℕ) (b : Fin n → L), LinearIndependent k b →
      ∀ x : Fin n → A, ∑ j, algebraMap A F (x j) * algebraMap L F (b j) = 0 → ∀ j, x j = 0 := by
    intro n b hb x hx
    exact Fintype.linearIndependent_iff.mp (hB.2.2.2.2.2.1 (Fin n) b hb) x
      (by simpa [Algebra.smul_def] using hx)
  have hK := pairListValue_twist_eq_zero (algebraMap A F) (algebraMap L F) hc hd si.toRingHom σL.toRingHom κ
    (fun c => (hκ c).symm) hh
  have hK' := pairListValue_twist_eq_zero (algebraMap A F) (algebraMap L F) hc hd si.symm.toRingHom
    σL.symm.toRingHom κ' (fun c => (hκ' c).symm) hh'
  obtain ⟨Φ, hΦA, hΦL⟩ := exists_pairListQuotientField_twist (algebraMap A F) (algebraMap L F) si σL hK hK'
  have hall : ∀ x : F, x ∈ PairListQuotientField (algebraMap A F) (algebraMap L F) := by
    intro x
    let K' := (PairListQuotientField (algebraMap A F) (algebraMap L F)).toIntermediateField
      (fun a => pairListQuotientField_A _ _ a)
    have hle : IntermediateField.adjoin A (Set.range (algebraMap L F)) ≤ K' :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨a, rfl⟩; exact pairListQuotientField_T _ _ a)
    rw [hB.2.2.2.2.2.2] at hle
    exact hle IntermediateField.mem_top
  let σF : F ≃+* F :=
    { toFun := fun x => (Φ ⟨x, hall x⟩ : F)
      invFun := fun y => (Φ.symm ⟨y, hall y⟩ : F)
      left_inv := fun x => by simp only [Subtype.coe_eta, RingEquiv.symm_apply_apply]
      right_inv := fun y => by simp only [Subtype.coe_eta, RingEquiv.apply_symm_apply]
      map_mul' := fun x y => by
        show (Φ (⟨x, hall x⟩ * ⟨y, hall y⟩) : F) = _
        rw [map_mul]; rfl
      map_add' := fun x y => by
        show (Φ (⟨x, hall x⟩ + ⟨y, hall y⟩) : F) = _
        rw [map_add]; rfl }
  refine ⟨σF, fun a => hΦA _ a rfl, σL, hσL, fun a => hΦL _ a rfl⟩

end G
end PadicSections
