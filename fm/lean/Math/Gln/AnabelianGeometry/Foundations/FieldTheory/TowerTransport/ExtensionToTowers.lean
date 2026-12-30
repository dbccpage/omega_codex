import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.DefiningFamily
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.Main

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

theorem apply_mem_sgT_of_semilinear {k L A LN AN : Type} [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A] [Field LN]
    [Field AN] [Algebra k LN] [Algebra LN AN] (Si : Set ℕ) (S0 : Set (HPlace k L)) (S0' : Set (HPlace k LN))
    (thL : L ≃+* LN) (Φ : A ≃+* AN) (hΦ : ∀ y, Φ (algebraMap L A y) = algebraMap LN AN (thL y))
    (hk : ∀ x : k, ∃ y : k, thL (algebraMap k L x) = algebraMap k LN y)
    (hS : ∀ V ∈ S0, ∃ V' ∈ S0', V'.1 = V.1.comap thL.symm.toRingHom) :
    ∀ a ∈ sgT k L A Si S0, Φ a ∈ sgT k LN AN Si S0' := by
  intro a ha
  have hle : sgT k L A Si S0 ≤ intermediateFieldImageRingEquiv₂ thL.symm Φ.symm (galConjMulEquiv_symm thL Φ hΦ) (sgT k LN AN Si S0') := by
    unfold sgT
    refine iSup_le fun E x hx => ?_
    have hE' := intermediateFieldImage_mem_definingFamily Si S0 S0' thL Φ hΦ hk hS E.1 E.2
    have hle2 : intermediateFieldImageRingEquiv₂ thL Φ hΦ E.1 ≤ ⨆ E : {E : IntermediateField LN AN // FiniteDimensional LN E ∧
        IsGalois LN E ∧ IsSigmaNumber Si (Module.finrank LN E) ∧ twUnramOff k LN AN S0' E}, E.1 :=
      le_iSup_of_le ⟨_, hE'⟩ le_rfl
    rw [mem_intermediateFieldImage_iff]
    apply hle2
    rw [mem_intermediateFieldImage_iff, RingEquiv.symm_symm, RingEquiv.symm_apply_apply]
    exact hx
  exact (mem_intermediateFieldImage_iff _ _ _ _ a).1 (hle ha)

theorem curveIsoExtendsToTowers_holds : CurveIsoExtendsToTowers := by
  intro K _ n g Si L A _ _ _ _ S hCv LN AN _ _ _ _ SN hCN thL hk hS
  have : IsAlgClosure L A := ⟨hCv.2.2.2.2.1, hCv.2.2.2.2.2⟩
  have : IsAlgClosure LN AN := ⟨hCN.2.2.2.2.1, hCN.2.2.2.2.2⟩
  let Φ : A ≃+* AN := IsAlgClosure.equivOfEquiv A AN thL
  have hΦ : ∀ y, Φ (algebraMap L A y) = algebraMap LN AN (thL y) :=
    IsAlgClosure.equivOfEquiv_algebraMap A AN thL
  have hΦs := galConjMulEquiv_symm thL Φ hΦ
  have hkS : ∀ x : HE.Cl K, ∃ y : HE.Cl K, thL.symm (algebraMap _ LN x) = algebraMap _ L y := by
    intro x
    obtain ⟨z, hz⟩ := hk.2 x
    exact ⟨z, by rw [← hz, RingEquiv.symm_apply_apply]⟩
  have hfw := apply_mem_sgT_of_semilinear Si (Set.range S) (Set.range SN) thL Φ hΦ hk.1 (by
    rintro _ ⟨i, rfl⟩
    exact ⟨SN i, ⟨i, rfl⟩, hS i⟩)
  have hbw := apply_mem_sgT_of_semilinear Si (Set.range SN) (Set.range S) thL.symm Φ.symm hΦs hkS (by
    rintro _ ⟨i, rfl⟩
    refine ⟨S i, ⟨i, rfl⟩, ?_⟩
    rw [hS i]
    ext x
    simp [ValuationSubring.mem_comap])
  refine ⟨{ toFun := fun a => ⟨Φ a, hfw a a.2⟩
            invFun := fun b => ⟨Φ.symm b, hbw b b.2⟩
            left_inv := fun a => Subtype.ext (Φ.symm_apply_apply a.1)
            right_inv := fun b => Subtype.ext (Φ.apply_symm_apply b.1)
            map_mul' := fun a b => Subtype.ext (map_mul Φ a.1 b.1)
            map_add' := fun a b => Subtype.ext (map_add Φ a.1 b.1) }, fun y => Subtype.ext (hΦ y)⟩

end ProSigmaTower
end G
end PadicSections
