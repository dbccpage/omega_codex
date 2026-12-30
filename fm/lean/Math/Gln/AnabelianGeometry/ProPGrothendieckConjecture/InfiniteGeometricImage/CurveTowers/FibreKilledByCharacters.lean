import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CurveTowers.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Steps.Part05

noncomputable section
namespace ProPGrothendieck.SO.CurveTowers₂
open IntermediateField ProPGrothendieck.IR
theorem curveImpliesPadicHomsKillFibre_of (ab : SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic) : CurveImpliesPadicHomsKillFibre := by
  intro p _ K _ _ p2 fg Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF _ _ _ _ _ πk _ g a b _ _
  rintro ⟨F', _, _, _, M, θ, i, mc, ic, is, -, iθ⟩ U f cf u ⟨y, hy⟩
  subst hF
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have pF := W.field_condition_adjoin A ((SingleIrreducibleLayer.closureStatement_holds K).1 fg)
  generalize adjoin K (A : Set Ω) = F at *
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := mc.2.2.2.1
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
  have := isGalois_of_isAlgClosed_of_charZero M
  have oH : IsOpen ((U.1.comap i : Subgroup _) : Set (F' ≃ₐ[M] F')) := U.isOpen'.preimage ic
  let H : ClosedSubgroup (F' ≃ₐ[M] F') := ⟨U.1.comap i, (U.1.comap i).isClosed_of_isOpen oH⟩
  have v := InfiniteGalois.fixingSubgroup_fixedField H
  have fd := (InfiniteGalois.isOpen_iff_finite (fixedField H.1)).1 (by rw [v]; exact oH)
  generalize fixedField H.1 = L at v fd
  obtain ⟨B, rfl⟩ := mc.1
  have pL := (SingleIrreducibleLayer.closureStatement_holds _).2 (W.field_condition_adjoin B pF) L fd
  have : IsAlgClosure L F' := ⟨inferInstance, inferInstance⟩
  obtain ⟨x, cx, hx⟩ := W.exists_continuous_hom_units_isOfFinOrder_imp p
  let r : (F' ≃ₐ[L] F') →* _ := .mk' (·.restrictScalars (adjoin F (B : Set F'))) fun _ _ => rfl
  let φ : (F' ≃ₐ[L] F') →* U := (i.comp r).codRestrict U fun σ => (v.le σ.commutes : r σ ∈ H.1)
  obtain ⟨s, e⟩ := is (j y)
  have m : s ∈ Ge (adjoin F (B : Set F')) := (mem_Ge_iff_fixes_algebraic _ _).2 fun z o => by
    obtain ⟨c, rfl⟩ := o.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) θ
    exact (iθ s c).symm.trans (by rw [e, show π (j y) = 1 from πk.ge ⟨y, rfl⟩]; rfl)
  have w : s ∈ H.1 := show i s ∈ U from e ▸ hy ▸ u.2
  have := ab p L F' ⟨x.comp (f.comp φ), cx.comp (cf.comp ((ic.comp (continuous_galois_monoidHom_of_apply_eq r fun _ _ => rfl)).subtype_mk _))⟩ p2 pL.1 pL
    (.ofRingEquiv (f := s.toRingEquiv) (v.ge w)) fun z o => (mem_Ge_iff_fixes_algebraic _ _).1 m z (o.tower_top F)
  exact (congrArg f (Subtype.ext (hy.symm.trans e.symm))).trans (hx _ this)
end ProPGrothendieck.SO.CurveTowers₂
