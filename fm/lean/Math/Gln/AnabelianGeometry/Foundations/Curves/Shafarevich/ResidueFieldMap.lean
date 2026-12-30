import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.Statement
namespace PadicSections.G.ResidueLiftLayer

theorem nonempty_place_of_isFunField₃ {k F : Type} [Field k] [Field F] [Algebra k F]
    (h : PadicSections.B.IsFunField k F) : Nonempty (PadicSections.B.HPlace k F) := by
  obtain ⟨x, hx, -⟩ := h.2.1
  let R : Subring F := (algebraMap k F).range
  have hxR : x ∉ R := by
    rintro ⟨c, rfl⟩
    exact hx (isAlgebraic_algebraMap c)
  letI : Algebra k R := (algebraMap k F).rangeRestrict.toAlgebra
  have : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral k R := ⟨fun ⟨_, c, rfl⟩ => by
    have : (⟨algebraMap k F c, c, rfl⟩ : R) = algebraMap k R c := rfl
    rw [this]; exact isIntegral_algebraMap⟩
  have : IsIntegrallyClosedIn R F := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨Subtype.val_injective, fun {y} hy => ?_⟩
    have hyk : IsIntegral k y := isIntegral_trans (R := k) (A := R) y hy
    obtain ⟨c, hc⟩ := h.2.2 y hyk.isAlgebraic
    exact ⟨⟨algebraMap k F c, c, rfl⟩, hc⟩
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  refine ⟨⟨V, fun c => hRV ⟨c, rfl⟩, fun hT => hxV ?_⟩⟩
  rw [hT]; trivial

theorem finite_in_layer {L M : Type} [Field L] [Field M] [Algebra L M] [IsGalois L M]
    (s : Finset M) : ∃ N : IntermediateField L M, FiniteDimensional L N ∧ IsGalois L N ∧
      ∀ x ∈ s, x ∈ N := by
  let K := IntermediateField.adjoin L (s : Set M)
  have : FiniteDimensional L K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsIntegral.isIntegral (R := L) x))
  refine ⟨IntermediateField.normalClosure L K M, inferInstance, inferInstance, fun x hx => ?_⟩
  exact IntermediateField.le_normalClosure K (IntermediateField.subset_adjoin L _ hx)

open IsLocalRing

theorem lt_one_iff {F : Type} [Field F] (B : ValuationSubring F) (x : F) :
    B.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ B) := by
  by_cases h0 : x = 0
  · simp [h0]
  · simp only [h0, false_or]
    rw [← B.valuation_le_one_iff, map_inv₀, inv_le_one₀ (B.valuation.pos_iff.2 h0), not_le]

theorem lt_one_iff_of {F F' : Type} [Field F] [Field F'] (A : ValuationSubring F)
    (B : ValuationSubring F') (e : F →+* F') (hB : ∀ a, e a ∈ B ↔ a ∈ A) (a : F) :
    B.valuation (e a) < 1 ↔ A.valuation a < 1 := by
  rw [lt_one_iff B, lt_one_iff A, ← map_inv₀, hB, map_eq_zero]

theorem residue_eq_zero_iff' {F : Type} [Field F] (B : ValuationSubring F) (x : B) :
    residue B x = 0 ↔ B.valuation (x : F) < 1 := by
  rw [residue_eq_zero_iff, ← B.valuation_lt_one_iff]

noncomputable def resLift {F F' Fb : Type} [Field F] [Field F'] [Field Fb] (A : ValuationSubring F)
    (res : A →+* Fb) (hs : Function.Surjective res) (hk : ∀ a, res a = 0 ↔ A.valuation (a : F) < 1)
    (e : F →+* F') (B : ValuationSubring F') (hB : ∀ a, e a ∈ B ↔ a ∈ A) : Fb →+* ResidueField B :=
  res.liftOfSurjective hs ⟨(residue B).comp
    { toFun := fun a => ⟨e (a : F), (hB (a : F)).2 a.2⟩
      map_one' := Subtype.ext (map_one e)
      map_mul' := fun x y => Subtype.ext (map_mul e (x : F) y)
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun x y => Subtype.ext (map_add e (x : F) y) }, fun a ha => by
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, residue_eq_zero_iff']
    exact (lt_one_iff_of A B e hB (a : F)).2 ((hk a).1 ha)⟩

theorem resLift_spec {F F' Fb : Type} [Field F] [Field F'] [Field Fb] (A : ValuationSubring F)
    (res : A →+* Fb) (hs : Function.Surjective res) (hk : ∀ a, res a = 0 ↔ A.valuation (a : F) < 1)
    (e : F →+* F') (B : ValuationSubring F') (hB : ∀ a, e a ∈ B ↔ a ∈ A) (a : A) :
    resLift A res hs hk e B hB (res a) = residue B ⟨e (a : F), (hB (a : F)).2 a.2⟩ :=
  RingHom.liftOfSurjective_comp_apply res hs _ a

end PadicSections.G.ResidueLiftLayer
