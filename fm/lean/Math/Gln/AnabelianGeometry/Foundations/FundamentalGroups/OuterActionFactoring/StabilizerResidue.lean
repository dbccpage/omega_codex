import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.StabilizerStable

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem CRdFacRed_resEquiv {k A : Type} [Field k] [Field A] [Algebra k A] (O : ValuationSubring A)
    (hkO : ∀ c : k, algebraMap k A c ∈ O)
    (hres : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k A c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b) :
    ∃ e : k ≃+* IsLocalRing.ResidueField O, ∀ c (h : algebraMap k A c ∈ O),
      e c = IsLocalRing.residue O ⟨_, h⟩ := by
  let f : k →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp ((algebraMap k A).codRestrict O.toSubring hkO)
  have hf : Function.Bijective f := ⟨f.injective, fun b => by
    obtain ⟨c, h, hc⟩ := hres b; exact ⟨c, hc⟩⟩
  exact ⟨RingEquiv.ofBijective f hf, fun c h => by
    rw [RingEquiv.ofBijective_apply, RingHom.comp_apply]
    exact congrArg _ (Subtype.ext rfl)⟩

section FB
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
    {S : Set (HPlace k L)} {z : HPlace k L} {O : ValuationSubring A}
    [Algebra (IsLocalRing.ResidueField O) L] {G : GoodRed A O F L}
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (R : TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io)

theorem CRdFacRed_fixT (τ : RingAut (twT A F AA l (ConstantAndGenericPlaces k L A F S))) (hτT : ∀ y, τ (io y) = io y)
    (abar : twT k L A l (insert z S) ≃+* twT k L A l (insert z S))
    (hrb : ∀ b : R.B, ∃ h : τ b ∈ R.B, R.r ⟨τ b, h⟩ = abar (R.r b))
    (x : twT k L A l (insert z S)) (hx : ∃ y₀ : twT k L A l S, (y₀ : A) = (x : A)) :
    abar x = x := by
  obtain ⟨y₀, hy₀⟩ := hx
  obtain ⟨hm, hr⟩ := R.reduction_towerEmbedding y₀
  have hx : R.r ⟨io y₀, hm⟩ = x := Subtype.ext (hr.trans hy₀)
  obtain ⟨hm', hr'⟩ := hrb ⟨io y₀, hm⟩
  have e2 : (⟨τ (io y₀), hm'⟩ : R.B) = ⟨io y₀, hm⟩ := Subtype.ext (hτT y₀)
  rw [← hx, ← hr', e2]

theorem CRdFacRed_fixL (τ : RingAut (twT A F AA l (ConstantAndGenericPlaces k L A F S))) (hτT : ∀ y, τ (io y) = io y)
    (abar : twT k L A l (insert z S) ≃+* twT k L A l (insert z S))
    (hrb : ∀ b : R.B, ∃ h : τ b ∈ R.B, R.r ⟨τ b, h⟩ = abar (R.r b)) (a : L) :
    abar (algebraMap L _ a) = algebraMap L _ a := by
  apply CRdFacRed_fixT io R τ hτT abar hrb
  refine ⟨algebraMap L _ a, ?_⟩
  simp only [IntermediateField.coe_algebraMap_apply]

theorem CRdFacRed_inJ (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (a0 : towerGaloisGroup₂ k L A l (insert z S))
    (hfixT : ∀ x : twT k L A l (insert z S), (∃ y₀ : twT k L A l S, (y₀ : A) = (x : A)) → a0 x = x)
    (y : twT k L A l S) : R.red.symm a0 (io y) = io y := by
  have e1 : R.red (R.red.symm a0) = a0 := R.red.apply_symm_apply a0
  obtain ⟨y', hy'⟩ := CRdFacRed_ioStable io hio (R.red.symm a0) y
  rw [hy']
  obtain ⟨hm, hr⟩ := R.reduction_towerEmbedding y
  obtain ⟨hm', hr'⟩ := R.reduction_towerEmbedding y'
  obtain ⟨hj, hrj⟩ := R.red_r (R.red.symm a0) ⟨io y, hm⟩
  rw [e1] at hrj
  have e3 : (⟨R.red.symm a0 (io y), hj⟩ : R.B) = ⟨io y', hm'⟩ := Subtype.ext hy'
  rw [e3] at hrj
  have h2 : a0 (R.r ⟨io y, hm⟩) = R.r ⟨io y, hm⟩ := hfixT _ ⟨y, hr.symm⟩
  rw [h2] at hrj
  have : y' = y := Subtype.ext (hr'.symm.trans ((congrArg Subtype.val hrj).trans hr))
  rw [this]

theorem CRdFacRed_conj (a0 : towerGaloisGroup₂ k L A l (insert z S))
    (abar : twT k L A l (insert z S) ≃+* twT k L A l (insert z S)) (ha : ∀ x, a0 x = abar x)
    (g g' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (hc : twIsConj abar (R.red g) (R.red g')) :
    g' = R.red.symm a0 * g * (R.red.symm a0)⁻¹ := by
  apply R.red.injective
  rw [map_mul, map_mul, map_inv, R.red.apply_symm_apply]
  refine AlgEquiv.ext fun x => ?_
  rw [hc x, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha]
  congr 2
  rw [AlgEquiv.aut_inv]
  apply a0.injective
  rw [AlgEquiv.apply_symm_apply, ha, RingEquiv.apply_symm_apply]
end FB

theorem CRdFacRed_fromBar {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
    {S : Set (HPlace k L)} {z : HPlace k L} {O : ValuationSubring A}
    [Algebra (IsLocalRing.ResidueField O) L] {G : GoodRed A O F L}
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (R : TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io)
    (τ : RingAut (twT A F AA l (ConstantAndGenericPlaces k L A F S))) (hτT : ∀ y, τ (io y) = io y)
    (abar : twT k L A l (insert z S) ≃+* twT k L A l (insert z S))
    (hrb : ∀ b : R.B, ∃ h : τ b ∈ R.B, R.r ⟨τ b, h⟩ = abar (R.r b))
    (hcj : ∀ g g' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), twIsConj τ g g' →
      twIsConj abar (R.red g) (R.red g')) :
    ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧
      ∀ g g', twIsConj τ g g' → g' = j * g * j⁻¹ := by
  let a0 : towerGaloisGroup₂ k L A l (insert z S) :=
    AlgEquiv.ofRingEquiv (f := abar) (CRdFacRed_fixL io R τ hτT abar hrb)
  have ha : ∀ x, a0 x = abar x := fun x => rfl
  refine ⟨R.red.symm a0, CRdFacRed_inJ io R hio a0 (fun x hx => by
      rw [ha]; exact CRdFacRed_fixT io R τ hτT abar hrb x hx),
    fun g g' hgg => CRdFacRed_conj io R a0 abar ha g g' (hcj g g' hgg)⟩

end G
end PadicSections
