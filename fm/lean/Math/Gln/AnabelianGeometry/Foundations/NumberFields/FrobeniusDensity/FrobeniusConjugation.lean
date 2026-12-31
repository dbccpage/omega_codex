import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.SplittingRamificationStatement

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConjugation₂

variable {K : Type} [Field K]

theorem lt1 {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ x ∈ A ∧ (x = 0 ∨ x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    simp only [hx, false_or]
    exact lt_iff_le_not_ge

theorem valuation_apply_lt_one_iff_of_stable (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : ∀ a, g a ∈ w ↔ a ∈ w)
    (x : HE.Cl K) : w.valuation (g x) < 1 ↔ w.valuation x < 1 := by
  rw [lt1, lt1, hg, ← map_inv₀, hg]
  simp

theorem keep_inv (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : ∀ a, g a ∈ w ↔ a ∈ w) :
    ∀ a, g⁻¹ a ∈ w ↔ a ∈ w := by
  intro a
  rw [← hg (g⁻¹ a)]
  simp [AlgEquiv.aut_inv]

theorem valuation_act_lt_one_iff₂ (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) (y : HE.Cl K) :
    (HE.act σ w).valuation y < 1 ↔ w.valuation (σ⁻¹ y) < 1 := by
  rw [lt1, lt1]
  simp only [HE.act, ValuationSubring.mem_comap, AlgEquiv.aut_inv]
  simp

theorem below_act (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) :
    HE.below (HE.act σ w) = HE.below w := by
  ext x
  simp [HE.below, HE.act, ValuationSubring.mem_comap]

theorem act_ne_top (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) :
    HE.act σ w ≠ ⊤ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro a _
  have : σ a ∈ HE.act σ w := h ▸ trivial
  simpa [HE.act, ValuationSubring.mem_comap] using this

end FrobeniusConjugation₂
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusConjugation₂

variable {K : Type} [Field K]

theorem frob_conj (σ g : HE.GK K) (w : ValuationSubring (HE.Cl K)) (h : HE.FrobAt g w) :
    HE.FrobAt (σ * g * σ⁻¹) (HE.act σ w) := by
  obtain ⟨h1, h2⟩ := h
  have hm : ∀ a, a ∈ HE.act σ w ↔ σ⁻¹ a ∈ w := by
    intro a; simp [HE.act, ValuationSubring.mem_comap, AlgEquiv.aut_inv]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [hm, hm]
    simp only [AlgEquiv.mul_apply]
    rw [show σ⁻¹ (σ (g (σ⁻¹ a))) = g (σ⁻¹ a) by simp [AlgEquiv.aut_inv]]
    exact h1 _
  · have hc : Nat.card (IsLocalRing.ResidueField (HE.below (HE.act σ w))) =
        Nat.card (IsLocalRing.ResidueField (HE.below w)) :=
      congrArg (fun v : ValuationSubring K => Nat.card (IsLocalRing.ResidueField v)) (below_act σ w)
    rw [valuation_act_lt_one_iff₂, hc]
    simp only [AlgEquiv.mul_apply, map_sub, map_pow]
    rw [show σ⁻¹ (σ (g (σ⁻¹ a))) = g (σ⁻¹ a) by simp [AlgEquiv.aut_inv]]
    exact h2 _ ((hm a).1 ha)

theorem frob_div (g h : HE.GK K) (w : ValuationSubring (HE.Cl K)) (hg : HE.FrobAt g w)
    (hh : HE.FrobAt h w) : HE.InertAt (g⁻¹ * h) w := by
  have gi := keep_inv w g hg.1
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · simp only [AlgEquiv.mul_apply]
    rw [gi, hh.1]
  · have e1 := hg.2 a ha
    have e2 := hh.2 a ha
    have e3 : w.valuation (h a - g a) < 1 := by
      have : h a - g a = (h a - a ^ Nat.card (IsLocalRing.ResidueField (HE.below w))) -
          (g a - a ^ Nat.card (IsLocalRing.ResidueField (HE.below w))) := by ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt e2 e1)
    have e4 : g⁻¹ (h a - g a) = (g⁻¹ * h) a - a := by
      simp [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    rw [← e4, valuation_apply_lt_one_iff_of_stable w _ gi]
    exact e3

end FrobeniusConjugation₂
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusConjugation₂

theorem card_comap_equiv {F F' : Type} [Field F] [Field F'] (e : F ≃+* F')
    (v : ValuationSubring F') :
    Nat.card (IsLocalRing.ResidueField (v.comap (e : F →+* F'))) =
      Nat.card (IsLocalRing.ResidueField v) := by
  let s : ↥(v.comap (e : F →+* F')) ≃+* ↥v :=
    { toFun := fun x => ⟨e x, ValuationSubring.mem_comap.1 x.2⟩
      invFun := fun y => ⟨e.symm y, ValuationSubring.mem_comap.2 (by simpa using y.2)⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun x y => by ext; simp
      map_add' := fun x y => by ext; simp }
  exact Nat.card_congr (IsLocalRing.ResidueField.mapEquiv s).toEquiv

variable {K : Type} [Field K] [NumberField K]

theorem card_top (w : ValuationSubring (HE.Cl K)) :
    Nat.card (IsLocalRing.ResidueField (w.comap (algebraMap
      (IntermediateField.fixedField (⊤ : Subgroup (HE.GK K))) (HE.Cl K)))) =
    Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
  set M := IntermediateField.fixedField (⊤ : Subgroup (HE.GK K))
  have hs : Function.Surjective (algebraMap K M) := by
    intro m
    have hm : (m : HE.Cl K) ∈ (⊥ : IntermediateField K (HE.Cl K)) := by
      rw [← InfiniteGalois.fixedField_bot]; exact m.2
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hm
    exact ⟨k, Subtype.ext hk⟩
  let e : K ≃+* M := RingEquiv.ofBijective (algebraMap K M) ⟨(algebraMap K M).injective, hs⟩
  have hb : HE.below w = (w.comap (algebraMap M (HE.Cl K))).comap (e : K →+* M) := by
    ext x
    simp [HE.below, ValuationSubring.mem_comap, e]
    rfl
  rw [← card_comap_equiv e]
  exact (congrArg (fun v : ValuationSubring K => Nat.card (IsLocalRing.ResidueField v)) hb).symm

theorem frobAt_of_rel (g : HE.GK K) (w : ValuationSubring (HE.Cl K))
    (h : Nf0Spl.FrobRel ⊤ g w) : HE.FrobAt g w := by
  refine ⟨h.1, fun a ha => ?_⟩
  have := h.2 a ha
  rwa [card_top] at this

end FrobeniusConjugation₂
end G
end PadicSections
