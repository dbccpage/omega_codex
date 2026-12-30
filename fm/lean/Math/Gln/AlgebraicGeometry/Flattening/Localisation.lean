import Gln.AlgebraicGeometry.Flattening.Saturation

open scoped nonZeroDivisors TensorProduct
open MvPolynomial

universe u

namespace FlatteningTheory

namespace Loc

variable {n r : ℕ} {A : Type u} [CommRing A]

lemma loc (hBC : RowBC.{u}) (d : A) (L : Sub n r A) :
    ∃ q : (Fr n r A ⧸ L) →ₗ[A]
      (Fr n r (Localization.Away d) ⧸ bc (algebraMap A (Localization.Away d)) L),
    IsLocalizedModule (Submonoid.powers d) q ∧ ∀ w, q (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (fmap (algebraMap A (Localization.Away d)) w) := by
  obtain ⟨q, hq, h⟩ := hBC n r A (Localization.Away d) L
  exact ⟨q, (isLocalizedModule_iff_isBaseChange _ (Localization.Away d) q).2 hq, h⟩

lemma mem_iff (hBC : RowBC.{u}) (L : Sub n r A) (d : A) (w : Fr n r A) :
    fmap (algebraMap A (Localization.Away d)) w ∈ bc (algebraMap A (Localization.Away d)) L ↔
      ∃ k : ℕ, d ^ k • w ∈ L := by
  obtain ⟨q, hq, h⟩ := loc hBC d L
  rw [← Submodule.Quotient.mk_eq_zero, ← h, IsLocalizedModule.eq_zero_iff (Submonoid.powers d)]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hk⟩
    exact ⟨k, (Submodule.Quotient.mk_eq_zero _).1 hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨_, k, rfl⟩, (Submodule.Quotient.mk_eq_zero _).2 hk⟩

lemma surj (hBC : RowBC.{u}) (d : A) (v : Fr n r (Localization.Away d)) :
    ∃ (k : ℕ) (w : Fr n r A),
      algebraMap A (Localization.Away d) d ^ k • v = fmap (algebraMap A _) w := by
  obtain ⟨q, hq, h⟩ := loc hBC d (⊥ : Sub n r A)
  obtain ⟨⟨m, _, k, rfl⟩, e⟩ := IsLocalizedModule.surj (Submonoid.powers d) q
    (Submodule.Quotient.mk v)
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  refine ⟨k, w, ?_⟩
  have hb : bc (algebraMap A (Localization.Away d)) (⊥ : Sub n r A) ≤ ⊥ :=
    baseChange_le_iff₂.2 fun w hw => by rw [(Submodule.mem_bot _).1 hw, fmap_zero]; exact zero_mem _
  have e' : Submodule.Quotient.mk (d ^ k • v) = _ := e.trans (h w)
  rw [← map_pow, algebraMap_smul, ← sub_eq_zero]
  exact hb ((Submodule.Quotient.eq _).1 e')

lemma fg_sub {O : Type u} [CommRing O] (φ : A →+* O) {L : Sub n r A} (h : (bc φ L).FG) :
    ∃ L' : Sub n r A, L'.FG ∧ L' ≤ L ∧ bc φ L = bc φ L' := by
  classical
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 h
  obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
  refine ⟨Submodule.span _ t, ⟨t, rfl⟩, Submodule.span_le.2 ht, ?_⟩
  rw [baseChange_span₂, ← Finset.coe_image]; exact e

end Loc

theorem rowLoc (hBC : RowBC.{u}) : RowLoc.{u} := by
  intro n r A _ L
  refine ⟨Loc.mem_iff hBC L, Loc.surj hBC, fun T hT H => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, e⟩ := (Ideal.span_eq_top_iff_finite T).1 hT
    choose N hN using fun d : s => Loc.fg_sub _ (H d (hs d.2)).1
    have : L = ⨆ d, N d := by
      refine le_antisymm (fun w hw => ?_) (iSup_le fun d => (hN d).2.1)
      refine Submodule.mem_of_span_eq_top_of_smul_pow_mem ((⨆ d, N d).restrictScalars A) s e w
        fun d => ?_
      obtain ⟨k, hk⟩ := (Loc.mem_iff hBC (N d) d w).1 ((hN d).2.2 ▸ freeMap_mem_baseChange _ hw)
      exact ⟨k, le_iSup N d hk⟩
    rw [this]
    exact Submodule.fg_iSup _ fun d => (hN d).1
  · choose q hq _ using fun d : T => Loc.loc hBC d.1 L
    refine Module.flat_of_isLocalized_span A _ T hT _ q fun d => ?_
    have : Module.Flat (Localization.Away d.1) _ := (H d d.2).2
    exact Module.Flat.trans A (Localization.Away d.1) _

end FlatteningTheory
