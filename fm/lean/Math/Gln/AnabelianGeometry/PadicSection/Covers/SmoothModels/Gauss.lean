import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part26

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open Polynomial IntermediateField ProPGrothendieck ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.MotivicMarkedExtensions.T1.K

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω]
  {L : IntermediateField (PadicAlgCl p) Ω} {x : Ω} {v : AbsoluteValue Ω ℝ}
  {D : Derivation (PadicAlgCl p) Ω Ω}

variable (p) in
structure IsGaussNorm (v : AbsoluteValue Ω ℝ) (x : Ω) : Prop where
  isNonarchimedean : IsNonarchimedean v
  algebraMap_eq : ∀ c : PadicAlgCl p, v (algebraMap _ Ω c) = ‖c‖
  self_eq : v x = 1
  one_le : ∀ P : (PadicAlgCl p)[X], P.Monic → 1 ≤ v (aeval x P)

theorem IsGaussNorm.sub_eq (h : IsGaussNorm p v x) (c : PadicAlgCl p) :
    v (x - algebraMap _ Ω c) = max 1 ‖c‖ := by
  have hc : v (-algebraMap _ Ω c) = ‖c‖ := by rw [v.map_neg, h.algebraMap_eq]
  rcases eq_or_ne 1 ‖c‖ with e | e
  · refine le_antisymm ?_ (by simpa [← e] using h.one_le _ (monic_X_sub_C c))
    rw [sub_eq_add_neg, ← hc, ← h.self_eq]
    exact h.isNonarchimedean _ _
  · rw [← hc, ← h.self_eq] at e ⊢
    rw [sub_eq_add_neg]
    generalize -algebraMap (PadicAlgCl p) Ω c = y at e ⊢
    have h₁ := h.isNonarchimedean (x + y) (-y)
    have h₂ := h.isNonarchimedean (-x) (x + y)
    rw [add_neg_cancel_right, v.map_neg, le_max_iff] at h₁
    rw [neg_add_cancel_left, v.map_neg, le_max_iff] at h₂
    refine le_antisymm (h.isNonarchimedean _ _) (max_le ?_ ?_) <;>
      rcases e.lt_or_gt with e | e <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> linarith

theorem IsGaussNorm.smooth_line (h : IsGaussNorm p v x) (hD : D x = 1) :
    IsSmoothWithCoordinate v D (PadicAlgCl p)⟮x⟯ x := by
  refine CurveTowers.U.sm_adjoin_of_dense_rational_field h.isNonarchimedean h.algebraMap_eq h.sub_eq rfl ∅
    (fun N _ a ha ε hε => ⟨a, ha, by simpa⟩) (hD ▸ one_ne_zero) fun a ha =>
    ⟨?_, CurveTowers.U.abv_deriv_le_abv_mul_abv_deriv h.isNonarchimedean (fun c => h.sub_eq c ▸ le_max_left _ _) ha⟩
  induction ha using adjoin_induction with
  | mem a ha => rw [ha, hD]; exact one_mem _
  | algebraMap c => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | inv a h ha => rw [D.leibniz_inv]; exact mul_mem (neg_mem (pow_mem (inv_mem h) _)) ha
  | mul a b h h' ha hb => rw [D.leibniz]; exact add_mem (mul_mem h hb) (mul_mem h' ha)

theorem IsGaussNorm.smooth (h : IsGaussNorm p v x) (hD : D x = 1) (hx : x ∈ L) (hb : PowersOrthonormalBasis L v x) :
    IsSmoothWithCoordinate v D L x := by
  obtain ⟨b, hb, hspan⟩ := hb
  have le : (PadicAlgCl p)⟮x⟯ ≤ L := adjoin_simple_le_iff.2 hx
  let u : Fin (relfinrank (PadicAlgCl p)⟮x⟯ L) → extendScalars le := fun i => ⟨(b i).1, (b i).2⟩
  have expand (a : extendScalars le) :
      ∃ r : _ → (PadicAlgCl p)⟮x⟯, a = ∑ i, r i • u i ^ p ∧ ∀ i, v (r i) ≤ v a := by
    obtain ⟨r, e, hr⟩ := hspan a.1 a.2
    refine ⟨r, Subtype.ext (e.trans ?_), hr⟩
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  let β := basisOfTopLeSpanOfCardEqFinrank (fun i => u i ^ p)
    (fun a _ => (Submodule.mem_span_range_iff_exists_fun _).2 ((expand a).imp fun _ h => h.1.symm))
    (by rw [Fintype.card_fin, relfinrank_eq_finrank_of_le le])
  have hβ (j) : β j = u j ^ p := by simp [β]
  rw [← extendScalars_restrictScalars le]
  refine smooth_restrictScalars_of_orthonormal h.isNonarchimedean h.algebraMap_eq _ u β hb hβ (fun a j => ?_) (h.smooth_line hD)
  obtain ⟨r, e, hr⟩ := expand a
  simp only [← hβ] at e
  rw [show ⇑(β.repr a) = r by rw [e]; exact β.repr_sum_self r]
  exact hr j

theorem exists_isGaussNorm (hL : Cv L ∅) (hx : Transcendental (PadicAlgCl p) x) :
    ∃ (v : AbsoluteValue Ω ℝ) (D : Derivation (PadicAlgCl p) Ω Ω), IsGaussNorm p v x ∧ D x = 1 := by
  have := hL.2.2.2.1
  have := (faithfulSMul_iff_algebraMap_injective (PadicAlgCl p) L).2 (RingHom.injective _)
  have := (faithfulSMul_iff_algebraMap_injective L Ω).2 Subtype.val_injective
  have hdeg : Algebra.trdeg (PadicAlgCl p) Ω = 1 := by
    rw [← trdeg_add_eq (PadicAlgCl p) L (A := Ω), trdeg_eq_zero (R := L), add_zero]
    exact hL.2.1
  have hind : AlgebraicIndependent (PadicAlgCl p) ![x] := algebraicIndependent_unique_type_iff.2 hx
  have halg := (hind.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [hdeg])).isAlgebraic_field
  rw [show Set.range ![x] = {x} by simp] at halg
  obtain ⟨v, hv, hc, h1, hlt⟩ := CurveTowers.M.cm_abs hx halg
  obtain ⟨D, hD⟩ := PadicSimpsonCocycles.exists_derivation_apply_eq_one₂ hx halg
  exact ⟨v, D, ⟨hv, hc, h1, fun P hP => not_lt.1 fun h => by simpa [hP] using hlt P h P.natDegree⟩, hD⟩

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
