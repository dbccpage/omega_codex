import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F Polynomial IntermediateField Module
open AbsoluteGrothendieck.L0 (Qb)
theorem extensionAuxiliaryStatement_holds : ExtensionAuxiliaryStatement := by
  intro p _ Ω _ _ M x _ cv dx
  obtain ⟨xM, tr, h⟩ := dx
  have := cv.2.2.2.1
  have td : Algebra.trdeg (Qb p) Ω = 1 := by
    rw [← trdeg_add_eq (Qb p) M (A := Ω), trdeg_eq_zero (R := M), add_zero]
    exact cv.2.1
  have al : Algebra.IsAlgebraic (Qb p)⟮x⟯ Ω := by
    have i : AlgebraicIndependent (Qb p) ![x] := algebraicIndependent_unique_type_iff.2 tr
    have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [td])).isAlgebraic_field
    rwa [show Set.range ![x] = {x} by simp] at b
  obtain ⟨v, hv, hc, v1, v2⟩ := CurveTowers.M.cm_abs tr al
  obtain ⟨D, d1⟩ := PadicSimpsonCocycles.exists_derivation_apply_eq_one₂ tr al
  have hG : ∀ c : Qb p, v (x - algebraMap _ Ω c) = max 1 ‖c‖ := fun c => by
    rcases le_or_gt ‖c‖ 1 with o | o
    · rw [max_eq_left o]
      refine le_antisymm (abv_sub_le_of_le_of_le hv v1.le ((hc _).trans_le o)) (not_lt.1 fun l => ?_)
      have := v2 (X - C c) (by simpa using l) 1
      simp [coeff_X] at this
    · rw [max_eq_right o.le, v.map_sub, ← hc]
      exact abv_eq_of_abv_sub_lt₂ hv (by rw [sub_sub_cancel_left, v.map_neg, hc]; exact v1.le.trans_lt o)
  obtain ⟨⟨b, vb, ob⟩, h2, h3⟩ := h v hv hc hG
  refine ⟨v, hv, hc, D, x, d1, ?_, h2, h3⟩
  have g c : 1 ≤ v (x - algebraMap (Qb p) _ c) := hG c ▸ le_max_left _ _
  have sm : IsSmoothWithCoordinate v D (Qb p)⟮x⟯ x := CurveTowers.U.sm_adjoin_of_dense_rational_field hv hc hG rfl ∅ (fun N _ a m ε o => ⟨a, m, by simpa⟩) (d1 ▸ one_ne_zero) fun a m => ⟨SO.G.d0_ind (fun a => D a ∈ (Qb p)⟮x⟯) (fun c => by simp)
    (fun c => by simp [d1]) (fun a b x y => by rw [MulMemClass.coe_mul, D.leibniz]; exact add_mem (mul_mem a.2 y) (mul_mem b.2 x))
    (fun a x => by rw [IntermediateField.coe_inv, D.leibniz_inv]; exact mul_mem (neg_mem (pow_mem (inv_mem a.2) _)) x) ⟨a, m⟩, CurveTowers.U.abv_deriv_le_abv_mul_abv_deriv hv g m⟩
  have le : (Qb p)⟮x⟯ ≤ M := adjoin_simple_le_iff.2 xM
  let b' : Fin (relfinrank (Qb p)⟮x⟯ M) → extendScalars le := fun i => ⟨(b i).1, (b i).2⟩
  have rp : ∀ a : extendScalars le, ∃ r : _ → (Qb p)⟮x⟯, a = ∑ i, r i • b' i ^ p ∧ ∀ i, v (r i) ≤ v a := fun a => by
    obtain ⟨r, e, o⟩ := ob a.1 a.2
    refine ⟨r, Subtype.ext (e.trans ?_), o⟩
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  let β := basisOfTopLeSpanOfCardEqFinrank (fun i => b' i ^ p) (fun a _ => by
    obtain ⟨r, e, -⟩ := rp a
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) (by rw [Fintype.card_fin, relfinrank_eq_finrank_of_le le])
  have hb : ∀ j, β j = b' j ^ p := fun j => by simp [β]
  have := smooth_restrictScalars_of_orthonormal hv hc (extendScalars le) b' β vb hb (fun a j => by
    obtain ⟨r, e, o⟩ := rp a
    simp only [← hb] at e
    have q : ⇑(β.repr a) = r := by rw [e]; exact β.repr_sum_self r
    rw [q]
    exact o j) sm
  rwa [extendScalars_restrictScalars] at this
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
