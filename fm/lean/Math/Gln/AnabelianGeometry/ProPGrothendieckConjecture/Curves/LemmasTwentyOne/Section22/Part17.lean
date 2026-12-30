import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
theorem proPIsomorphismUniquelyGeometric_of : V.T2 → V.MultipleNearOrigin := by
  classical
  rintro - p K _ _ _ _ _ π hp p2 h0 h E ⟨a, b, c, d⟩ u w R cl lf ⟨rfl, ds, on⟩ mE
  have := Fact.mk hp
  let _ := ZMod.algebra K p
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at lf mE
  obtain ⟨mb, mc, md, mu, mw⟩ := mE
  let W : WeierstrassCurve.Affine E := ⟨0, ⟨b, mb⟩, 0, ⟨c, mc⟩, ⟨d, md⟩⟩
  have h1 : (W.baseChange K).a₁ = 0 := rfl
  have h3 : (W.baseChange K).a₃ = 0 := rfl
  have D : (W.baseChange K).Δ ≠ 0 := by
    have : (2 : K) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq K p])
    have e : WeierstrassCurve.Δ ⟨0, b, 0, c, d⟩ = 2 ^ 4 * Cubic.discr ⟨1, b, c, d⟩ := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, Cubic.discr]; ring
    exact e.trans_ne (mul_ne_zero (pow_ne_zero _ this) ds)
  have ns : ∀ {x y : K}, y ^ 2 = x ^ 3 + b * x ^ 2 + c * x + d → (W.baseChange K).Nonsingular x y := fun e =>
    (equation_iff_nonsingular_of_Δ_ne_zero D).1 ((equation_iff ..).2 (by rw [h1, h3, zero_mul, zero_mul, add_zero, add_zero]; exact e))
  have ev : ∀ x : K, (Cubic.toPoly ⟨1, b, c, d⟩).eval x = x ^ 3 + b * x ^ 2 + c * x + d := fun x => by simp [Cubic.toPoly]
  have s := ns (on.trans (ev u))
  obtain ⟨S, S1, SR, sb, sc, sd⟩ : ∃ S : ℝ, 1 ≤ S ∧ R ≤ S ∧ ‖b‖ ≤ S ∧ ‖c‖ ≤ S ∧ ‖d‖ ≤ S := ⟨max 1 (max R (max ‖b‖ (max ‖c‖ ‖d‖))), by simp⟩
  have r := one_pos.trans_le S1
  obtain ⟨G, g⟩ := exists_addSubgroup_pointsNearOrigin h1 h3 r sb (sc.trans (le_self_pow₀ S1 two_ne_zero)) (sd.trans (le_self_pow₀ S1 three_ne_zero))
  obtain ⟨u', ua, ul⟩ := ((mem_closure_iff_frequently.1 (cl mu)).and_eventually (eventually_add_or_neg_add_mem_pointsNearOrigin h1 h3 r s)).exists
  obtain ⟨w', q⟩ := IsAlgClosed.exists_pow_nat_eq (u' ^ 3 + b * u' ^ 2 + c * u' + d) two_pos
  let F := (Subfield.closure {π}).topologicalClosure
  have iu : IsIntegral F u' := by
    let _ := (Subfield.inclusion (Subfield.le_topologicalClosure (Subfield.closure {π}))).toAlgebra
    have : IsScalarTower (Subfield.closure {π}) F K := .of_algebraMap_eq fun _ => rfl
    exact (IsAlgebraic.isIntegral ua).tower_top
  have ib : IsIntegral F b := IsAlgebraic.isIntegral lf.1
  have ic : IsIntegral F c := IsAlgebraic.isIntegral lf.2.1
  have iw : IsIntegral F w' := .of_pow two_pos (q ▸ (((iu.pow 3).add (ib.mul (iu.pow 2))).add (ic.mul iu)).add (IsAlgebraic.isIntegral lf.2.2))
  let L := IntermediateField.adjoin F ({b, c, u', w'} : Set K)
  have : Module.Finite F L.toSubalgebra.toSubmodule := IntermediateField.finiteDimensional_adjoin (by simp [ib, ic, iu, iw])
  obtain ⟨T, t, hT⟩ := exists_isCompact_containing_bounded (p := p) h h0 L.toSubalgebra.toSubmodule S
  have mL : ∀ z ∈ ({b, c, u', w'} : Set K), z ∈ L.toSubfield := fun z m => IntermediateField.subset_adjoin _ _ m
  obtain ⟨M, M0, m⟩ := exists_nsmul_mem_of_isCompact h1 h3 r D g t (P := some _ _ (ns q)) fun n x y a e => hT x (nsmul_point_coords_mem_subfield h1 h3 L.toSubfield (mL b (by simp)) (mL c (by simp)) (mL _ (by simp)) (mL _ (by simp)) _ n _ _ _ e).1
  have m : M • some _ _ s ∈ G := by
    rcases ul _ (ns q) with o | o
    · simpa using sub_mem (nsmul_mem ((g _).2 o) M) m
    · simpa [-neg_some] using sub_mem (nsmul_mem ((g _).2 o) M) m
  refine ⟨M, M0, fun k _ => ?_⟩
  have s' : (W.baseChange E).Nonsingular ⟨u, mu⟩ ⟨w, mw⟩ := (baseChange_nonsingular W (f := Algebra.ofId E K) Subtype.val_injective ..).1 s
  obtain ⟨A, B, Q, κ, k0, o, e, H, n, y⟩ := exists_eval_add_eval_mul_eq_pow_mul_slope_poly E.subtype rfl rfl s' (M * k)
  obtain ⟨t, l, tE, tR, l0, o⟩ : ∃ t l : K, t ∈ E ∧ ‖t‖ * R < 1 ∧ l ≠ 0 ∧ Q.map E.subtype = C l * (1 - t • X) := by
    obtain rfl | ⟨x, y', a, e', rfl⟩ := o
    · exact ⟨0, 1, zero_mem _, by simp, one_ne_zero, by simp⟩
    have e := congrArg (Point.map (Algebra.ofId E K)) e'
    rw [map_nsmul, mul_nsmul] at e
    have z : S < ‖x.1‖ := (g _).1 (nsmul_mem m k) _ _ _ e
    have x0 := norm_pos_iff.1 (r.trans z)
    refine ⟨x.1⁻¹, -x.1, inv_mem x.2, by rw [norm_inv]; exact (inv_mul_lt_one₀ (r.trans z)).2 (SR.trans_lt z), neg_ne_zero.2 x0, ?_⟩
    rw [mul_sub, smul_eq_C_mul, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ x0]
    simp [sub_eq_add_neg, add_comm]
  refine ⟨A.map E.subtype, B.map E.subtype, t, fun j => by simp, tE, tR, ⟨.mk0 (κ.1 * l) (mul_ne_zero (by simpa using k0) l0), ?_⟩, H, n, fun x z a v => ?_⟩
  · have e := congrArg (Polynomial.map E.subtype) e
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_C, map_X, o] at e
    simp only [Units.val_mk0, Cubic.toPoly, C_1, one_mul]
    rw [smul_eq_C_mul, C_mul]
    exact Eq.trans (by rw [mul_assoc, mul_left_comm (C l)]; rfl) e.symm
  · rw [eval_map, eval_map]
    exact y x z (a.2.2.trans (ev x)) v
end ProPGrothendieck.CurveTowers.U
