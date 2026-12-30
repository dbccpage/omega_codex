import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.PlaceSeparation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.AffineModel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}

section
open MvPolynomial
variable {J : Type} (u : J → M.F)

theorem aff_ev (P : M.FunctionFieldPlace) (hP : ∀ j, u j ∈ P.1) (p : MvPolynomial J k) :
    aeval u p ∈ P.1 ∧ CoordinatisedFunctionField.ev P (aeval u p) = aeval (fun j => CoordinatisedFunctionField.ev P (u j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact ⟨const_mem_place₂ P a, place_ev_const P a⟩
  | add p q hp hq => simp only [map_add]; exact ⟨add_mem hp.1 hq.1, by rw [place_ev_add₂ P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p j hp => simp only [map_mul, aeval_X]; exact ⟨mul_mem hp.1 (hP j), by rw [place_ev_mul₂ P hp.1 (hP j), hp.2]⟩

theorem aff_pt (j₀ : J) (h0 : u j₀ = M.x) (z : J → k) (hz : ∀ p : MvPolynomial J k, aeval u p = 0 → aeval z p = 0) :
    ∃ P : M.FunctionFieldPlace, ∀ j, u j ∈ P.1 ∧ CoordinatisedFunctionField.ev P (u j) = z j := by
  let θ : MvPolynomial J k →+* M.F := (aeval (R := k) u).toRingHom
  let I : Ideal θ.range := (RingHom.ker (aeval (R := k) z).toRingHom).map θ.rangeRestrict
  have hI : I ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    intro h
    obtain ⟨p, hp, h1⟩ := (Ideal.mem_map_iff_of_surjective _ θ.rangeRestrict_surjective).mp h
    have h2 : aeval u p = 1 := congrArg Subtype.val h1
    have h3 : aeval z p = 0 := hp
    have := hz (p - 1) (by rw [map_sub, h2, map_one, sub_self])
    rw [map_sub, h3, map_one] at this
    simp at this
  obtain ⟨B, b1, b2⟩ := I.image_subset_nonunits_valuationSubring hI
  have hv : ∀ j, B.valuation (u j - M.κ (z j)) < 1 := by
    intro j
    rw [← ValuationSubring.mem_nonunits_iff]
    refine b2 ⟨θ.rangeRestrict (X j - C (z j)), Ideal.mem_map_of_mem _ ?_, ?_⟩
    · change aeval z (X j - C (z j)) = 0
      simp
    · change aeval u (X j - C (z j)) = _
      simp
  have hB : B ≠ ⊤ := by
    intro h
    have h1 : (u j₀ - M.κ (z j₀))⁻¹ ∈ B := by rw [h]; exact ValuationSubring.mem_top _
    have h2 := (B.mem_nonunits_iff_or.mp (B.mem_nonunits_iff.mpr (hv j₀))).resolve_left (by rw [h0]; exact x_sub_const_ne_zero _)
    exact h2 h1
  exact ⟨⟨B, fun c => b1 ⟨C c, aeval_C u c⟩, hB⟩, fun j => (valuation_sub_const_lt_one_iff_ev _ _ _).mp (hv j)⟩

omit [CharZero k] [IsAlgClosed k] in
theorem aff_der (V : J → MvPolynomial J k) (hV : ∀ j, aeval u (V j) = dx k M.F (u j)) (p : MvPolynomial J k) :
    aeval u (mkDerivation k V p) = dx k M.F (aeval u p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [derivation_C, map_zero, aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, aeval_X, mkDerivation_X, hp, hV]

omit [CharZero k] [IsAlgClosed k] in
theorem aff_iter (V : J → MvPolynomial J k) (hV : ∀ j, aeval u (V j) = dx k M.F (u j)) (e : ℕ) (p : MvPolynomial J k) :
    aeval u ((mkDerivation k V)^[e] p) = (dx k M.F)^[e] (aeval u p) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aff_der u V hV, ih]

omit [CharZero k] [IsAlgClosed k] in
theorem aff_chain (V : Fin 3 → MvPolynomial (Fin 3) k) (p : MvPolynomial (Fin 3) k) :
    mkDerivation k V p = pderiv 0 p * V 0 + pderiv 1 p * V 1 + pderiv 2 p * V 2 := by
  have : mkDerivation k V = V 0 • pderiv 0 + V 1 • pderiv 1 + V 2 • pderiv 2 := by
    refine derivation_ext fun i => ?_
    fin_cases i <;> simp [mkDerivation_X, pderiv_X]
  rw [this]
  simp [mul_comm]
end

open MvPolynomial in
theorem affineModelExists_of_functionAndNormValues : FunctionAndNormValues₂ → AffineModelExists := by
  intro hN k _ _ _ M h f S hS h3
  let T : Set M.FunctionFieldPlace := S ∪ (Function.support fun P : M.FunctionFieldPlace => formOrder₂ P (1 : M.F)) ∪
    {P : M.FunctionFieldPlace | ¬ LinearIndependent k fun (e : Fin 3) i => CoordinatisedFunctionField.ev P ((dx k M.F)^[e] (f i))}
  have hT : T.Finite := (hS.union (finite_support_ordw 1)).union (aff_ind _ (aff_rows f h3))
  have ht : ∀ P : M.FunctionFieldPlace, ∃ t, t ∉ P.1 := fun P => by
    by_contra hn
    push Not at hn
    exact P.2.2 (eq_top_iff.mpr fun t _ => hn t)
  choose t ht using ht
  obtain ⟨u, Φ, Ψ, u0, hE, hd, hF, Φ0, Ψ0, Φ2, ⟨_, ⟨a, rfl⟩, Φ1⟩, _, ⟨b, rfl⟩, Ψ2⟩ :=
    aff_model (Set.range f ∪ t '' T) ((Set.finite_range f).union (hT.image t))
  have hV : ∀ j, ∃ v : MvPolynomial (Fin 3) k, aeval u v = dx k M.F (u j) ∧ (j = 0 → v = 1) := by
    intro j
    by_cases hj : j = 0
    · exact ⟨1, by rw [hj, u0, dx_coordinate_eq_one, map_one], fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := hd j
      exact ⟨v, hv, fun h => (hj h).elim⟩
  choose V hV V0 using hV
  have hy : ∀ i, ∃ p : MvPolynomial (Fin 3) k, aeval u p = f i := fun i => hE _ (Or.inl ⟨i, rfl⟩)
  choose y hy using hy
  obtain ⟨R, hR⟩ := IsNoetherian.noetherian (RingHom.ker (aeval (R := k) u).toRingHom)
  let c : AffineCurveWithVectorField k h := ⟨2, insert Φ (insert Ψ R), V, y⟩
  have on : ∀ z : Fin 3 → k, c.LiesOnAffineCurve z ↔ ∀ p : MvPolynomial (Fin 3) k, aeval u p = 0 → aeval z p = 0 := by
    intro z
    constructor
    · intro hz p hp
      have le : RingHom.ker (aeval (R := k) u).toRingHom ≤ RingHom.ker (aeval (R := k) z).toRingHom := by
        rw [← hR, Submodule.span_le]
        intro r hr
        exact hz r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      exact le hp
    · intro hz p hp
      apply hz
      rcases Finset.mem_insert.mp hp with hp | hp
      · rw [hp]; exact Φ0
      rcases Finset.mem_insert.mp hp with hp | hp
      · rw [hp]; exact Ψ0
      have : p ∈ RingHom.ker (aeval (R := k) u).toRingHom := hR ▸ Submodule.subset_span hp
      exact this
  have good : ∀ P : M.FunctionFieldPlace, (∀ j, u j ∈ P.1) → P ∉ T := by
    intro P hP hT
    obtain ⟨p, hp⟩ := hE _ (Or.inr ⟨P, hT, rfl⟩)
    exact ht P (hp ▸ (aff_ev u P hP p).1)
  have o1 : ∀ P : M.FunctionFieldPlace, (∀ j, u j ∈ P.1) → formOrder₂ P (1 : M.F) = 0 := fun P hP => by_contra fun hn => good P hP (Or.inl (Or.inr hn))
  have onP : ∀ P : M.FunctionFieldPlace, (∀ j, u j ∈ P.1) → c.LiesOnAffineCurve fun j => CoordinatisedFunctionField.ev P (u j) := fun P hP => (on _).mpr fun p hp => by
    rw [← (aff_ev u P hP p).2, hp, place_ev_zero₂]
  obtain ⟨P₀, hP₀⟩ := exists_place_over_point₄ hN M none
  have hq : ∀ z : Fin 3 → k, ∃ P : M.FunctionFieldPlace, c.LiesOnAffineCurve z → ∀ j, u j ∈ P.1 ∧ CoordinatisedFunctionField.ev P (u j) = z j := by
    intro z
    by_cases hz : c.LiesOnAffineCurve z
    · obtain ⟨P, hP⟩ := aff_pt u 0 u0 z ((on z).mp hz)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨P₀, fun h => (hz h).elim⟩
  choose q hq using hq
  have qe : ∀ z, c.LiesOnAffineCurve z → ∀ p : MvPolynomial (Fin 3) k, aeval u p ∈ (q z).1 ∧ CoordinatisedFunctionField.ev (q z) (aeval u p) = aeval z p := by
    intro z hz p
    have := aff_ev u (q z) (fun j => (hq z hz j).1) p
    rwa [funext fun j => (hq z hz j).2] at this
  have inj : Set.InjOn q {z | c.LiesOnAffineCurve z} := fun z hz w hw e => funext fun j => by
    rw [← (hq z hz j).2, ← (hq w hw j).2, e]
  have jt : ∀ z, c.LiesOnAffineCurve z → ∀ e i, (dx k M.F)^[e] (f i) ∈ (q z).1 ∧ c.jt z e i = CoordinatisedFunctionField.ev (q z) ((dx k M.F)^[e] (f i)) := by
    intro z hz e i
    rw [← hy, ← aff_iter u V hV]
    exact ⟨(qe z hz _).1, (qe z hz _).2.symm⟩
  have wr : ∀ z : Fin 3 → k, c.LiesOnAffineCurve z → c.JetsLinearIndependent z := by
    intro z hz
    have : LinearIndependent k fun (e : Fin 3) i => CoordinatisedFunctionField.ev (q z) ((dx k M.F)^[e] (f i)) :=
      by_contra fun hn => good _ (fun j => (hq z hz j).1) (Or.inr hn)
    unfold AffineCurveWithVectorField.JetsLinearIndependent
    have e0 : (fun e : Fin 3 => c.jt z e) = fun (e : Fin 3) i => CoordinatisedFunctionField.ev (q z) ((dx k M.F)^[e] (f i)) := by
      funext e i
      exact (jt z hz e i).2
    rwa [e0]
  have fin : {P : M.FunctionFieldPlace | ∃ j, u j ∉ P.1}.Finite := by
    refine (Set.finite_iUnion fun j => aff_poles (u j)).subset fun P hP => ?_
    simpa using hP
  refine ⟨c, q, {P | ∃ j, u j ∉ P.1}, ⟨fun z hz => ⟨V0 0 rfl, (wr z hz).ne_zero 0, fun w hw => ?_⟩, ?_, Eventually.of_forall wr, fun p => ?_⟩,
    fun P hP => ?_, fin, ⟨P₀, 0, by rw [u0]; exact (xp_eq_none_iff_x_not_mem P₀).mp hP₀⟩, ⟨fun z hz => ?_, inj, fun P hP => ?_⟩,
    fun z hz => ⟨wr z hz, o1 _ fun j => (hq z hz j).1, jt z hz⟩⟩
  · have tg : ∀ p : MvPolynomial (Fin 3) k, aeval u p = 0 →
        aeval z (pderiv 0 p) + aeval z (pderiv 1 p) * aeval z (V 1) + aeval z (pderiv 2 p) * aeval z (V 2) = 0 := by
      intro p hp
      have := (on z).mp hz (mkDerivation k V p) (by rw [aff_der u V hV, hp, map_zero])
      rw [aff_chain, V0 0 rfl, mul_one] at this
      simpa only [map_add, map_mul] using this
    have un : ∀ r s : MvPolynomial (Fin 3) k, aeval u r * aeval u s = 1 → aeval z r ≠ 0 := by
      intro r s e h0
      have := (on z).mp hz (r * s - 1) (by rw [map_sub, map_mul, e, map_one, sub_self])
      rw [map_sub, map_mul, h0, map_one] at this
      simp at this
    have w1 : ∑ j : Fin 3, aeval z (pderiv j Φ) * w j = 0 := hw Φ (Finset.mem_insert_self _ _)
    have w2 : ∑ j : Fin 3, aeval z (pderiv j Ψ) * w j = 0 := hw Ψ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have t1 := tg Φ Φ0
    have t2 := tg Ψ Ψ0
    rw [Fin.sum_univ_three] at w1 w2
    rw [Φ2, map_zero] at w1 t1
    have e1 : w (1 : Fin 3) = w (0 : Fin 3) * aeval z (V 1) :=
      mul_left_cancel₀ (un _ a Φ1) (by linear_combination w1 - w (0 : Fin 3) * t1)
    have e2 : w (2 : Fin 3) = w (0 : Fin 3) * aeval z (V 2) :=
      mul_left_cancel₀ (un _ b Ψ2) (by linear_combination w2 - w (0 : Fin 3) * t2 - aeval z (pderiv 1 Ψ) * e1)
    have e0 : w (0 : Fin 3) = w (0 : Fin 3) * aeval z (V 0) := by rw [V0 0 rfl, map_one, mul_one]
    intro j
    fin_cases j
    exacts [e0, e1, e2]
  · refine eventually_cofinite.mpr ((fin.image fun P => CoordinatisedFunctionField.ev P M.x).subset fun x hx => ?_)
    obtain ⟨P, hP⟩ := exists_place_over_point₄ hN M (some x)
    have := ((xp_eq_some_iff_mem_and_ev_eq P x).mp hP).2
    refine ⟨P, by_contra fun hn => hx ⟨_, onP P fun j => by_contra fun h => hn ⟨j, h⟩, ?_⟩, this⟩
    rw [← this, ← u0]
  · by_cases hp : aeval u p = 0
    · exact Or.inl fun z hz => (on z).mp hz p hp
    refine Or.inr (eventually_cofinite.mpr (Set.Finite.of_finite_image (f := q) ((ord_finite (aeval u p)).subset ?_)
      (inj.mono fun z hz => (Classical.not_imp.mp hz).1)))
    rintro _ ⟨z, hz, rfl⟩ h0
    obtain ⟨hz, h1⟩ := Classical.not_imp.mp hz
    apply h1
    have := (place_ev_ne_zero_iff (q z) _).mpr ⟨hp, h0⟩
    rwa [(qe z hz p).2] at this
  · exact by_contra fun hn => good P (fun j => by_contra fun h => hn ⟨j, h⟩) (Or.inl (Or.inl hP))
  · rintro ⟨j, hj⟩
    exact hj (hq z hz j).1
  · have hP' : ∀ j, u j ∈ P.1 := fun j => by_contra fun h => hP ⟨j, h⟩
    have hz := onP P hP'
    refine ⟨_, hz, aff_sep ((aeval (R := k) u).range : Set M.F) ?_ hF _ _ (o1 _ fun j => (hq _ hz j).1) (o1 P hP') ?_ ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, aff_der u V hV p⟩
    · rintro _ ⟨p, rfl⟩
      exact (qe _ hz p).1
    · rintro _ ⟨p, rfl⟩
      exact (qe _ hz p).2.trans (aff_ev u P hP' p).2.symm

end ProPGrothendieck.NodalCurveReduction
