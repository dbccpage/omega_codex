import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.TwistedCanonical
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.SmallRepresentations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem hyperplanes_ne_of_unmarked_marked_place {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {h : ℕ} {x : Ix h → Y.Q} (sx : Y.IsSurfaceSystemOf ⊤ x) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (nh : A.NonhyperellipticSeparation) (h6 : 6 ≤ h) (V : A.P) {W : X.ValuationRings}
    (v : IsPlaceTrivialOnConstants ℚ_[p] W) (m : W ∉ X.PP A.t A.Bᶜ) : (∃ G₀, A.Lw ⊤ G₀ ∧ X.ev V G₀ = 0 ∧ ∀ G, A.Lw ⊤ G → ∃ a : Qb p, ¬ A.IsRegularAtPlace ⊤ (G - a • G₀) W) ∧ ∃ G, A.Lw ⊤ G ∧ G ≠ 0 ∧ X.ev V G = 0 ∧ ¬ A.IsRegularAtPlace ⊤ G W := by
  classical
  have hp := Y.odd
  obtain ⟨L, hL, _, _, _, rfl⟩ := sx.2.elim fun _ k => exists_layer_field_genus_of_isProPSurfaceGroup tg nc sx.1 k.2
  obtain ⟨T, hT, nh'⟩ := place_eq_of_WS_single_le hp nc (O := ⊤) hL nh
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp ⊤ := hL ▸ fx_LO_eq_co_sub hp ⊤
  obtain ⟨ht, k2⟩ := eigenvector_mul_regular_iff_mem_differentials hp nc (O := ⊤) hL (M := 0) one_ne_zero (h := 1) (D := 0) (by simp) (by simp [ord_one]) tL
  have rc : IsUnramifiedContinuousRep X (⟨A.t, tL⟩ : L).1 A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := fx ▸ co_rc0 A.mp ⊤
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn (L := L) ⟨_, ‹_›, ‹_›, rfl⟩
  obtain ⟨P, hP⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) V.1).1 V.2.1
  obtain ⟨R, hR⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W).1 v
  have ne : P ≠ R := by
    rintro rfl
    obtain ⟨s, a, rfl⟩ := (comap_eq_comap_iff_exists_smul_eq _ _).1 (hR.trans hP.symm)
    rw [fx] at a
    exact m ((zeros_lemma_holds p X hp _ _ A.mp.rc.1 A.mp.rc.2.1).2.2 _ V.2 s (re_le A.mp.rc A.mp.ft a.1))
  obtain ⟨w, w', c⟩ : ∃ w w', IsParameterWithDlog A.t A.B W w w' := by
    by_cases tW : A.t ∈ W
    · exact ⟨_, _, .inl ⟨⟨v, tW, not_not.1 fun n => m ⟨v, tW, n⟩⟩, rfl, rfl⟩⟩
    · exact ⟨_, _, .inr ⟨v, tW, rfl, rfl⟩⟩
  obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one hR rc.1 c
  have ur := basePoints_aux hP hp rc V.2
  simp only [one_mul] at k2
  generalize dx (Qb p) L ⟨A.t, tL⟩ = d at *
  have nr : ∀ f : L, f = 0 ∨ 1 ≤ ord R f + formOrder₂ R d → ¬ A.IsRegularAtPlace ⊤ f W := fun f a b => by
    have b := b _ _ c
    rw [← IntermediateField.coe_mul] at b
    have e : u * f = 0 ∨ 2 ≤ ord R (u * f) := or_iff_not_imp_left.2 fun n => by
      have := a.resolve_left (right_ne_zero_of_mul n)
      rw [ord_mul _ u0 (right_ne_zero_of_mul n)]
      omega
    have l := (i4_lt hR _).2 (e.imp_right fun _ => by omega)
    obtain ⟨q, q0, q1⟩ := exists_ord_eq R 1
    have := (b.resolve_left (not_not.2 ((ev_eq_zero_iff_valuation_lt_one v (W.mem_of_valuation_le_one _ l.le)).2 l))).2.2.2 q (hL.le q.2) ((i4_lt hR q).2 (.inr q1.ge))
    by_cases z : u * f = 0
    · exact q0 (by simpa [z] using this)
    · have := (i4_le hR q0 z).1 this
      have := e.resolve_left z
      omega
  have q : ∀ ω ≠ 0, ∀ S : Place (Qb p) L, formOrder₂ S ω = ord S (ω / d) + formOrder₂ S d := fun ω n S => by rw [← ordw_mul_eq_ord_add_ordw S (div_ne_zero n ht) ht, div_mul_cancel₀ _ ht]
  have ev : ∀ ω ≠ 0, ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L) → A.Lw ⊤ (ω / d : L) ∧ X.ev V (ω / d : L) = 0 := fun ω n a => by
    have r := (k2 (ω / d)).2 (by rw [div_mul_cancel₀ _ ht]; exact differentials_anti (zero_le_single_place P) a)
    have := ((mem_formSubspaceOfDivisor_iff _ _).1 a).resolve_left n P
    rw [q ω n, Finsupp.single_eq_same] at this
    exact ⟨⟨hL.le (ω / d).2, r⟩, (ev_eq_zero_iff_valuation_lt_one V.2.1 (r.1 V)).2 ((i4_lt hP _).2 (.inr (by omega)))⟩
  have dd : deg (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L) = 2 := by rw [deg_add, deg_single, deg_single]; rfl
  have r2 := riemann_roch₂ (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)
  rw [dm_WW_eq_finrank_WS, dd] at r2
  constructor
  · have r1 := riemann_roch₂ (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)
    rw [dm_WW_eq_finrank_WS, deg_single] at r1
    have a := finrank_riemannRoch_le_one_of_degree_two hT nh' dd
    have b := (dim_riemannRoch_pos_iff (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)).2 ⟨1, one_ne_zero, fun S => by rw [ord_one]; exact neg_nonpos.2 (zero_le_single_place P S)⟩
    have := finiteDimensional_WS (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)
    obtain ⟨ω, o1, o2⟩ := SetLike.not_le_iff_exists.1 fun l : FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L) ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 + Finsupp.single R 1) => by
      have := Submodule.finrank_mono l
      omega
    have n : ω ≠ 0 := fun e => o2 (e ▸ zero_mem _)
    have z : formOrder₂ R ω ≤ 0 := by
      by_contra! l
      refine o2 ((mem_formSubspaceOfDivisor_iff _ _).2 (.inr fun S => ?_))
      have := ((mem_formSubspaceOfDivisor_iff _ _).1 o1).resolve_left n S
      rw [Finsupp.add_apply]
      by_cases e : S = R
      · rw [e, Finsupp.single_eq_of_ne' ne, Finsupp.single_eq_same]; omega
      · rwa [Finsupp.single_eq_of_ne e, add_zero]
    have z' : 0 ≤ formOrder₂ R ω := (zero_le_single_place P R).trans (((mem_formSubspaceOfDivisor_iff _ _).1 o1).resolve_left n R)
    rw [q ω n] at z z'
    refine ⟨_, (ev ω n o1).1, (ev ω n o1).2, fun G g => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f : L, f.1 = G := ⟨⟨G, hL.ge g.1⟩, rfl⟩
    obtain ⟨a, ha⟩ := ord_value R (f := f) (div_ne_zero n ht) rfl (or_iff_not_imp_left.2 fun f0 => by
      have := ((mem_formSubspaceOfDivisor_iff _ _).1 ((k2 f).1 g.2)).resolve_left (mul_ne_zero f0 ht) R
      rw [ordw_mul_eq_ord_add_ordw R f0 ht, Finsupp.zero_apply] at this
      omega)
    exact ⟨a, nr (f - a • (ω / d)) (ha.imp_right fun _ => by omega)⟩
  · obtain ⟨ω, o, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)) fun e => by
      rw [e, finrank_bot] at r2
      omega
    have e := ev ω n (differentials_anti (le_add_of_nonneg_right (zero_le_single_place R)) o)
    refine ⟨_, e.1, by simpa using ⟨n, ht⟩, e.2, nr _ (.inr ?_)⟩
    have := ((mem_formSubspaceOfDivisor_iff _ _).1 o).resolve_left n R
    rw [q ω n, Finsupp.add_apply, Finsupp.single_eq_of_ne' ne, Finsupp.single_eq_same] at this
    omega
end ProPGrothendieck.HyperbolicCurves
