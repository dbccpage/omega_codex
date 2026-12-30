import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.GeneralOrthogonalVector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.TangentLines.GeneralTangent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Parts.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.InducedGroupMap

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {D : Derivation (Qb p) X.Ω X.Ω} (dt : D A.t = 1)
def geometricAutAlgHom {θ : X.Au} (c : θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) : X.Ω →ₐ[Qb p] X.Ω := ⟨θ, fun a => mem_Fx_iff_forall_apply_eq.1 c _ ⟨a, rfl⟩⟩
include dt
theorem derivation_aut_chain_rule {θ : X.Au} (c : θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (f : X.Ω) : D (θ f) = θ (D f) * D (θ A.t) :=
  (chain_rule_general_point X.dim dt f).elim fun _ k => k.2 _ (geometricAutAlgHom c) (D.restrictScalars ℤ) fun c _ => D.map_algebraMap c
theorem aut_fixes_derivation_of_fixes {s : X.Au} (m : s ∈ A.J) {f : X.Ω} (e : s f = f) : s (D f) = D f := by
  have := derivation_aut_chain_rule dt (A.mp.rc.2.2.1 m) f
  rw [e, mem_Fx_singleton_iff.1 (A.mp.ft m), dt, mul_one] at this
  exact this.symm
variable (hp : p ≠ 2) (nc : ∀ V, ¬ A.IsCuspPlace V) {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (hL : L = A.LayerFunctionSet ⊤) (tL : A.t ∈ L)
theorem derivation_eq_differential_div (f : L) : D f.1 = (dx (Qb p) L f / dx (Qb p) L ⟨A.t, tL⟩).1 := by
  obtain ⟨c, hc⟩ := SurfaceActionLimitTower.C.exists_derivation_algebraMap_eq_dx_mul (F := L) D
  have c1 : (dx (Qb p) L ⟨A.t, tL⟩).1 * c = 1 := (hc ⟨A.t, tL⟩).symm.trans dt
  exact (hc f).trans (by rw [eq_inv_of_mul_eq_one_right c1, IntermediateField.coe_div, div_eq_mul_inv]; rfl)
include hp nc hL tL
variable (h : ∀ E : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L, deg E = 2 → dm (Qb p) (LL E) ≤ 1) (g : 6 ≤ gen (Qb p) L)
include h g
theorem not_derivation_eq_comb_of_preserves_lw {Ξ : X.Ω → X.Ω} (m : ∀ G, A.Lw ⊤ G → A.Lw ⊤ (Ξ G)) {α β : X.Ω} (e : ∀ G, A.Lw ⊤ G → D G = α * G + β * Ξ G) : False := by
  obtain ⟨d, lw⟩ := dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL
  refine no_vector_field_on_differentials h g (algebraMap L X.Ω) (β * (dx (Qb p) L ⟨A.t, tL⟩).1) fun ω a ω' a' o => ?_
  have q := derivation_eq_differential_div dt tL
  generalize dx (Qb p) L ⟨A.t, tL⟩ = δ at *
  obtain ⟨f, rfl⟩ : ∃ f, ω = f * δ := ⟨_, (div_mul_cancel₀ _ d).symm⟩
  obtain ⟨f', rfl⟩ : ∃ f, ω' = f * δ := ⟨_, (div_mul_cancel₀ _ d).symm⟩
  rw [← lw] at a a'
  refine ⟨_, (lw ⟨_, hL.ge (m _ a).1⟩).1 (m _ a), _, (lw ⟨_, hL.ge (m _ a').1⟩).1 (m _ a'), ?_⟩
  have := q (f' / f)
  have f0 : f.1 ≠ 0 := by simpa using left_ne_zero_of_mul o
  have d0 : δ.1 ≠ 0 := by simpa using d
  simp only [mul_div_mul_right _ _ d]
  generalize dx (Qb p) L (f' / f) = x at *
  simp only [IntermediateField.coe_div, Derivation.leibniz_div, e _ a, e _ a', smul_eq_mul, map_sub, map_mul, map_div₀, IntermediateField.algebraMap_apply] at this ⊢
  field_simp at this ⊢
  linear_combination -this
theorem mem_group_of_tangent_relation {θ : X.Au} (c : θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) {α β : X.Ω} (e : ∀ G, A.Lw ⊤ G → G = α * θ G + β * θ (D G)) : θ ∈ A.J := by
  obtain ⟨d, lw⟩ := dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp ⊤ := hL ▸ fx_LO_eq_co_sub hp ⊤
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn (L := L) ⟨_, ‹_›, ‹_›, rfl⟩
  refine (fx.le (mem_Fx_iff_forall_apply_eq.2 fun y m => by_contra fun n => ?_)).1
  have ht := A.mp.rc.1
  have cs : ∀ a, θ (X.c a) = X.c a := (geometricAutAlgHom c).commutes
  have st : Transcendental (Qb p) (θ A.t) := fun q => ht ((isAlgebraic_algHom_iff (geometricAutAlgHom c) θ.injective).1 q)
  have := (neBot_and_eventually_eval_ne_zero (A := A) hp).1
  obtain ⟨⟨V, w⟩, ⟨a1, a2⟩, a3⟩ := (((eventually_places_of_eventually_cofinite (A := A) (eventually_places_over_mem_compl hp st ht A.mp.rc.2.1)).and (eventually_places_of_eventually_cofinite (((ev_holds₂ p X hp).2 _ ht).2.2 _ (sub_ne_zero.2 n)))).and
    ((eventually_all_finite (Set.toFinite {y, α, β, D α, D β, D (θ A.t)})).2 fun x _ => eventually_places_of_eventually_cofinite (eventually_cofinite_mem_of_mem_PP ht x))).exists
  obtain ⟨U, rfl⟩ : ∃ U, θ • U = V := ⟨_, smul_inv_smul θ V⟩
  have v : IsPlaceTrivialOnConstants ℚ_[p] U := by simpa using Pl_smul_valuationSubring w.1 θ⁻¹
  have tU := apply_mem_smul_valuationSubring_iff.1 a1.2.1
  have u : U ∈ X.PP A.t A.Bᶜ := ⟨v, tU, ev_smul_apply_of_fixes_c v cs tU ▸ a1.2.2⟩
  obtain ⟨P, hP⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) U).1 v
  obtain ⟨R, hR⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) _).1 w.1
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at a2 a3
  have ur := fun {W P} a => basePoints_aux (W := W) (P := P) (τ := ⟨A.t, tL⟩) a hp (fx ▸ co_rc0 A.mp ⊤)
  have od : ∀ {P : Place (Qb p) L} {f : L}, formOrder₂ P (dx (Qb p) L ⟨A.t, tL⟩) = 0 → 1 ≤ ord P f → ∃ f' : L, D f.1 = f' ∧ f' ≠ 0 ∧ ord P f' = ord P f - 1 := fun {P f} a b => by
    obtain ⟨x, z⟩ := ordw_dx_eq_ord_sub_one P (f := f) (by omega)
    have := ordw_mul_eq_ord_add_ordw P (div_ne_zero x d) d
    rw [div_mul_cancel₀ _ d] at this
    exact ⟨_, derivation_eq_differential_div dt tL f, div_ne_zero x d, by omega⟩
  have sm : ∀ {a : X.Ω} {f : L}, a ∈ θ • U → 1 ≤ ord P f → (θ • U).valuation (a * θ f) < 1 := fun a b => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 a)).trans_lt (valuation_smul_apply_lt_one_iff.2 ((i4_lt hP _).2 (.inr b)))
  refine general_tangent_not_meet_again h g (P := P) (R := R) (fun o => ?_) fun ω o a b => ?_
  · subst o
    have q := valuation_sub_placeValue_lt_one w.1 a3.1
    have q' := (valuation_smul_apply_lt_one_iff (s := θ)).2 ((i4_lt hP ⟨_, sub_mem m (L.algebraMap_mem _)⟩).2 ((i4_lt hR _).1 q))
    have := Valuation.map_sub_lt _ q' q
    simp only [map_sub, ← c_eq_algebraMap₂, cs, sub_sub_sub_cancel_right] at this
    exact this.ne a2
  obtain ⟨f, rfl⟩ : ∃ f, ω = f * _ := ⟨_, (div_mul_cancel₀ _ d).symm⟩
  have f0 := left_ne_zero_of_mul o
  simp only [ordw_mul_eq_ord_add_ordw _ f0 d, ur hP u, ur hR w, add_zero] at b ⊢
  have e1 := e _ ((lw f).2 a)
  obtain ⟨f1, b1, -, b2⟩ := od (ur hP u) (f := f) (by omega)
  obtain ⟨f2, b3, -, b4⟩ := od (ur hP u) (f := f1) (by omega)
  rw [b1] at e1
  have r := ((i4_lt hR f).1 (e1 ▸ Valuation.map_add_lt _ (sm a3.2.1 (by omega)) (sm a3.2.2.1 (by omega)))).resolve_left f0
  refine ⟨r, fun b5 => ?_⟩
  obtain ⟨f3, b6, b7, b8⟩ := od (ur hR w) r
  have e2 : f3.1 = D α * θ f + (α * D (θ A.t) + D β) * θ f1 + β * D (θ A.t) * θ f2 := by
    have := congrArg D e1
    rw [map_add, D.leibniz, D.leibniz, derivation_aut_chain_rule dt c, derivation_aut_chain_rule dt c f1, b3] at this
    rw [← b6, this, b1]
    simp only [smul_eq_mul]
    ring
  have := ((i4_lt hR f3).1 (e2 ▸ Valuation.map_add_lt _ (Valuation.map_add_lt _ (sm a3.2.2.2.1 (by omega)) (sm (add_mem (mul_mem a3.2.1 a3.2.2.2.2.2) a3.2.2.2.2.1) (by omega)))
    (sm (mul_mem a3.2.2.1 a3.2.2.2.2.2) (by omega)))).resolve_left b7
  omega
end
theorem generalMovingFormExists_holds : generalMovingFormExists := by
  classical
  rintro p _ Y S O h x sy ch X A tg nc rfl nh h6 Ξ D dt mΞ
  have hp := Y.odd
  obtain ⟨n, -, G, li, sp, -⟩ := exists_coeffs_formValue_weightPreserving A tg
  have n6 := (six_le_card_forms_and_basePointFree sy tg nc h6 sp).1
  obtain ⟨L, hL, _, _, _, rfl⟩ := sy.2.elim fun _ k => exists_layer_field_genus_of_isProPSurfaceGroup tg nc sy.1 k.2
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp ⊤ := hL ▸ fx_LO_eq_co_sub hp ⊤
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn (L := L) ⟨_, ‹_›, ‹_›, rfl⟩
  obtain ⟨T, hT, nh'⟩ := place_eq_of_WS_single_le hp nc (O := ⊤) hL nh
  have h2 := fun E => finrank_riemannRoch_le_one_of_degree_two hT nh' (E := E)
  obtain ⟨d, lw⟩ := dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL
  have lg := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have ex : ∀ (T : X.Ω →ₗ[Qb p] X.Ω) α β, (∀ e, T (G e) = α * G e + β * Ξ (G e)) → ∀ ω, A.Lw ⊤ ω → T ω = α * ω + β * Ξ ω := fun T α β k ω m => by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 m)
    simp only [map_sum, map_smul, k, Finset.mul_sum, ← Finset.sum_add_distrib, mul_smul_comm, smul_add]
  let o : Fin n := ⟨0, by omega⟩
  have g0 := li.ne_zero o
  by_cases Δ : ∀ i, G o * Ξ (G i) - G i * Ξ (G o) = 0
  · have q := ex Ξ (Ξ (G o) / G o) 0 fun i => by field_simp; linear_combination Δ i
    simp only [zero_mul, add_zero] at q
    obtain ⟨c, hc⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (isIntegral_of_smul_mem_submodule (Submodule.span (Qb p) (Set.range G)) (fun b => g0 (b.le (Submodule.subset_span ⟨o, rfl⟩)))
      (Submodule.fg_span (Set.finite_range G)) (Ξ (G o) / G o) fun f m => by rw [← sp] at m ⊢; rw [smul_eq_mul, ← q f m]; exact mΞ f m).isAlgebraic
    obtain ⟨b, m⟩ := A.mp.ne
    obtain ⟨W, w1, -, rfl⟩ := (((ev_holds₂ p X hp).2 _ A.mp.rc.1).2.1 b).1
    exact .inl ⟨c, W, w1, fun k => k.2.2 m, fun ω l _ => by rw [q ω l, ← hc, Algebra.smul_def]; rfl⟩
  obtain ⟨i, Δ⟩ := not_forall.1 Δ
  obtain ⟨P⟩ := exists_place (k := Qb p) (F := L)
  obtain ⟨z, -, z1⟩ := exists_ord_eq P 1
  obtain ⟨φ, lφ⟩ := exists_linearIndependent_of_not_prime_pow (Ω := X.Ω) (a := z) (fun q a b e => a.ne_one (by
    rw [← e, ord_pow] at z1; exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg q) z1)) n
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  obtain ⟨a, a1, a2, a3⟩ := exists_general_orthogonal_vector X.dim dt (N := fun i => Ξ (G i)) (fun i => ⟨hL.ge (lg i).1, hL.ge (mΞ _ (lg i)).1⟩) lφ Δ fun _ => Iff.rfl
  obtain ⟨m, f, H, lf, lH, l, e⟩ := exists_linearIndependent_decomposition a li
  simp only [← sp] at l
  have K : ∀ ψ : Module.Dual (Qb p) X.Ω, (∀ r, ψ (H r) = 0) → ∃ α β : X.Ω, ∀ ω, A.Lw ⊤ ω → algebraMap _ X.Ω (ψ ω) = α * ω + β * Ξ ω := fun ψ k =>
    (a2 _ (fun _ => L.algebraMap_mem _) ((e (Algebra.linearMap _ _ ∘ₗ ψ)).symm.trans (by simp [k]))).imp fun α => .imp fun β => ex (Algebra.linearMap _ _ ∘ₗ ψ) α β
  have : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range G)) := .span_of_finite _ (Set.finite_range _)
  have dn := finrank_span_eq_card li
  rw [Fintype.card_fin] at dn
  obtain ⟨G₀, hG⟩ := exists_le_span_singleton_sup (S := Submodule.span (Qb p) (Set.range G)) (T := Submodule.span (Qb p) (Set.range H)) Ξ (by omega) fun ψ k => by
    simpa only [sp] using K ψ fun r => k (Submodule.subset_span ⟨r, rfl⟩)
  rw [← Submodule.span_insert] at hG
  have m3 : 3 ≤ m := by
    have : FiniteDimensional (Qb p) (Submodule.span (Qb p) (insert G₀ (Set.range H))) := .span_of_finite _ ((Set.finite_range _).insert _)
    have a := Submodule.finrank_mono hG
    have b := finrank_range_le_card (R := Qb p) (Fin.cons G₀ H : Fin (m + 1) → X.Ω)
    rw [Fin.range_cons, Fintype.card_fin, Set.finrank] at b
    omega
  let r : Fin m := ⟨0, by omega⟩
  have bs : ∀ P : Place (Qb p) L, ∃ u : L, u ≠ 0 ∧ A.Lw ⊤ u ∧ formOrder₂ P (u * dx (Qb p) L ⟨A.t, tL⟩) = 0 := fun P => by
    obtain ⟨ω, a, b, c⟩ := exists_regular_differential_ord_eq_zero (by omega) P
    refine ⟨ω / _, div_ne_zero a d, (lw _).2 ?_, ?_⟩ <;> rw [div_mul_cancel₀ _ d]
    exacts [(mem_formSubspaceOfDivisor_iff _ _).2 (.inr b), c]
  refine or_iff_not_imp_left.2 fun no => ⟨m, f, H, G₀, m3, lf, lH, fun ω k => hG ((sp _).1 k), l, (e .id).trans (a1 _ ⟨1, 0, by simp⟩), (e Ξ).trans (a1 _ ⟨0, 1, by simp⟩),
    fun θ c z z' => ?_, fun W => by_contra fun k => no ?_, fun W => by_contra fun k => ?_⟩
  · obtain ⟨⟨α, β, b⟩, α', β', b'⟩ := a3 (geometricAutAlgHom c) ((e (geometricAutAlgHom c).toLinearMap).symm.trans z) ((e ((geometricAutAlgHom c).toLinearMap ∘ₗ D.toLinearMap)).symm.trans z')
    replace b : ∀ ω, A.Lw ⊤ ω → θ ω = _ := ex (geometricAutAlgHom c).toLinearMap α β b
    replace b' : ∀ ω, A.Lw ⊤ ω → θ (D ω) = _ := ex ((geometricAutAlgHom c).toLinearMap ∘ₗ D.toLinearMap) α' β' b'
    have j : ∀ {α β}, ¬ ∀ G, A.Lw ⊤ G → G = α * θ G + β * θ (D G) := fun k => not_derivation_eq_comb_of_preserves_lw dt hp nc hL tL h2 h6 mΞ fun ω w =>
      have := mem_group_of_tangent_relation dt hp nc hL tL h2 h6 c k
      (aut_fixes_derivation_of_fixes dt this (w.1 θ ⟨this, trivial⟩)).symm.trans (b' ω w)
    rcases eq_or_ne β 0 with rfl | β0
    · have : α ≠ 0 := fun y => g0 (by simpa [y] using b _ (lg o))
      exact j (α := α⁻¹) (β := 0) fun ω w => by simp [b ω w, this]
    by_cases y : β' * α - β * α' = 0
    · refine not_derivation_eq_comb_of_preserves_lw dt hp nc hL tL h2 h6 mΞ (α := θ.symm (β' / β)) (β := 0) fun ω w => θ.injective ?_
      rw [zero_mul, add_zero, map_mul, AlgEquiv.apply_symm_apply, b ω w, b' ω w]
      field_simp
      linear_combination -ω * y
    · refine j (α := β' / (β' * α - β * α')) (β := -β / (β' * α - β * α')) fun ω w => ?_
      rw [b ω w, b' ω w, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff y]
      ring
  · push Not at k
    obtain ⟨w, w', pm⟩ : ∃ w w', IsParameterWithDlog A.t A.B W w w' := by_contra fun y => k r fun w w' q => (y ⟨w, w', q⟩).elim
    have v := pl_of_pm_homomorphismSpace pm
    have y : W ∉ X.PP A.t A.Bᶜ := fun y => pm.elim (fun q => y.2.2 q.1.2.2) fun q => q.2.1 y.2.1
    obtain ⟨P, hP⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W).1 v
    let Z := ((FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L)).comap (LinearMap.mulRight _ (dx (Qb p) L ⟨A.t, tL⟩))).map L.val.toLinearMap
    have zr : ∀ ω, A.Lw ⊤ ω → ¬ A.IsRegularAtPlace ⊤ ω W → ω ∈ Z := fun ω a b => by
      obtain ⟨ω, rfl⟩ : ∃ f : L, f.1 = ω := ⟨⟨ω, hL.ge a.1⟩, rfl⟩
      refine ⟨ω, (mem_formSubspaceOfDivisor_iff _ _).2 (or_iff_not_imp_left.2 fun q R => ?_), rfl⟩
      have := ((mem_formSubspaceOfDivisor_iff _ _).1 ((lw _).1 a)).resolve_left q R
      rw [rg_iff_ordw_eq_zero hp nc hL tL hP a v y, and_iff_right (left_ne_zero_of_mul q)] at b
      simp only [Finsupp.single_apply, Finsupp.zero_apply, LinearMap.mulRight_apply] at this ⊢
      grind
    obtain ⟨u, u0, u1, u2⟩ := bs P
    obtain ⟨ψ, b1, b2⟩ := Submodule.exists_le_ker_of_notMem (p := Z) (v := u.1) fun ⟨u', a, b⟩ => by
      obtain rfl : u' = u := Subtype.ext b
      simpa [u2] using ((mem_formSubspaceOfDivisor_iff _ _).1 a).resolve_left (mul_ne_zero u0 d) P
    obtain ⟨α, β, b⟩ := K ψ fun r => b2 (zr _ (l r) (k r))
    have b3 : ∀ ω, A.Lw ⊤ ω → ω ∈ Z → α * ω + β * Ξ ω = 0 := fun ω a c => by rw [← b ω a, show ψ ω = 0 from b2 c, map_zero]
    have H0 := lH.ne_zero r
    have b4 := b3 _ (l r) (zr _ (l r) (k r))
    have β0 : β ≠ 0 := fun q => b1 (by simpa [q, show α = 0 by simpa [q, H0] using b4] using b _ u1)
    have b5 : ∀ ω, A.Lw ⊤ ω → ω ∈ Z → Ξ ω = Ξ (H r) / H r * ω := fun ω a c => by
      rw [div_mul_eq_mul_div, eq_div_iff H0]
      exact mul_left_cancel₀ β0 (by linear_combination H r * b3 ω a c - ω * b4)
    obtain ⟨c, hc⟩ := multiplier_vanishing_forms_constant h2 h6 P (u := ⟨_, div_mem (hL.ge (mΞ _ (l r)).1) (hL.ge (l r).1)⟩) fun ω a => by
      obtain ⟨ω, rfl⟩ : ∃ f, ω = f * _ := ⟨_, (div_mul_cancel₀ _ d).symm⟩
      have := (lw _).2 (differentials_anti (zero_le_single_place P) a)
      rw [← mul_assoc, ← lw]
      exact (b5 _ this ⟨ω, a, rfl⟩).subst (mΞ _ this)
    exact ⟨c, W, v, y, fun ω a q => by rw [b5 ω a (zr ω a q), show _ / H r = _ from congrArg Subtype.val hc, Algebra.smul_def]; rfl⟩
  · push Not at k
    have v := W.2.1
    obtain ⟨P, hP⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W.1).1 v
    have ur := basePoints_aux (τ := ⟨A.t, tL⟩) hP hp (fx ▸ co_rc0 A.mp ⊤) W.2
    obtain ⟨τ, t1, t0, -, t2⟩ := i4_fin (τ := ⟨A.t, tL⟩) hP A.mp.rc.1 v W.2.2.1
    obtain ⟨u, u0, u1, u2⟩ := bs P
    obtain ⟨ω, w0, w1, w2⟩ := exists_form_ord_eq_single h2 h6 P P
    obtain ⟨ω, rfl⟩ : ∃ f, ω = f * _ := ⟨_, (div_mul_cancel₀ _ d).symm⟩
    replace w0 := left_ne_zero_of_mul w0
    rw [ordw_mul_eq_ord_add_ordw _ ‹_› d] at u2 w2
    rw [Finsupp.single_eq_same] at w2
    have c1 := (i4_lt hP ω).2 (.inr (by omega))
    have c2 := (i4_le hP t0 w0).2 (by omega)
    have c3 := mt (i4_lt hP u).1 (not_or.2 ⟨u0, by omega⟩)
    have sm : ∀ (c : Qb p) y, W.1.valuation (c • y) ≤ W.1.valuation y := fun c y => by
      rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 (c_mem_valuationSubring v c))
    have s : ∀ y ∈ Submodule.span (Qb p) (Set.range H), W.1.valuation y < W.1.valuation ω := fun y q => by
      induction q using Submodule.span_induction with
      | mem _ q => obtain ⟨j, rfl⟩ := q; exact (k j).trans_le (t1 ▸ c2)
      | zero => simpa using zero_lt_iff.2 ((map_ne_zero W.1.valuation).2 (show ω.1 ≠ 0 by simpa using w0))
      | add _ _ _ _ a b => exact Valuation.map_add_lt _ a b
      | smul c _ _ a => exact (sm _ _).trans_lt a
    obtain ⟨a, y, y1, y2⟩ := Submodule.mem_span_insert.1 (hG ((sp _).1 u1))
    obtain ⟨b, y', y3, y4⟩ := Submodule.mem_span_insert.1 (hG ((sp _).1 ((lw _).2 (differentials_anti (zero_le_single_place P) w1))))
    rcases eq_or_ne b 0 with rfl | b0
    · exact (s _ y3).ne (by simp [y4])
    refine c3 ?_
    rw [show u.1 = (a / b) • ω.1 + (y - (a / b) • y') by rw [y2, y4, smul_add, smul_smul, div_mul_cancel₀ _ b0]; abel]
    exact Valuation.map_add_lt _ ((sm _ _).trans_lt c1) ((s _ (sub_mem y1 (Submodule.smul_mem _ _ y3))).trans c1)
end ProPGrothendieck.HyperbolicCurves
