import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise IntermediateField
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {c : k} (hc : c ≠ 0) (g : M.F)
include hc
theorem le_ordw_iff_le_ord_coordinate_mul (h : M.x ∈ P.1) (n : ℤ) : (g = 0 ∨ n ≤ formOrder₂ P g + 1) ↔ ((M.x - M.κ (CoordinatisedFunctionField.ev P M.x)) * (M.κ c * g) = 0 ∨ n ≤ ord P ((M.x - M.κ (CoordinatisedFunctionField.ev P M.x)) * (M.κ c * g))) := by
  have hx := (xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨h, rfl⟩
  have h0 : M.κ c ≠ 0 := (map_ne_zero _).2 hc
  by_cases hg : g = 0
  · simp [hg]
  · rw [ord_mul P (x_sub_const_ne_zero _) (mul_ne_zero h0 hg), ord_mul P h0 hg, ord_const, ordw_eq_ord_add_ordw_one P hg, ordw_one_of_xp_eq_some hx, e_some hx]
    simp only [hg, mul_ne_zero (x_sub_const_ne_zero _) (mul_ne_zero h0 hg), false_or]
    omega
theorem ordw_nonneg_iff_mem_of_unramified (h : M.x ∈ P.1) (he : CoordinatisedFunctionField.e P = 1) : (g = 0 ∨ 0 ≤ formOrder₂ P g) ↔ M.κ c * g ∈ P.1 := by
  have hx := (xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨h, rfl⟩
  have h0 : M.κ c ≠ 0 := (map_ne_zero _).2 hc
  by_cases hg : g = 0
  · simp [hg]
  · rw [mem_iff_ord, ord_mul P h0 hg, ord_const, ordw_eq_ord_add_ordw_one P hg, ordw_one_of_xp_eq_some hx, he]
    simp [hg]
theorem ordw_nonneg_iff_valuation_lt_one_at_infinity (h : M.x ∉ P.1) : (g = 0 ∨ 0 ≤ formOrder₂ P g) ↔ P.1.valuation (M.x * (M.κ c * g)) < 1 := by
  have hx := (xp_eq_none_iff_x_not_mem P).2 h
  have h0 : M.κ c ≠ 0 := (map_ne_zero _).2 hc
  by_cases hg : g = 0
  · simp [hg]
  · rw [val_lt_one_iff, ord_mul P coordinate_x_ne_zero (mul_ne_zero h0 hg), ord_mul P h0 hg, ord_const, ordw_eq_ord_add_ordw_one P hg, ordw_one_of_xp_eq_none hx, e_none hx]
    simp only [hg, mul_ne_zero coordinate_x_ne_zero (mul_ne_zero h0 hg), false_or]
    omega
theorem mul_residue_eq_ord_mul_ev (a : k) (h : (M.x - M.κ a) * (M.κ c * g) ∈ P.1) : c * placeResidue P g = ord P (M.x - M.κ a) * CoordinatisedFunctionField.ev P ((M.x - M.κ a) * (M.κ c * g)) := by
  have h0 : M.κ c ≠ 0 := (map_ne_zero _).2 hc
  have h1 : (M.x - M.κ a) * g = M.κ c⁻¹ * ((M.x - M.κ a) * (M.κ c * g)) := by rw [map_inv₀]; field_simp
  have h2 : (M.x - M.κ a) * g ∈ P.1 := h1 ▸ P.1.mul_mem _ _ (const_mem_place₂ P _) h
  have h3 := res_mul_dlog_eq_ev_mul_ord P h2 (x_sub_const_ne_zero a)
  have h4 := x_sub_const_ne_zero (M := M) a
  rw [map_sub, dx_coordinate_eq_one, dx_const_eq_zero, show (M.x - M.κ a) * g * ((1 - 0) / (M.x - M.κ a)) = g by field_simp; ring, h1, place_ev_mul₂ P (const_mem_place₂ P _) h, place_ev_const] at h3
  rw [h3]; field_simp
end
def rationalLine (k : Type) [Field k] : CoordinatisedFunctionField k := { F := RatFunc k }
theorem rationalLine_ramification_eq_one (nrm : FunctionAndNormValues₂) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (P : (rationalLine k).FunctionFieldPlace) : CoordinatisedFunctionField.e P = 1 := by
  classical
  obtain ⟨hf, hs, -⟩ := (nrm k (rationalLine k)).2 (CoordinatisedFunctionField.xp P)
  have hd : (rationalLine k).deg = 1 := Module.finrank_self _
  rw [hd] at hs
  have := finsum_mem_eq_finite_toFinset_sum (fun Q => CoordinatisedFunctionField.e Q) hf
  have h2 := Finset.single_le_sum (f := fun Q => CoordinatisedFunctionField.e Q) (s := hf.toFinset) (fun Q _ => by have := one_le_ramificationIndex Q; omega) (a := P) (by simp)
  have h3 := one_le_ramificationIndex P
  have h4 := this.symm.trans hs
  omega
section
variable {p : ℕ} [Fact p.Prime]
theorem ord_eq_mul_relIndex_stabilizer (ska : EmbeddedFunctionFieldPlaces) (skc : RamificationIndexEqStabilizerIndex) {X : ClosedCurveField p} {N : CoordinatisedFunctionField (Qb p)} {e : N.F →ₐ[Qb p] X.Ω} {M : IntermediateField (Qb p) X.Ω} {V P u y} {m : ℕ} (h1 : e N.x ∈ M) (h2 : (M : Set X.Ω) ⊆ Set.range e)
    (v : IsPlaceTrivialOnConstants ℚ_[p] V) (o : Ovp e V P) (hu : IsUniformiserIn X M V u) (hy : y ≠ 0) (hv : V.valuation (e y) = V.valuation u ^ m) :
    ord P y = m * (X.PointwiseFixingSubgroup (Set.range e)).relIndex (X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ V) := by
  obtain ⟨-, -, -, ⟨w, hw⟩, b⟩ := (ska p X N e).2.2.2.2.2.2 V P v o
  have u' := (b w).1.1 hw
  obtain ⟨n0, b2⟩ := (b w).2 hw
  rw [b2 y hy, (skc p X N e M V u _ h1 h2 v hu u').2, ← pow_mul, ← zpow_natCast] at hv
  rw [zpow_right_injective₀ (zero_lt_iff.2 n0) u'.2.1.ne hv]
  push_cast; ring
variable {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g : ℕ} {S : NodalCurveWithGroup p Q g} {r : Q →* G} (L : NodalLayer S r)
theorem vertex_projection_one (v) : S.π v 1 = 1 := by simpa using S.mul v 1 (one_mem _) 1 (one_mem _)
theorem vertexField_subset_range_em (f v) : (S.M v : Set S.X.Ω) ⊆ Set.range (L.em f v) := fun z hz => (L.rng f v z).2 fun _ hs => hs.1 ⟨z, hz⟩
theorem range_em_eq_fixedPoints (f v) : Set.range (L.em f v) = {z | ∀ s ∈ S.J r.ker v, s z = z} := Set.ext (L.rng f v)
theorem ramification_eq_one_off_branch (nrm : FunctionAndNormValues₂) (ska : EmbeddedFunctionFieldPlaces) (skc : RamificationIndexEqStabilizerIndex) {f v V P} (hV : V ∈ S.X.PP S.t S.Bᶜ) (o : Ovp (L.em f v) V P) (hπ : ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M v), s • V = V → S.π v s = 1) : CoordinatisedFunctionField.e P = 1 := by
  let e0 : (rationalLine (Qb p)).F →ₐ[Qb p] S.X.Ω := (L.em f v).comp (IsScalarTower.toAlgHom (Qb p) (RatFunc (Qb p)) _)
  have t0 : e0 (rationalLine (Qb p)).x = S.t := L.tx f v
  obtain ⟨P0, o0, -⟩ := (ska p S.X _ e0).1 V hV.1
  obtain ⟨-, a0, -, -, b0⟩ := (ska p S.X _ e0).2.2.2.2.2.2 V P0 hV.1 o0
  obtain ⟨-, a, -⟩ := (ska p S.X _ (L.em f v)).2.2.2.2.2.2 V P hV.1 o
  have x0 := (o0 _).2 (t0 ▸ hV.2.1)
  have x1 := (o _).2 (L.tx f v ▸ hV.2.1)
  have h1 := rationalLine_ramification_eq_one nrm P0
  rw [e_some ((xp_eq_some_iff_mem_and_ev_eq P0 _).2 ⟨x0, rfl⟩)] at h1
  have hu := (b0 _).1.1 (isUnif_of_ord P0 h1)
  rw [e_some ((xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨x1, rfl⟩), ord_eq_mul_relIndex_stabilizer ska skc (M := e0.fieldRange) (m := 1) ⟨_, t0.trans (L.tx f v).symm⟩ (by rintro _ ⟨z, rfl⟩; exact ⟨_, rfl⟩) hV.1 o hu (x_sub_const_ne_zero _)
    (by rw [pow_one, map_sub e0, map_sub (L.em f v), a _ x1, a0 _ x0, t0, L.tx, AlgHom.commutes, AlgHom.commutes]), Subgroup.relIndex_eq_one.2, Nat.cast_one, one_mul]
  rintro s ⟨h2, h3⟩
  have h4 := S.et v V hV s (by rintro ⟨z, rfl | ⟨z, rfl⟩⟩; exacts [h2 ⟨_, _, t0⟩, h2 ⟨_, e0.fieldRange.algebraMap_mem z⟩]) h3
  rintro ⟨z, hz⟩
  exact (L.rng f v z).1 hz s ⟨h4, by rw [hπ s h4 h3]; exact one_mem _⟩
theorem ord_coordinate_eq_mul_ker_index (ska : EmbeddedFunctionFieldPlaces) (skc : RamificationIndexEqStabilizerIndex) {f b P} (o : Ovp (L.em f (S.vx b)) (S.P b) P) (h0 : ∃ (M : CoordinatisedFunctionField (Qb p)) (e : M.F →ₐ[Qb p] S.X.Ω), Set.range e = S.M (S.vx b))
    (hJ : ∀ s, s ∈ S.X.PointwiseFixingSubgroup {z | ∀ s ∈ S.J r.ker (S.vx b), s z = z} ↔ s ∈ S.J r.ker (S.vx b))
    (hI : ∀ q, (∃ s ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)), s • S.P b = S.P b ∧ S.π (S.vx b) s = q) ↔ ∃ a, S.y b a = q) :
    ord P ((L.X.C _).x - (L.X.C _).κ (S.X.ev (S.P b) S.t)) = S.e b * (r.comp (S.y b)).ker.index := by
  obtain ⟨M, e0, h0⟩ := h0
  obtain ⟨hV, -, -, hm, -⟩ := S.marking₂ b
  obtain ⟨P0, o0, -⟩ := (ska p S.X _ e0).1 _ hV.1
  obtain ⟨-, -, -, ⟨w, hw⟩, b0⟩ := (ska p S.X _ e0).2.2.2.2.2.2 _ P0 hV.1 o0
  have hu := (b0 _).1.1 hw
  rw [h0] at hu
  rw [ord_eq_mul_relIndex_stabilizer ska skc (L.tx f _ ▸ (S.curveCondition _).1) (vertexField_subset_range_em L f _) hV.1 o hu (x_sub_const_ne_zero _) (by rw [← hm _ hu, map_sub, L.tx, AlgHom.commutes]; rfl)]
  congr 2
  let φ : ↥(S.X.PointwiseFixingSubgroup (S.M (S.vx b)) ⊓ MulAction.stabilizer _ (S.P b)) →* G := MonoidHom.mk' (fun s => r (S.π (S.vx b) s)) fun s s' => by
    rw [← map_mul, ← S.mul _ _ s.2.1 _ s'.2.1]; rfl
  have h1 : (S.X.PointwiseFixingSubgroup (Set.range (L.em f (S.vx b)))).subgroupOf _ = φ.ker := by
    ext s
    rw [Subgroup.mem_subgroupOf, range_em_eq_fixedPoints, hJ]
    exact ⟨fun h => h.2, fun h => ⟨s.2.1, h⟩⟩
  have h2 : φ.range = (r.comp (S.y b)).range := by
    ext γ
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨a, ha⟩ := (hI _).1 ⟨s, s.2.1, s.2.2, rfl⟩
      exact ⟨a, congrArg r ha⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨s, h3, h4, h5⟩ := (hI _).2 ⟨a, rfl⟩
      exact ⟨⟨s, h3, h4⟩, congrArg r h5⟩
  rw [Subgroup.relIndex, h1, Subgroup.index_ker, Subgroup.index_ker, h2]
theorem ker_comp_edge_ends_eq (i) : (r.comp (S.y (i, false))).ker = (r.comp (S.y (i, true))).ker := by
  ext a
  have := eq_inv_of_mul_eq_one_right (S.edge i a)
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, this, map_inv, map_mul, inv_eq_one, conj_eq_one_iff]
end
theorem coverLayerFormsCriterion_of_ordResidueByLogDeriv : FunctionAndNormValues₂ → InertiaAtMarkedPoint → DualisingSheafSections → EmbeddedFunctionFieldPlaces → VertexFunctionFields → RamificationIndexEqStabilizerIndex → OrdResidueByLogDeriv → NodalLayerPointsFunctions → CoverLayerFormsCriterion := by
  classical
  intro nrm ine _ ska skb skc _ dc1 p _ _ Q G _ _ _ _ _ _ _ g h r x hp hl S L H
  obtain ⟨d1, d2, -, d4⟩ := dc1 p Q G g h r x hp hl S L
  have kb := skb p Q G g h r x hp hl S
  let c : Fin (S.r + 1) → Qb p := fun v => algebraMap ℚ_[p] _ ((S.u v : ℤ_[p]) : ℚ_[p])
  have hu : ∀ v, ((S.u v : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun v => by simp
  have hc : ∀ v, c v ≠ 0 := fun v => (map_ne_zero _).2 (hu v)
  have hs : ∀ w f v, L.sc w f v = L.em f v ((L.X.C _).κ (c v) * w _) := fun w f v => by
    rw [map_mul, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]; rfl
  have hy : ∀ w f v a, (S.t - S.X.c a) * L.sc w f v = L.em f v (((L.X.C _).x - (L.X.C _).κ a) * ((L.X.C _).κ (c v) * w _)) := fun w f v a => by
    rw [map_mul, map_sub, AlgHom.commutes, L.tx, hs]; rfl
  have k1 : ∀ w f v V, IsPlaceTrivialOnConstants ℚ_[p] V → ((w (L.pt f v V).1 = 0 ∨ 0 ≤ NodalCurve.lo w (L.pt f v V)) ↔ (V ∈ S.X.PP S.t S.Bᶜ → L.sc w f v ∈ V) ∧
      (V ∈ S.X.PP S.t S.B → ∀ y, y = (S.t - S.X.c (S.X.ev V S.t)) * L.sc w f v → y ∈ V ∧ (S.IsMarkedPlaceAtVertex v V ∨ V.valuation y < 1)) ∧ (S.t ∉ V → V.valuation (S.t * L.sc w f v) < 1)) := by
    intro w f v V hV
    obtain ⟨e1, -, -, e2, -⟩ := d4 f v V hV
    obtain ⟨P, o, e3⟩ := L.exists_place_over_layer_point hV e1
    obtain ⟨-, -, b1, b2, -⟩ := kb v
    obtain ⟨-, a, a', -⟩ := (ska p S.X _ (L.em f v)).2.2.2.2.2.2 V P hV o
    have lt : ∀ y, V.valuation (L.em f v y) < 1 ↔ P.1.valuation y < 1 := fun y => by
      have := a' 1 y
      simp only [map_one] at this
      rw [← not_le, ← not_le, this]
    unfold NodalCurve.lo
    simp only [e2]
    rw [e3, hy]
    simp only [forall_eq, lt, ← o _]
    by_cases ht : S.t ∈ V
    · have x1 := (o _).2 (L.tx f v ▸ ht)
      by_cases hB : S.X.ev V S.t ∈ S.B
      · have n1 : V ∈ S.X.PP S.t S.B := ⟨hV, ht, hB⟩
        have n2 : V ∉ S.X.PP S.t S.Bᶜ := fun h => h.2.2 hB
        have e4 := a _ x1
        rw [L.tx] at e4
        simp only [n1, n2, ht, ← e4, mem_place_iff_ord_nonneg₂, val_lt_one_iff, ← le_ordw_iff_le_ord_coordinate_mul P (hc v) _ x1]
        by_cases hm : S.IsMarkedPlaceAtVertex v V <;> by_cases h0 : w (L.cm f v) = 0 <;> simp [hm, h0]
        omega
      · have n1 : V ∈ S.X.PP S.t S.Bᶜ := ⟨hV, ht, hB⟩
        have n2 : V ∉ S.X.PP S.t S.B := fun h => hB h.2.2
        have hm : ¬ S.IsMarkedPlaceAtVertex v V := fun h => n2 (b2 V h)
        rw [hs, ← o _, ← ordw_nonneg_iff_mem_of_unramified P (hc v) _ x1 (ramification_eq_one_off_branch L nrm ska skc n1 o (b1 V hV hm))]
        simp [n1, n2, ht, hm]
    · have x1 : (L.X.C _).x ∉ P.1 := fun h => ht (L.tx f v ▸ (o _).1 h)
      have n1 : ∀ Z, V ∉ S.X.PP S.t Z := fun Z h => ht h.2.1
      have hm : ¬ S.IsMarkedPlaceAtVertex v V := fun h => n1 _ (b2 V h)
      have e5 : S.t * L.sc w f v = L.em f v ((L.X.C _).x * ((L.X.C _).κ (c v) * w _)) := by rw [map_mul, L.tx, hs]
      rw [e5, lt, ← ordw_nonneg_iff_valuation_lt_one_at_infinity P (hc v) _ x1]
      simp [n1, ht, hm]
  let R : L.X.Fn → L.X.Pt → Qb p := fun w z => placeResidue z.2 (w z.1)
  have k2 : ∀ w, (∀ z : L.X.Pt, w z.1 = 0 ∨ 0 ≤ NodalCurve.lo w z) → ∀ f b, algebraMap _ ℂ_[p] (R w (L.pt f (S.vx b) (S.P b))) = (r.comp (S.y b)).ker.index * S.rs (L.sc w) f b := by
    intro w hw f b
    have hV := (S.marking₂ b).1
    obtain ⟨P, o, e3⟩ := L.exists_place_over_layer_point hV.1 (d4 f (S.vx b) _ hV.1).1
    obtain ⟨⟨M, e0, -, b0, -⟩, b1, -⟩ := kb (S.vx b)
    obtain ⟨-, a, -⟩ := (ska p S.X _ (L.em f _)).2.2.2.2.2.2 _ P hV.1 o
    have m := (((k1 w f (S.vx b) _ hV.1).1 (hw _)).2.1 hV _ rfl).1
    rw [hy, ← o _] at m
    have e4 := mul_residue_eq_ord_mul_ev P (hc _) _ _ m
    rw [ord_coordinate_eq_mul_ker_index L ska skc o ⟨M, e0, b0⟩ b1 (ine p Q g S b hp).2, a _ m, ← hy] at e4
    have e5 := congrArg (algebraMap _ ℂ_[p]) e4
    have e6 : zC p ((S.u (S.vx b))⁻¹ : ℤ_[p]ˣ) * algebraMap _ ℂ_[p] (c (S.vx b)) = 1 := by
      have : algebraMap _ ℂ_[p] (c (S.vx b)) = zC p (S.u (S.vx b)) := (IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) ℂ_[p] _).symm
      rw [this, ← map_mul, Units.inv_mul, map_one]
    simp only [map_mul, Int.cast_mul, Int.cast_natCast, map_natCast] at e5
    rw [e3, NodalCurveWithGroup.rs]
    change algebraMap _ ℂ_[p] (placeResidue P (w _)) = _ * (_ * _ * algebraMap (Qb p) ℂ_[p] (S.X.ev _ _))
    linear_combination zC p ((S.u (S.vx b))⁻¹ : ℤ_[p]ˣ) * e5 - algebraMap _ ℂ_[p] (placeResidue P (w _)) * e6
  have k3 : ∀ w, (∀ z : L.X.Pt, w z.1 = 0 ∨ 0 ≤ NodalCurve.lo w z) → ∀ f i, (S.rs (L.sc w) (f * S.τ i) (i, false) + S.rs (L.sc w) f (i, true) = 0 ↔
      R w (L.pt (f * S.τ i) (S.vx (i, false)) (S.P (i, false))) + R w (L.pt f (S.vx (i, true)) (S.P (i, true))) = 0) := by
    intro w hw f i
    have n : ((r.comp (S.y (i, true))).ker.index : ℂ_[p]) ≠ 0 := by
      rw [Subgroup.index_ker]; exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [← map_eq_zero (algebraMap (Qb p) ℂ_[p]), map_add, k2 w hw, k2 w hw, ker_comp_edge_ends_eq, ← mul_add, mul_eq_zero, or_iff_right n]
  constructor
  · rintro ⟨l1, l2⟩
    obtain ⟨w, hw, -⟩ := d2 (fun f v => algebraMap ℚ_[p] _ ((S.u v : ℤ_[p]) : ℚ_[p])⁻¹ * H f v) fun f f' v s hs e => by
      have := (l1 (f' * S.π v s) v).1 (f * (f' * S.π v s)⁻¹) (by rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel])
      rw [inv_mul_cancel_right] at this
      rw [map_mul, s.commutes, this, (l1 f' v).2.1 s hs]
    obtain rfl : L.sc w = H := by
      funext f v
      rw [NodalLayer.sc, hw, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hu v), map_one, one_mul]
    have w1 : ∀ z : L.X.Pt, w z.1 = 0 ∨ 0 ≤ NodalCurve.lo w z := fun z => by
      obtain ⟨f, v, V, hV, rfl⟩ := d1 z
      exact (k1 w f v V hV).2 ⟨(l1 f v).2.2.1 V, (l1 f v).2.2.2.1 V, (l1 f v).2.2.2.2 V hV⟩
    refine ⟨w, ⟨w1, fun η => ?_⟩, rfl⟩
    obtain ⟨f, i, e⟩ := (L.nd _ _).1 ⟨η, rfl, rfl⟩
    have := (k3 w w1 f i).1 (l2 f i)
    change R w _ = -R w _
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> linear_combination this
  · rintro ⟨w, ⟨w1, w2⟩, rfl⟩
    refine ⟨fun f v => ⟨fun o ho => ?_, fun s hs => ?_, fun V hV => ((k1 w f v V hV.1).1 (w1 _)).1 hV, fun V hV => ((k1 w f v V hV.1).1 (w1 _)).2.1 hV,
      fun V hV => ((k1 w f v V hV).1 (w1 _)).2.2⟩, fun f i => (k3 w w1 f i).2 ?_⟩
    · exact congrArg (_ * ·) (L.mv w (o * f) f v 1 (one_mem _) (by rw [vertex_projection_one, mul_one, map_mul, MonoidHom.mem_ker.1 ho, one_mul]))
    · rw [NodalLayer.sc, map_mul, s.commutes]
      exact congrArg (_ * ·) (L.mv w _ f v s hs rfl)
    · obtain ⟨η, e1, e2⟩ := (L.nd _ _).2 ⟨f, i, rfl⟩
      have : R w _ = -R w _ := w2 η
      rw [← e1, ← e2, this, add_neg_cancel]
end ProPGrothendieck.NodalCurveReduction
