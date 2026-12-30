import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.LocalFibre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.TwistedCanonical
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.FormInjectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.TrivialAutomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.Eigenvectors

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem place_eq_of_ws_single_le {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    (h : ∀ E : FunctionFieldAdelesRiemannRoch.Dv k F, deg E = 2 → dm k (LL E) ≤ 1) (P R : Place k F) (l : FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F) ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single R 1)) : P = R := by
  classical
  by_contra n
  have d : deg (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv k F) = 2 := by rw [deg_add, deg_single, deg_single]; rfl
  have := finiteDimensional_WS (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv k F)
  have e := Submodule.finrank_mono (show FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F) ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 + Finsupp.single R 1) from fun ω m =>
    (mem_formSubspaceOfDivisor_iff _ _).2 (or_iff_not_imp_left.2 fun o U => by
      have a := ((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left o U
      have b := ((mem_formSubspaceOfDivisor_iff _ _).1 (l m)).resolve_left o U
      simp only [Finsupp.add_apply, Finsupp.single_apply] at a b ⊢
      split_ifs at a b ⊢ with x y
      · exact (n (x.trans y.symm)).elim
      all_goals omega))
  have a := riemann_roch₂ (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F)
  have b := riemann_roch₂ (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv k F)
  have c := dim_riemannRoch_mono (zero_le_single_place P)
  have := h _ d
  rw [dm_WW_eq_finrank_WS] at a b
  rw [dim_riemannRoch_zero] at c
  rw [deg_single] at a
  omega
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {A A' : Cu X Q}
theorem curveData_eq_of_same_groupMap (j : A'.J = A.J) (e : A'.π = A.π) : (A.IsProPGroupOfCurve₂ → A'.IsProPGroupOfCurve₂) ∧ A'.IsCuspPlace = A.IsCuspPlace ∧ A'.HasWeight₂ = A.HasWeight₂ ∧ A'.LayerFunctionSet = A.LayerFunctionSet := by
  cases A; cases A'; cases j; cases e; exact ⟨id, rfl, rfl, rfl⟩
theorem mp_of_stabilizers_mem (nc : ∀ V, ¬ A.IsCuspPlace V) {t : X.Ω} {B : Set (Qb p)} (ht : Transcendental (Qb p) t) (f : B.Finite) (n : B.Nonempty) (m : t ∈ A.LayerFunctionSet ⊤)
    (u : ∀ W ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • W = W → s ∈ A.J) : IsUnramifiedContinuousMap X t B A.J A.π :=
  ⟨⟨ht, f, A.mp.rc.2.2.1, rfl, A.mp.rc.2.2.2.2.1, A.mp.rc.2.2.2.2.2.1, fun W w s a b => ⟨u W w s a b, rfl⟩⟩, fun s a => mem_Fx_singleton_iff.2 (m s ⟨a, trivial⟩), n, A.mp.mul, A.mp.con,
    fun V v s a b => by_contra fun c => nc V ⟨v.1, s, a, b, c⟩⟩
theorem exists_eq_sum_of_wv (hp : p ≠ 2) (ga : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ (⊤ : Subgroup Q)) {m n : ℕ} {e : Fin m → Q → ℂ_[p]} {l : Fin n → Q → ℂ_[p]} (he : ∀ i, A.HasWeight₂ ⊤ 0 (e i)) (hl : ∀ i, A.HasWeight₂ ⊤ 1 (l i))
    (un : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃! a : (Fin m → ℂ_[p]) × (Fin n → ℂ_[p]), ∀ u ∈ (⊤ : Subgroup Q), c u = ∑ i, a.1 i * e i u + ∑ i, a.2 i * l i u) {c} (hc : A.HasWeight₂ ⊤ 1 c) : ∃ b : Fin n → Qb p, ∀ u, c u = ∑ i, b i * l i u := by
  obtain ⟨b, h⟩ := exists_eq_sum_mul_of_wv hp ga he hl un hc
  obtain ⟨S, f, k⟩ := nearOne_and (nearOne_and ga hc.2) (nearOne_forall fun i => (hl i).2)
  obtain ⟨U, hU⟩ := p3_op' hp A.mp.rc.1 f
  choose a ha using fun i => axSenTateInvariants_holds p U (b i) fun σ m => by
    obtain ⟨s, s1, rfl⟩ := (hU σ).1 m
    obtain ⟨⟨⟨κ, g, -⟩, k1⟩, k3⟩ := k s s1
    have z : zC p (X.χ s) ≠ 0 := ((X.χ s).isUnit.map (zC p)).ne_zero
    have := (un c hc.1).unique (y₁ := (0, fun i => (X.res s)⁻¹ • b i)) (y₂ := (0, b)) (fun u m => MulAction.injective (X.res s) (mul_left_cancel₀ z (by
      have y := k1 κ g u m
      rw [h _ trivial, pow_one] at y
      simp only [k3 _ κ g u m, pow_one] at y
      have w : ∀ x : ℂ_[p], X.res s • (X.res s)⁻¹ • x = x := smul_inv_smul _
      refine y.symm.trans ?_
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Finset.smul_sum, smul_mul' (X.res s), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [w]
      exact mul_left_comm _ _ _))) fun u m => by simpa using h u m
    exact (inv_smul_eq_iff.1 (congrFun (congrArg Prod.snd this) i)).symm
  exact ⟨a, fun u => by simpa only [ha] using h u trivial⟩
variable (hp : p ≠ 2) (nc : ∀ V, ¬ A.IsCuspPlace V) {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (hL : L = A.LayerFunctionSet ⊤) (tL : A.t ∈ L)
include hp nc hL
theorem dx_ne_zero_and_lw_iff_mem_ws : dx (Qb p) L ⟨A.t, tL⟩ ≠ 0 ∧ ∀ f : L, A.Lw ⊤ f ↔ f * dx (Qb p) L ⟨A.t, tL⟩ ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L) := by
  obtain ⟨ht, k⟩ := eigenvector_mul_regular_iff_mem_differentials hp nc (O := ⊤) hL (M := 0) one_ne_zero (h := 1) (D := 0) (by simp) (by simp [ord_one]) tL
  exact ⟨ht, fun f => (and_iff_right (hL.le f.2)).trans (by simpa only [one_mul, cwR] using k f)⟩
variable {W : X.ValuationRings} {P : Place (Qb p) L} (hW : W.comap (algebraMap L _) = P.1) {f : L} (l : A.Lw ⊤ f)
include hW l
theorem eval_ne_zero_iff_ord_mul_differential_eq_zero (w : W ∈ X.PP A.t A.Bᶜ) : X.ev W f ≠ 0 ↔ f ≠ 0 ∧ formOrder₂ P (f * dx (Qb p) L ⟨A.t, tL⟩) = 0 := by
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp ⊤ := hL ▸ fx_LO_eq_co_sub hp ⊤
  have m := l.2.1 ⟨W, w⟩
  rw [ne_eq, ev_eq_zero_iff_valuation_lt_one w.1 m, i4_lt hW, not_or]
  refine and_congr_right fun f0 => ?_
  rw [ordw_mul_eq_ord_add_ordw _ f0 (dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL).1, basePoints_aux (τ := ⟨A.t, tL⟩) hW hp (fx ▸ co_rc0 A.mp ⊤) w]
  have := (i4_mem hW f).1 m
  omega
theorem rg_iff_ordw_eq_zero (v : IsPlaceTrivialOnConstants ℚ_[p] W) (w : W ∉ X.PP A.t A.Bᶜ) : A.IsRegularAtPlace ⊤ f W ↔ f ≠ 0 ∧ formOrder₂ P (f * dx (Qb p) L ⟨A.t, tL⟩) = 0 := by
  have k : ∀ a a', IsParameterWithDlog A.t A.B W a a' → (X.ev W (a' * f) ≠ 0 ∨ (¬ A.IsCuspPlace W ∧ PadicSimpsonCocycles.IsUniformiserIn X (A.LayerFunctionSet ⊤) W (a' * f)) ↔ f ≠ 0 ∧ formOrder₂ P (f * dx (Qb p) L ⟨A.t, tL⟩) = 0) := fun a a' k => by
    have c := (l.2.2 W a a' k).2.resolve_left (nc W)
    rw [or_iff_right (not_not.2 ((ev_eq_zero_iff_valuation_lt_one v (l.2.2 W a a' k).1).2 c)), and_iff_right (nc W)]
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (τ := ⟨A.t, tL⟩) hW A.mp.rc.1 k
    rw [← IntermediateField.coe_mul] at c ⊢
    refine ⟨fun b => ?_, fun ⟨f0, b⟩ => ⟨hL.le (u * f).2, c, fun z m q => ?_⟩⟩
    · obtain ⟨z, z0, z1⟩ := exists_ord_eq P 1
      have q := b.2.2 z (hL.le z.2) ((i4_lt hW z).2 (.inr z1.ge))
      have f0 : f ≠ 0 := fun e => z0 (by simpa [e] using q)
      rw [i4_le hW z0 (mul_ne_zero u0 f0)] at q
      have := ((i4_lt hW _).1 c).resolve_left (mul_ne_zero u0 f0)
      rw [ord_mul P u0 f0] at q this
      exact ⟨f0, by rw [ordw_mul_eq_ord_add_ordw _ f0 (dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL).1]; omega⟩
    obtain ⟨z, rfl⟩ : ∃ z' : L, z'.1 = z := ⟨⟨z, hL.ge m⟩, rfl⟩
    rcases eq_or_ne z 0 with rfl | z0
    · simp
    have := ((i4_lt hW _).1 q).resolve_left z0
    rw [ordw_mul_eq_ord_add_ordw _ f0 (dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL).1] at b
    rw [i4_le hW z0 (mul_ne_zero u0 f0), ord_mul P u0 f0]
    omega
  refine ⟨fun r => ?_, fun r a a' m => (k a a' m).2 r⟩
  by_cases m : A.t ∈ W
  · exact (k _ _ (.inl ⟨⟨v, m, not_not.1 fun n => w ⟨v, m, n⟩⟩, rfl, rfl⟩)).1 (r _ _ (.inl ⟨⟨v, m, not_not.1 fun n => w ⟨v, m, n⟩⟩, rfl, rfl⟩))
  · exact (k _ _ (.inr ⟨v, m, rfl, rfl⟩)).1 (r _ _ (.inr ⟨v, m, rfl, rfl⟩))
omit hW l in
theorem nh_of_ws_single_separates (h : ∀ P R : Place (Qb p) L, FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L) ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single R 1) → P = R) : A.NonhyperellipticSeparation := fun V W k => by
  classical
  have tL : A.t ∈ L := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp ⊤ := hL ▸ fx_LO_eq_co_sub hp ⊤
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn (L := L) ⟨_, ‹_›, ‹_›, rfl⟩
  obtain ⟨P, a⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) V.1).1 V.2.1
  obtain ⟨R, b⟩ := (pl_iff_exists_place_comap_eq₂ (L := L) W.1).1 W.2.1
  obtain ⟨d0, lw⟩ := dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL
  obtain rfl := h P R fun ω m => (mem_formSubspaceOfDivisor_iff _ _).2 (or_iff_not_imp_left.2 fun o U => by
    have z := differentials_anti (zero_le_single_place P) m
    have l := (lw (ω / _)).2 (by rwa [div_mul_cancel₀ _ d0])
    have c := mt (k _ l)
    rw [← ne_eq, ← ne_eq, eval_ne_zero_iff_ord_mul_differential_eq_zero hp nc hL tL a l V.2, eval_ne_zero_iff_ord_mul_differential_eq_zero hp nc hL tL b l W.2, div_mul_cancel₀ _ d0] at c
    have x := ((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left o P
    have y := ((mem_formSubspaceOfDivisor_iff _ _).1 z).resolve_left o U
    rw [Finsupp.single_eq_same] at x
    rw [Finsupp.single_apply]
    split_ifs with e
    · subst e
      exact y.lt_of_ne fun e => by have := (c ⟨div_ne_zero o d0, e.symm⟩).2; omega
    · exact y)
  obtain ⟨s, s1, s2⟩ := (comap_eq_comap_iff_exists_smul_eq (L := L) V.1 W.1).1 (b.trans a.symm)
  exact ⟨s, fx.le s1, s2⟩
end
end ProPGrothendieck.HyperbolicCurves
