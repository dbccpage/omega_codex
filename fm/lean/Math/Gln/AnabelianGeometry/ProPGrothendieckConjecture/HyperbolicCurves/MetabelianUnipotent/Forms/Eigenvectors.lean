import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.TwistedCanonicalMovingPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
variable (A) in
def rzE (O : OpenSubgroup Q) (η : Q → Qb p) (f : X.Ω) : Prop := ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, X.c (η (A.π s)) * s f = f
theorem cocycle_forms_eq_eigenforms (hp : p ≠ 2) [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (tg : A.IsProPGroupOfCurve₂) (O : OpenSubgroup Q)
    {ζ : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ 0) {M : ℕ} (hM : ∀ u ∈ O.toSubgroup, ζ u ^ p ^ M = 1) {η : Q → Qb p} (hη : ∀ u ∈ O, algebraMap _ ℂ_[p] (η u) = ζ u) :
    (∃ Y, Y ≠ 0 ∧ rzE A O η Y) ∧ (∀ G, rzE A O η G → cwR A G → ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c ∧ ∀ V, A.bz ζ c V = X.ev V G) ∧
      ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c → ∀ φ : ℂ_[p] →ₗ[Qb p] Qb p, ∃ H, rzE A O η H ∧ cwR A H ∧ ∀ V, φ (A.bz ζ c V) = X.ev V H := by
  have ga := galoisActionAndLayers_holds
  have we := weightsZeroAndOne_holds
  have C := fun N => (co_holds p X hp _ _ _ Q _ A.mp N).2
  have ij : Function.Injective (algebraMap (Qb p) ℂ_[p]) := RingHom.injective _
  have ηm : ∀ a ∈ O, ∀ b ∈ O, η (a * b) = η a * η b := fun a ha b hb => ij (by rw [map_mul, hη _ ha, hη _ hb, hη _ (mul_mem ha hb), (z.2.2.2 a ha b hb).1])
  have ηM : ∀ u ∈ O, η u ^ p ^ M = 1 := fun u hu => ij (by rw [map_pow, hη _ hu, hM u hu, map_one])
  obtain ⟨N, hN⟩ := d1_ker O z hM
  have ηN : ∀ u ∈ N, η u = 1 := fun u hu => ij (by rw [hη _ (hN u hu).1, (hN u hu).2, map_one])
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨ι, _, _, q, σ, hq, σ1, hσ⟩ := exists_transversal_perm_action O.toSubgroup N.toSubgroup inferInstance
  choose s sJ sq using fun i => (ga p X hp _ A tg).1 (q i)
  obtain rfl : q = fun i => A.π (s i) := funext fun i => (sq i).symm
  have hs : ∀ i, s i ∈ A.LayerAutomorphismSet O.toSubgroup := fun i => ⟨sJ i, hq i⟩
  obtain ⟨Y, y1, Y0⟩ := exists_resolvent_ne_zero₃ hs hσ hp σ1 (η := η) fun u hu o => by simpa [o, zero_pow (prime_pow_ne_zero₂ _)] using ηM u hu
  obtain ⟨m', n', e0, l, H, -, w1, w2, w3, w4⟩ := we p X hp _ A tg N
  have gH := fun j => (w1 (H j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  have rs : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c → NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c ∧ A.bz 1 c = A.bz ζ c := fun c h => by
    have := d1_mono (ψ' := 1) (fun u hu => (hN u hu).1) h fun u hu => (hN u hu).2.symm
    exact ⟨this, (C N.toOpenSubgroup 1 c this).1 ζ c (fun u hu => (hN u hu).2.symm) fun _ _ => rfl⟩
  have cd : (Fintype.card ι : ℂ_[p]) ≠ 0 := by simp
  have pj : ∀ f, cwR A f → ∀ W : A.P, ∑ i, ζ (A.π (s i)) * X.ev (cwT (sJ i) W) f = X.ev W (∑ i, X.c (η (A.π (s i))) * s i f) := fun f h W => by
    rw [eval_sum_const_mul W.2.1 _ fun i => (simplePolesAtCusps_apply (sJ i) h).1 W]
    simp only [eval_translate_place _ W h, PadicComplex.coe_eq, map_sum, map_mul, hη _ (hq _)]
  refine ⟨⟨_, Y0, fun γ => resolvent_eigenvector hs hσ ηm ηN y1⟩, fun G g1 g2 => ?_, fun c zc φ => ?_⟩
  · obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((w1 G).1 ⟨fun γ h => by
      simpa [ηN _ h.2] using g1 γ ⟨h.1, (hN _ h.2).1⟩, g2⟩)
    obtain ⟨s3, s4⟩ := cocycle_sum_smul_and_form_sum (A := A) hp N.toOpenSubgroup Finset.univ (fun k => v k) fun i => (w3 i).1.1
    have k1 : ∀ W, A.bz 1 (∑ k, (v k : ℂ_[p]) • l k) W = X.ev W G := fun W => by
      simp only [Algebra.smul_def, ← c_eq_algebraMap₂] at hv
      rw [s4, ← hv, eval_sum_const_mul W.2.1 _ fun j => (gH j).2.1 W]
      simp only [(w3 _).2, PadicComplex.coe_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    obtain ⟨c, zc, hc⟩ := exists_cocycle_twisted_transfer N z hN hq hσ s3
    have b0 : CocycleForm X A.t A.B A.π ζ 0 = 0 := by simpa using (C O ζ 0 z).2.1 1 0 z
    refine ⟨_, d1_lin (Fintype.card ι : ℂ_[p])⁻¹ zc z, fun W => (congrFun ((C O ζ c zc).2.1 _ 0 z) W).trans ?_⟩
    rw [b0, add_zero]
    change _ * A.bz ζ _ W = _
    rw [← (rs c zc).2, bz_eq_sum_of_eq_sum_conj hp N sJ _ s3 hc]
    simp only [k1, pj _ g2, g1 _ (hs _)]
    rw [place_ev_sum W.2.1 _ _ fun _ _ => g2.1 W]
    simp only [PadicComplex.coe_eq, map_sum]
    simp [cd]
  obtain ⟨zn, en⟩ := rs c zc
  obtain ⟨⟨a1, a2⟩, ha, -⟩ := w4 c zn
  obtain ⟨s1, s2⟩ := cocycle_sum_smul_and_form_sum (A := A) hp N.toOpenSubgroup Finset.univ a1 fun i => (w2 i).1.1
  obtain ⟨s3, s4⟩ := cocycle_sum_smul_and_form_sum (A := A) hp N.toOpenSubgroup Finset.univ a2 fun i => (w3 i).1.1
  have k1 : ∀ W, A.bz 1 c W = ∑ k, a2 k * X.ev W (H k) := fun W => by
    have := (C N.toOpenSubgroup 1 c zn).1 1 ((1 : ℂ_[p]) • ∑ i, a1 i • e0 i + ∑ i, a2 i • l i) (fun _ _ => rfl) fun u hu => by simpa using ha u hu
    rw [(C N.toOpenSubgroup 1 _ s1).2.1 _ _ s3] at this
    unfold Cu.bz at *
    rw [this, s2, s4]
    simp [(w2 _).2, (w3 _).2]
  have k2 := bz_eq_sum_of_eq_sum_conj hp N sJ (fun i => (Fintype.card ι : ℂ_[p])⁻¹ * ζ (A.π (s i))) (c := c) zn fun u hu => by
    have : ∀ i, ζ (A.π (s i)) * ζ (A.π (s i))⁻¹ = 1 := fun i => by rw [← (z.2.2.2 _ (hq i) _ (inv_mem (hq i))).1, mul_inv_cancel, z.2.2.1]
    rw [Finset.sum_congr (g := fun _ => (Fintype.card ι : ℂ_[p])⁻¹ * c u) rfl fun i _ => by
      rw [d1_conj zc (hs i).2 (hN u hu).1 (hN u hu).2, mul_assoc, ← mul_assoc (ζ _), this, one_mul]]
    simp [cd]
  have k3 : ∀ W : A.P, A.bz ζ c W = ∑ k, ((Fintype.card ι : ℂ_[p])⁻¹ * a2 k) * (X.ev W (∑ i, X.c (η (A.π (s i))) * s i (H k)) : ℂ_[p]) := fun W => by
    rw [← en, k2]
    simp only [k1, ← pj _ (gH _).2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have k4 := fun k => (w1 (∑ i, X.c (η (A.π (s i))) * s i (H k))).2
    (Submodule.sum_mem _ fun i _ => by rw [c_eq_algebraMap₂, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ ((w1 _).1 (lw_map_of_mem_J (sJ i) (gH k))))
  have k5 := fun k γ => resolvent_eigenvector (γ := γ) hs hσ ηm ηN (gH k).1
  refine ⟨∑ k, X.c (φ ((Fintype.card ι : ℂ_[p])⁻¹ * a2 k)) * ∑ i, X.c (η (A.π (s i))) * s i (H k), fun γ m => ?_, ((w1 _).2
    (Submodule.sum_mem _ fun k _ => by rw [c_eq_algebraMap₂, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ ((w1 _).1 (k4 k)))).2, fun W => ?_⟩
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, (mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_and_constants m.1)).2, mul_left_comm, k5 k γ m]
  · rw [k3, eval_sum_const_mul W.2.1 _ fun k => (k4 k).2.1 W, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PadicComplex.coe_eq, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
section
variable (hp : p ≠ 2) (nc : ∀ V, ¬ A.IsCuspPlace V) {O : OpenSubgroup Q} {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (hL : L = A.LayerFunctionSet O.toSubgroup) {M : ℕ} {Y : X.Ω} (Y0 : Y ≠ 0) {η : Q → Qb p}
include hp nc hL Y0
theorem exists_divisor_of_eigenvector_pow (η1 : η 1 = 1) (ηM : ∀ u ∈ O, η u ^ p ^ M = 1) (hY : rzE A O η Y) :
    ∃ (h : L) (D : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L), Y ^ p ^ M = h ∧ ∀ P, (p ^ M : ℕ) * D P = -ord P h := by
  have mL : ∀ f, f ∈ L ↔ ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, s f = f := fun f => Set.ext_iff.1 hL f
  let τ : L := ⟨A.t, (mL _).2 fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)⟩
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp O.toSubgroup := hL ▸ fx_LO_eq_co_sub hp O
  have jo : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O.toSubgroup := fun s => by rw [fx]; rfl
  obtain ⟨-, ψ, -, -, pl⟩ := SurfaceActionWeightCriterion.curveGroupComparison_holds p X hp L _ ⟨_, ‹_›, ‹_›, rfl⟩
  have rc : IsUnramifiedContinuousRep X τ.1 A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := fx ▸ co_rc0 A.mp O
  have q0 := prime_pow_ne_zero₂ (p := p) M
  have un : ∀ W (P : Place (Qb p) L), W.comap (algebraMap L _) = P.1 → ∃ u : L, IsUnif P u ∧ IsUniformiserIn X L W u := fun W P hW =>
    ((pl W).2 P hW).1.imp fun u hu => ⟨hu, (((pl W).2 P hW).2.1 u).2 hu⟩
  let h : L := ⟨Y ^ p ^ M, (mL _).2 fun s hs => by
    conv_rhs => rw [← hY s hs, mul_pow, ← map_pow, ηM _ hs.2, map_one, one_mul, ← map_pow]⟩
  have eh : Y ^ p ^ M = h := rfl
  obtain ⟨D, d2, d3⟩ := riemannRoch_count_of_unramified_root (k := Qb p) (h := h) (fun o => pow_ne_zero _ Y0 (by rw [eh, o]; rfl)) q0 fun P => by
    obtain ⟨W, hW⟩ := exists_valuationSubring_extension (algebraMap L X.Ω) P.1
    have v : IsPlaceTrivialOnConstants ℚ_[p] W := (pl W).1.2 ⟨P, hW⟩
    obtain ⟨u, u1, u2⟩ := un _ _ hW
    obtain ⟨γ, c⟩ := (lp_cg padicSimpson_w0 p X hp L τ τ.2 rc.1 (gm_mem_of_rc rc) W v).2.1
    have m := (jo _).1 c.1
    have : A.π γ = 1 := not_not.1 fun e => nc W ⟨v, γ, m.1, c.2.1, e⟩
    simpa using pow_dvd_sub_ord_of_canonical_generator hW hp v u1 u2 c eh Y0 (hY _ m) (ε := 0) (by rw [this, η1]; simp)
  exact ⟨h, D, eh, d2⟩
variable {h : L} {D : FunctionFieldAdelesRiemannRoch.Dv (Qb p) L} (eh : Y ^ p ^ M = h) (d2 : ∀ P, (p ^ M : ℕ) * D P = -ord P h)
include eh d2
theorem eigenvector_mul_regular_iff_mem_differentials (tL : A.t ∈ L) : dx (Qb p) L ⟨A.t, tL⟩ ≠ 0 ∧ ∀ f : L, cwR A (Y * f) ↔ f * dx (Qb p) L ⟨A.t, tL⟩ ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D := by
  let τ : L := ⟨A.t, tL⟩
  have fx : X.PointwiseFixingSubgroup L = co_sub A.mp O.toSubgroup := hL ▸ fx_LO_eq_co_sub hp O
  have jo : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O.toSubgroup := fun s => by rw [fx]; rfl
  obtain ⟨-, ψ, -, -, pl⟩ := SurfaceActionWeightCriterion.curveGroupComparison_holds p X hp L _ ⟨_, ‹_›, ‹_›, rfl⟩
  have rc : IsUnramifiedContinuousRep X τ.1 A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := fx ▸ co_rc0 A.mp O
  have q0 := prime_pow_ne_zero₂ (p := p) M
  have un : ∀ W (P : Place (Qb p) L), W.comap (algebraMap L _) = P.1 → ∃ u : L, IsUnif P u ∧ IsUniformiserIn X L W u := fun W P hW =>
    ((pl W).2 P hW).1.imp fun u hu => ⟨hu, (((pl W).2 P hW).2.1 u).2 hu⟩
  have ht : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => rc.1 (by rw [e]; exact isAlgebraic_algebraMap a)
  have qp : (0 : ℤ) < (p ^ M : ℕ) := by omega
  have key : ∀ f : L, f ≠ 0 → ∀ W (P : Place (Qb p) L), W.comap (algebraMap L _) = P.1 → (W ∈ X.PP A.t A.Bᶜ → (Y * f ∈ W ↔ D P ≤ formOrder₂ P (f * dx (Qb p) L τ))) ∧
      ∀ w w', IsParameterWithDlog A.t A.B W w w' → (w' * (Y * f) ∈ W ∧ (A.IsCuspPlace W ∨ W.valuation (w' * (Y * f)) < 1) ↔ D P ≤ formOrder₂ P (f * dx (Qb p) L τ)) := fun f f0 W P hW => by
    rw [ordw_mul_eq_ord_add_ordw P f0 ht]
    refine ⟨fun m => ?_, fun w w' m => ?_⟩
    · obtain ⟨u, u1, u2⟩ := un _ _ hW
      rw [coordinate_is_parameter_off_branch_set hW hp rc m u1 u2, (root_mul_mem_iff_ord_nonneg hW q0 eh Y0 f0).1, (nonneg_iff_quotient_nonneg_of_div_rem (x := ord P f - D P) le_rfl qp (by linear_combination d2 P)).1]
      omega
    · obtain ⟨ω, ω0, rfl, o⟩ := exists_ordw_dx_eq_ord_sub_one hW (τ := τ) rc.1 m
      obtain ⟨e1, e2⟩ := root_mul_mem_iff_ord_nonneg hW q0 eh Y0 (mul_ne_zero ω0 f0)
      rw [ord_mul P ω0 f0] at e1 e2
      rw [o, show ω.1 * (Y * f) = Y * (ω * f : L) by push_cast; ring, e1, e2]
      obtain ⟨i1, i2⟩ := nonneg_iff_quotient_nonneg_of_div_rem (a := ord P h + (p ^ M : ℕ) * (ord P ω + ord P f)) (x := ord P ω + ord P f - D P) le_rfl qp (by linear_combination d2 P)
      simp only [nc W, false_or, i1, i2 rfl]
      omega
  have pm : ∀ {W : X.ValuationRings} {w w'}, IsParameterWithDlog A.t A.B W w w' → IsPlaceTrivialOnConstants ℚ_[p] W := fun h => h.elim (·.1.1) (·.1)
  have k2 : ∀ f : L, cwR A (Y * f) ↔ f * dx (Qb p) L τ ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D := fun f => by
    rcases eq_or_ne f 0 with rfl | f0
    · simp [cwR]
    rw [mem_formSubspaceOfDivisor_iff, or_iff_right (mul_ne_zero f0 ht)]
    refine ⟨fun r P => ?_, fun r => ⟨fun W => ?_, fun W w w' m => ?_⟩⟩
    · obtain ⟨W, hW⟩ := exists_valuationSubring_extension (algebraMap L X.Ω) P.1
      have v : IsPlaceTrivialOnConstants ℚ_[p] W := (pl W).1.2 ⟨P, hW⟩
      by_cases m : W ∈ X.PP A.t A.Bᶜ
      · exact ((key f f0 W P hW).1 m).1 (r.1 ⟨W, m⟩)
      obtain ⟨w, w', c⟩ : ∃ w w', IsParameterWithDlog A.t A.B W w w' := by
        by_cases tW : A.t ∈ W
        · exact ⟨_, _, .inl ⟨⟨v, tW, not_not.1 fun n => m ⟨v, tW, n⟩⟩, rfl, rfl⟩⟩
        · exact ⟨_, _, .inr ⟨v, tW, rfl, rfl⟩⟩
      exact ((key f f0 W P hW).2 w w' c).1 (r.2 W w w' c)
    · obtain ⟨P, hW⟩ := (pl W).1.1 W.2.1
      exact ((key f f0 W P hW).1 W.2).2 (r P)
    · obtain ⟨P, hW⟩ := (pl W).1.1 (pm m)
      exact ((key f f0 W P hW).2 w w' m).2 (r P)
  exact ⟨ht, k2⟩
omit hp nc in
theorem degree_eq_zero_and_character_trivial (hY : rzE A O η Y) : deg D = 0 ∧ (0 < dm (Qb p) (LL D) → ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, η (A.π s) = 1) := by
  have mL : ∀ f, f ∈ L ↔ ∀ s ∈ A.LayerAutomorphismSet O.toSubgroup, s f = f := fun f => Set.ext_iff.1 hL f
  have q0 := prime_pow_ne_zero₂ (p := p) M
  have qp : (0 : ℤ) < (p ^ M : ℕ) := by omega
  have h0 : h ≠ 0 := fun o => pow_ne_zero _ Y0 (by rw [eh, o]; rfl)
  refine ⟨?_, fun o s hs => ?_⟩
  · have : ((p ^ M : ℕ) : ℤ) * deg D = 0 := by
      rw [← deg_smul, show ((p ^ M : ℕ) : ℤ) • D = 0 - dv (Qb p) h from Finsupp.ext fun P => by simpa [principal_divisor_apply_eq_ord] using d2 P, deg_sub, deg_principal_divisor_eq_zero₂, deg_zero, sub_zero]
    exact (mul_eq_zero.1 this).resolve_left qp.ne'
  obtain ⟨f, f0, hf⟩ := (dim_riemannRoch_pos_iff D).1 o
  obtain ⟨c, hc⟩ := const_of_regular (k := Qb p) (f := f ^ p ^ M / h) fun P => by
    rw [ord_div _ (pow_ne_zero _ f0) h0, ord_pow]
    nlinarith [hf P, d2 P]
  have e : f ^ p ^ M = algebraMap (Qb p) L c * h := by rw [← hc, div_mul_cancel₀ _ h0]
  have e' : (f.1 / Y) ^ p ^ M = algebraMap (Qb p) _ c := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ Y0), eh]; exact congrArg Subtype.val e
  obtain ⟨a, ha⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow (Nat.pos_of_ne_zero q0) (e' ▸ isAlgebraic_algebraMap c))
  have k : s (f.1 / Y) = f.1 / Y := (mL _).1 (ha ▸ L.algebraMap_mem a) s hs
  rw [map_div₀, (mL _).1 f.2 s hs, div_eq_div_iff ((map_ne_zero _).2 Y0) Y0, mul_right_inj' (by simpa using f0)] at k
  have := hY s hs
  rw [← k, mul_eq_right₀ Y0, ← map_one X.c] at this
  exact X.c.injective this
end
end ProPGrothendieck.HyperbolicCurves
