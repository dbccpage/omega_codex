import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.ActionFromComponents

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
theorem Ine.kp {L : Type} [Field L] {θ : L ≃+* L} {R : ValuationSubring L} (h : Ine θ R) (f : L) : θ f ∈ R ↔ f ∈ R := by
  refine ⟨fun a => by_contra fun b => ?_, fun a => ?_⟩
  · have f0 : f ≠ 0 := fun e => b (e ▸ R.zero_mem)
    have b1 : 1 < R.valuation f := not_le.1 (mt (R.valuation_le_one_iff f).1 b)
    have b2 : R.valuation f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ b1
    have b3 := R.valuation.map_add_lt (h _ ((R.valuation_le_one_iff _).1 b2.le)) b2
    rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using f0))] at b3
    exact b3.not_ge ((R.valuation_le_one_iff _).2 a)
  · simpa using add_mem ((R.valuation_le_one_iff _).1 (h f a).le) a
theorem Ine.rs {L l : Type} [Field L] [Field l] {θ : L ≃+* L} {R : ValuationSubring L} {r : L → l} (hr : IsResidueMap₂ R r) (k : ∀ f, θ f ∈ R ↔ f ∈ R) : Ine θ R ↔ ∀ f ∈ R, r (θ f) = r f :=
  forall₂_congr fun f hf => (hr.eq_iff ((k f).2 hf) hf).symm
theorem sg_refl_of_ine_of_fx {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K} {σ : RingAut K} (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (h : Ine σ O) (x : FixesCentresAndRadii T σ) :
    NodalCurveReduction.PreservesTreeAndInducesResidue O π T σ (RingEquiv.refl k) := ⟨h.kp, (Ine.rs hπ h.kp).1 h, x, fun j e => (hT.up j e).2⟩
theorem exists_eigenvalue_eq_pow_ord_of_fixed_place {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k} {τ : M.F ≃+* M.F} (o : LiesOverFixingCoordinate (RingEquiv.refl k) τ) {P : M.FunctionFieldPlace} (m : MapsPlace τ P P) :
    ∃ y : k, y ≠ 0 ∧ ∀ g b, g ≠ 0 → τ g = M.κ b * g → b = y ^ ord P g := by
  obtain ⟨u, hu⟩ := exists_isUnif_thm P
  have u1 : IsUnif P (τ u) := ⟨by simpa using hu.1, (valuation_ringEquiv_lt_one_iff₂ τ m u).2 hu.2.1, fun a ha => by
    obtain ⟨a, rfl⟩ := τ.surjective a
    have := hu.2.2 a ((valuation_ringEquiv_lt_one_iff₂ τ m a).1 ha)
    rw [← div_le_one₀ (zero_lt_iff.2 (by simpa using hu.1)), ← map_div₀, ValuationSubring.valuation_le_one_iff] at this ⊢
    rwa [← map_div₀, m]⟩
  have y0 : CoordinatisedFunctionField.ev P (τ u / u) ≠ 0 := (place_ev_ne_zero_iff P _).2 ⟨div_ne_zero u1.1 hu.1, by rw [ord_div P u1.1 hu.1, ord_unif P u1, ord_unif P hu, sub_self]⟩
  refine ⟨_, y0, fun g b g0 e => ?_⟩
  have un : u ^ ord P g ≠ 0 := zpow_ne_zero _ hu.1
  have w0 : CoordinatisedFunctionField.ev P (g / u ^ ord P g) ≠ 0 := (place_ev_ne_zero_iff P _).2 ⟨div_ne_zero g0 un, by rw [ord_div P g0 un, ord_zpow, ord_unif P hu]; ring⟩
  have mem : ∀ {f}, CoordinatisedFunctionField.ev P f ≠ 0 → f ∈ P.1 := fun h => (P.1.valuation_le_one_iff _).1 (valuation_eq_one_of_ev_ne_zero P h).le
  have zp : ∀ n : ℤ, CoordinatisedFunctionField.ev P ((τ u / u) ^ n) = CoordinatisedFunctionField.ev P (τ u / u) ^ n := fun n => by
    rcases n with n | n
    · simpa using place_ev_pow₂ P (mem y0) n
    · rw [zpow_negSucc, zpow_negSucc, place_ev_inv, place_ev_pow₂ P (mem y0)]
      rw [place_ev_pow₂ P (mem y0)]; exact pow_ne_zero _ y0
  have e1 : M.κ b * (g / u ^ ord P g) = τ (g / u ^ ord P g) * (τ u / u) ^ ord P g := by
    have : (τ u) ^ ord P g ≠ 0 := zpow_ne_zero _ u1.1
    rw [map_div₀, map_zpow₀, e, div_zpow]; field_simp
  have e2 := congrArg (CoordinatisedFunctionField.ev P) e1
  rw [place_ev_mul₂ P (const_mem_place₂ P b) (mem w0), place_ev_mul₂ P ((m _).2 (mem w0)) (mem (by rw [zp]; exact zpow_ne_zero _ y0)), o.ev m, zp, place_ev_const, RingEquiv.refl_apply, mul_comm] at e2
  exact mul_left_cancel₀ w0 e2
theorem oppositeTangentCharacter_of (g : G0) : OppositeTangentCharacter := by
  intro K _ _ _ k _ _ _ O π hπ T B M Φ hT hE σ ν θ d o δ ε x i e
  have s := sg_refl_of_ine_of_fx hπ hT d.ine.1 x
  have d1 : MapsDirection θ δ δ := ⟨⟨rfl, i.kp⟩, fun f hf => by rw [(Ine.rs (Φ.rs _) i.kp).1 i f hf]⟩
  obtain ⟨ε', d2, -⟩ := existsUnique_direction_md hπ s o Φ ε
  obtain rfl : ε = ε' := (g.2.2.2.2.2.2.1 K k O π hπ T B M Φ hT hE).1 _ _
    (Prod.ext d2.1.1.symm (by simpa [Fa.en] using (xp_dw_ch_eq_of_md hπ s o d2).1.symm)) (e.symm.trans (ed_of_md hπ s o d1 d2 e))
  obtain ⟨τ, o', hτ⟩ := exists_vertexField_equiv_of_mv hπ s o d2.1
  obtain ⟨y, y0, hy⟩ := exists_eigenvalue_eq_pow_ord_of_fixed_place o' ((md_iff_mp d2.1 hτ).1 d2)
  refine ⟨y, y0, fun f c a b hf ha hb => ?_⟩
  have key : ∀ v (t : K), (∀ f, θ f ∈ Φ.R v ↔ f ∈ Φ.R v) → (Φ.R v).valuation (M.κ t * f) = 1 → t ≠ 0 ∧ M.κ t * f ∈ Φ.R v ∧ Φ.r v (M.κ t * f) ≠ 0 ∧ σ t * c / t ∈ O ∧
      Φ.r v (θ (M.κ t * f)) = (Φ.F v).κ (π (σ t * c / t)) * Φ.r v (M.κ t * f) := fun v t m h => by
    have t0 : t ≠ 0 := fun e => by simp [e] at h
    have t1 : M.κ t ≠ 0 := by simpa using t0
    have m1 := ((Φ.R v).valuation_le_one_iff _).1 h.le
    have e1 : θ (M.κ t * f) = M.κ (σ t * c / t) * (M.κ t * f) := by rw [map_mul, hf, o.1, map_div₀, map_mul]; field_simp
    have e2 := valuation_ringEquiv_eq_one θ m _ h
    rw [e1, map_mul, h, mul_one] at e2
    have m2 := ((Φ.R v).valuation_le_one_iff _).1 e2.le
    have m3 := ((Φ.ga v).1 _).1 m2
    exact ⟨t0, m1, ((Φ.rs v).ne_zero_iff m1).2 h, m3, by rw [e1, (Φ.rs v).mul _ m2 _ m1, Φ.cs v _ m3]⟩
  obtain ⟨a0, a1, a2, a3, a4⟩ := key _ a i.kp ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := key _ b d2.1.2 hb
  rw [(Ine.rs (Φ.rs _) i.kp).1 i _ a1] at a4
  have a5 : π (σ a * c / a) = 1 := (Φ.F δ.1).κ.injective (by rw [map_one]; exact (mul_eq_right₀ a2).1 a4.symm)
  have a6 : σ a * c / a ≠ 0 := fun e => by rw [e, hπ.zero] at a5; exact zero_ne_one a5
  have c0 : c ≠ 0 := fun e => a6 (by simp [e])
  have s0 : σ a ≠ 0 := by simpa using a0
  rw [← hy _ _ b2 ((hτ _ b1).trans b4), show σ (b / a) / (b / a) = σ b * c / b / (σ a * c / a) by rw [map_div₀]; field_simp, (hπ.div b3 a3 (by rw [a5]; exact one_ne_zero)).2, a5, div_one]
theorem ringAut_pow_apply_of_fixed₂ {L : Type} [Field L] {θ : RingAut L} {z : L} (h : θ z = z) (n : ℕ) : (θ ^ n) z = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, RingAut.mul_apply, h, ih]
theorem HasFiniteOrbits₂.fin {L : Type} [Field L] {θ : RingAut L} (h : HasFiniteOrbits₂ θ) {S : Set L} (hS : S.Finite) : ∃ c : ℕ, c ≠ 0 ∧ ∀ z ∈ S, (θ ^ c) z = z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨c, c0, hc⟩ := ih
    obtain ⟨n, n0, hn⟩ := h a
    refine ⟨c * n, mul_ne_zero c0 n0, ?_⟩
    rintro z (rfl | hz)
    · rw [mul_comm, pow_mul]; exact ringAut_pow_apply_of_fixed₂ hn c
    · rw [pow_mul]; exact ringAut_pow_apply_of_fixed₂ (hc z hz) n
theorem HasFiniteOrbits₂.pow {L : Type} [Field L] {θ : RingAut L} (h : HasFiniteOrbits₂ θ) (c : ℕ) : HasFiniteOrbits₂ (θ ^ c) := fun z =>
  (h z).imp fun n a => ⟨a.1, by rw [← pow_mul, mul_comm, pow_mul]; exact ringAut_pow_apply_of_fixed₂ a.2 c⟩
theorem Ine.pow {L : Type} [Field L] {θ : RingAut L} {R : ValuationSubring L} (h : Ine θ R) (n : ℕ) : Ine (θ ^ n : RingAut L) R := by
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    rw [pow_succ, RingAut.mul_apply, ← sub_add_sub_cancel _ (θ f)]
    exact R.valuation.map_add_lt (ih _ ((h.kp f).2 hf)) (h f hf)
theorem ov_pow_functionField {K : Type} [Field K] {M : CoordinatisedFunctionField K} {σ : RingAut K} {θ : RingAut M.F} (o : LiesOverFixingCoordinate σ θ) (n : ℕ) : LiesOverFixingCoordinate (σ ^ n : RingAut K) (θ ^ n : RingAut M.F) := by
  refine ⟨?_, ringAut_pow_apply_of_fixed₂ o.2 n⟩
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; rw [pow_succ, pow_succ, RingAut.mul_apply, RingAut.mul_apply, o.1, ih]
theorem existsPowInertial_holds : ExistsPowInertial := by
  intro K _ _ _ k _ _ _ O π hπ T B M Φ hT hE σ ν θ d o l
  have sp : ∀ v w : Φ.V, ∃ f, Φ.i w = Φ.i v → (f ∈ Φ.R w ↔ f ∈ Φ.R v) → w = v := fun v w => by
    by_cases e : Φ.R w = Φ.R v
    · exact ⟨0, fun a _ => (Φ.all _ _ (Φ.ga v)).unique ⟨a, e⟩ ⟨rfl, rfl⟩⟩
    · obtain ⟨f, hf⟩ := not_forall.1 (mt SetLike.ext e)
      exact ⟨f, fun _ b => absurd b hf⟩
  choose sp hsp using sp
  choose lf hl hl' using fun v => (Φ.rs v).sur
  let b := fun v => Module.finBasis (RatFunc k) (Φ.F v).F
  obtain ⟨c, c0, hc⟩ := l.fin ((((Set.finite_range fun j => M.κ (T.c j)).union (Set.finite_range fun j => M.κ (T.ρ j))).union (Set.finite_range fun x : Φ.V × Φ.V => sp x.1 x.2)).union
    (Set.finite_iUnion fun v => Set.finite_range fun n => lf v (b v n)))
  have o' := ov_pow_functionField o c
  have x : FixesCentresAndRadii T (σ ^ c) := fun j => ⟨M.κ.injective (by rw [← o'.1]; exact hc _ (.inl (.inl (.inl ⟨j, rfl⟩)))), M.κ.injective (by rw [← o'.1]; exact hc _ (.inl (.inl (.inr ⟨j, rfl⟩))))⟩
  have s := sg_refl_of_ine_of_fx hπ hT (d.ine.1.pow c) x
  refine ⟨c, c0, x, fun v => ?_⟩
  obtain ⟨w, m, -⟩ := existsUnique_vertex_mv s o' Φ v
  obtain rfl := hsp v w m.1 (by rw [← m.2, hc _ (.inl (.inr ⟨(v, w), rfl⟩))])
  obtain ⟨τ, o2, hτ⟩ := exists_vertexField_equiv_of_mv hπ s o' m
  refine (Ine.rs (θ := (θ ^ c : RingAut M.F)) (Φ.rs w) m.2).2 fun f hf => ?_
  rw [← hτ f hf, ← (b w).sum_repr (Φ.r w f), map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.smul_def, map_mul, map_algebraMap_of_isSemilinearCoordEquiv_refl ⟨o2.1, o2.2⟩, ← hl' w (b w n), hτ _ (hl _ _), hc _ (.inr (Set.mem_iUnion.2 ⟨w, n, rfl⟩))]
end ProPGrothendieck.CurveFamilyReduction
