import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime] {o : Subring (PadicAlgCl p)}
theorem r0_p : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem r0_ex (L : IntermediateField ℚ_[p] (PadicAlgCl p)) : ∃ o : Subring (PadicAlgCl p), ∀ x, x ∈ o ↔ x ∈ L ∧ ‖x‖ ≤ 1 :=
  ⟨L.toSubring ⊓ NormedField.valuation.integer, fun _ => Iff.rfl⟩
theorem r0_up (h : IsIntegersOfFiniteExtension o) (S : Finset (PadicAlgCl p)) : ∃ o' ≥ o, IsIntegersOfFiniteExtension o' ∧ ∃ n, ∀ x ∈ S, (p : PadicAlgCl p) ^ n * x ∈ o' ∧ (‖x‖ ≤ 1 → x ∈ o') := by
  obtain ⟨L, _, h⟩ := h
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))) := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  obtain ⟨o', h'⟩ := r0_ex (L ⊔ .adjoin ℚ_[p] S)
  obtain ⟨n, hn⟩ := ((S.eventually_all (p := fun x n => ‖(p : PadicAlgCl p) ^ n * x‖ ≤ 1)).2 fun x _ =>
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one r0_p).mul_const x).norm.eventually_le_const (by simp)).exists
  have m : ∀ x ∈ S, x ∈ L ⊔ .adjoin ℚ_[p] S := fun x a => le_sup_right (a := L) (IntermediateField.subset_adjoin _ _ a)
  exact ⟨o', fun x a => (h' x).2 (((h x).1 a).imp_left fun b => le_sup_left (a := L) b), ⟨_, inferInstance, h'⟩, n, fun x a =>
    ⟨(h' _).2 ⟨mul_mem (pow_mem (natCast_mem _ p) n) (m x a), hn x a⟩, fun b => (h' x).2 ⟨m x a, b⟩⟩⟩
section
variable (h : IsIntegersOfFiniteExtension o)
include h
theorem r0_le (x : o) : ‖x.1‖ ≤ 1 := h.elim fun _ h => ((h.2 x).1 x.2).2
theorem dvd_iff_norm_le₂ (x y : o) : x ∣ y ↔ ‖y.1‖ ≤ ‖x.1‖ := by
  refine ⟨by rintro ⟨z, rfl⟩; simpa using mul_le_of_le_one_right (norm_nonneg _) (r0_le h z), fun l => ?_⟩
  obtain ⟨L, -, h⟩ := h
  by_cases z : x.1 = 0
  · rw [show y = 0 by simpa [z] using l]; exact dvd_zero _
  exact ⟨⟨y / x, (h _).2 ⟨div_mem ((h y).1 y.2).1 ((h x).1 x.2).1, norm_div y.1 x ▸ div_le_one_of_le₀ l (norm_nonneg _)⟩⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
theorem isUnit_iff_norm_eq_one₂ (x : o) : IsUnit x ↔ ‖x.1‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff_norm_le₂ h, le_antisymm_iff]; simp [r0_le h x]
theorem r0_co : CompactSpace o := by
  obtain ⟨L, _, h⟩ := h
  have : FiniteDimensional ℚ_[p] L.toSubmodule := ‹_›
  have := FiniteDimensional.proper ℚ_[p] L.toSubmodule
  refine isCompact_iff_compactSpace.1 ?_
  convert (isCompact_closedBall (0 : L.toSubmodule) 1).image continuous_subtype_val
  ext x; simp [h, and_comm]
theorem r0_lin : IsLinearTopology o o := .mk_of_hasBasis o (p := fun _ => True) (s := fun n : ℕ => Ideal.span {(p : o) ^ n}) (by
  convert Metric.nhds_basis_closedBall_pow (x := (0 : o)) (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)) (r0_p (p := p)) using 2
  ext x; simp [Ideal.mem_span_singleton, dvd_iff_norm_le₂ h])
theorem integers_isDiscreteValuationRing : IsDiscreteValuationRing o := by
  have := r0_co h
  have : IsLocalRing o := .of_isUnit_or_isUnit_one_sub_self fun a => by
    simpa [isUnit_iff_norm_eq_one₂ h, le_antisymm_iff, r0_le h a, show ‖1 - a.1‖ ≤ 1 from r0_le h (1 - a)] using IsUltrametricDist.norm_add_le_max a.1 (1 - a.1)
  have : IsPrincipalIdealRing o := ⟨fun I => by
    by_cases z : I = ⊥
    · exact z ▸ bot_isPrincipal
    obtain ⟨x, a, b⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
    obtain ⟨y, c, d⟩ := (I.toAddSubgroup.isClosed_of_isOpen (I.toAddSubgroup.isOpen_of_mem_nhds (mem_of_superset (Metric.closedBall_mem_nhds 0 (norm_pos_iff.2 b)) fun y c =>
      I.mem_of_dvd ((dvd_iff_norm_le₂ h _ _).2 (mem_closedBall_zero_iff.1 c)) a))).isCompact.exists_isMaxOn ⟨x, a⟩ continuous_norm.continuousOn
    exact ⟨y, le_antisymm (fun x a => Ideal.mem_span_singleton.2 ((dvd_iff_norm_le₂ h _ _).2 (d a))) ((Ideal.span_singleton_le_iff_mem _).2 c)⟩⟩
  exact ⟨fun e => (Nat.cast_ne_zero (R := o)).2 hp.out.ne_zero (e.le ((IsLocalRing.mem_maximalIdeal _).2 fun u => (r0_p (p := p)).ne ((isUnit_iff_norm_eq_one₂ h (p : o)).1 u)))⟩
theorem r0_mu {ζ : o} {n : ℕ} (e : ζ ^ p ^ n = 1) : ‖ζ.1 - 1‖ < 1 := (r0_le h (ζ - 1)).lt_of_ne fun c => (r0_p (p := p)).ne ((isUnit_iff_norm_eq_one₂ h (p : o)).1 (by
  obtain ⟨r, u⟩ := exists_add_pow_prime_pow_eq hp.out (ζ - 1) 1 n
  exact isUnit_of_dvd_unit ⟨-((ζ - 1) * r), by rw [sub_add_cancel, e] at u; linear_combination -u⟩ (((isUnit_iff_norm_eq_one₂ h _).2 c).pow (p ^ n))))
variable {σ : Type}
theorem ev_nil {y : MvPowerSeries σ o} (c : ‖(constantCoeff y).1‖ < 1) : IsTopologicallyNilpotent y :=
  have := r0_lin h; LinearTopology.isTopologicallyNilpotent_of_constantCoeff (tendsto_pow_atTop_nhds_zero_of_norm_lt_one c)
theorem tendsto_pow_prime_pow_one_mvPowerSeries (u : MvPowerSeries σ o) (c : ‖(constantCoeff u).1 - 1‖ < 1) : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (nhds 1) := by
  have := r0_lin h
  refine tendsto_sub_nhds_zero_iff.1 (IsLinearTopology.hasBasis_ideal.tendsto_right_iff.2 fun I m => ?_)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := .span {(p : MvPowerSeries σ o), u - 1}) (J := I) (Ideal.span_le.2 (by
    rintro _ (rfl | rfl)
    exacts [(ev_nil h (by simpa using r0_p)).exists_pow_mem_of_mem_nhds m, (ev_nil h (by simpa using c)).exists_pow_mem_of_mem_nhds m])) (Submodule.fg_span (by simp))
  exact eventually_atTop.2 ⟨n, fun k l => hn (Ideal.pow_le_pow_right (l.trans k.le_succ) (by
    simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one (Ideal.subset_span (by simp)) (SModEq.sub_mem.2 (Ideal.subset_span (by simp) : u - 1 ∈ _)) k)))⟩
theorem ev_co : CompactSpace (MvPowerSeries σ o) := have := r0_co h; Pi.compactSpace
theorem profinite_multiplicative_mvPowerSeries : Pf (Multiplicative (MvPowerSeries σ o)) :=
  { toCompactSpace := ev_co h, toTotallyDisconnectedSpace := Pi.totallyDisconnectedSpace }
theorem isProP_multiplicative_mvPowerSeries : IsProPGroup₃ p (Multiplicative (MvPowerSeries σ o)) := have := profinite_multiplicative_mvPowerSeries h (σ := σ); Pp_of_pow_prime_pow_mem_nhds fun x O m =>
  ((show Tendsto (fun k : ℕ => (p : MvPowerSeries σ o) ^ k * x.toAdd) atTop (nhds 0) from zero_mul x.toAdd ▸ (ev_nil h (y := p) (by simpa using r0_p)).mul_const x.toAdd).eventually (p := fun y => ofAdd y ∈ O) m).exists.imp fun k e => by
    rwa [← Nat.cast_pow, ← nsmul_eq_mul] at e
end
theorem ev_ext {σ S : Type} [Semiring S] [TopologicalSpace S] [T2Space S] {a b : MvPowerSeries σ o →+* S} (ha : Continuous a) (hb : Continuous b) (c : ∀ x, a (C x) = b (C x))
    (x : ∀ i, a (X i) = b (X i)) : a = b := DFunLike.coe_injective (WithPiTopology.denseRange_toMvPowerSeries.equalizer ha hb (congrArg DFunLike.coe
  (MvPolynomial.ringHom_ext (f := a.comp MvPolynomial.coeToMvPowerSeries.ringHom) (g := b.comp MvPolynomial.coeToMvPowerSeries.ringHom) (by simpa using c) (by simpa using x))))
theorem ev_ex {τ σ : Type} [Finite τ] {o' : Subring (PadicAlgCl p)} (l : o ≤ o') (y : τ → MvPowerSeries σ o') (h : IsIntegersOfFiniteExtension o') (c : ∀ i, ‖(constantCoeff (y i)).1‖ < 1) :
    ∃ b : MvPowerSeries τ o →+* MvPowerSeries σ o', Continuous b ∧ (∀ x, b (C x) = C (Subring.inclusion l x)) ∧ ∀ i, b (X i) = y i := by
  have := r0_lin h
  have := r0_co h
  have u : Continuous ((C : o' →+* MvPowerSeries σ o').comp (Subring.inclusion l)) := WithPiTopology.continuous_C.comp (continuous_inclusion l)
  have e : HasEval y := ⟨fun i => ev_nil h (c i), by simp⟩
  exact ⟨eval₂Hom u e, coe_eval₂Hom u e ▸ ⟨continuous_eval₂ u e, eval₂_C _ _, eval₂_X _ _⟩⟩
theorem r0_holds : R0 := ⟨fun _ _ => (r0_ex ⊥).imp fun _ h => ⟨_, inferInstance, h⟩, fun _ _ _ _ h => ⟨integers_isDiscreteValuationRing h, r0_co h, isUnit_iff_norm_eq_one₂ h,
  fun t => h.elim fun L h => (h.2 _).2 ⟨L.algebraMap_mem _, (norm_algebraMap' _ _).trans_le t.2⟩, r0_up h⟩⟩
theorem ev_holds : SubstitutionsAndPoints := by
  refine fun p hp o d h => ⟨fun o' l σ _ y h' c => existsUnique_of_exists_of_unique (ev_ex l y h' c) fun a b u v => ev_ext u.1 v.1 (fun x => by rw [u.2.1, v.2.1]) fun i => by rw [u.2.2, v.2.2],
    fun ζ n e => existsUnique_of_exists_of_unique ?_ fun a b u v => ev_ext u.1.1 v.1.1 (fun x => by rw [u.1.2.1, v.1.2.1]) fun i => by simpa using (u.2 i).trans (v.2 i).symm, isProP_multiplicative_mvPowerSeries h, tendsto_pow_prime_pow_one_mvPowerSeries h⟩
  classical
  obtain ⟨o', l, h', _, m⟩ := r0_up h (Finset.univ.image ζ)
  let z (i : Fin d) : o' := ⟨ζ i, (m _ (by simp)).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.out.pos n, e i⟩).norm_eq_one.le⟩
  obtain ⟨b, b1, b2, b3⟩ := ev_ex (σ := Unit) l (fun i => C (z i - 1)) h' fun i => r0_mu h' (Subtype.ext (e i))
  have k : ∀ i, (o'.subtype.comp (constantCoeff.comp b)) (1 + X i) = ζ i := fun i => by simp [b3, z]
  exact ⟨_, ⟨continuous_subtype_val.comp ((WithPiTopology.continuous_constantCoeff _).comp b1), fun x => by simp [b2], n, fun i => by rw [k, e]⟩, k⟩
end ProPGrothendieck.MarkedExtensions₂.B
