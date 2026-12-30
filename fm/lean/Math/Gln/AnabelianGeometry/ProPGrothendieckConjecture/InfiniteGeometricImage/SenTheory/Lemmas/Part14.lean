import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ConjugateValuations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.Weights

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac UnramifiedBaseExtension)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {V : X.ValuationRings} {r : ℕ → X.Ω} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (tr : Transcendental (Qb p) (r 0)) (l : V.valuation (r 0) < 1) (h : ∀ m, r m ^ m.factorial = r 0)
include v tr l h
theorem s_one {s : X.Au} (g : ∀ a, s (X.c a) = X.c a) (k : s • V = V) (f : ∀ m, s (r m) = r m) : s = 1 := by
  have r0 : ∀ m, r m ≠ 0 := fun m o => tr (by rw [← h m, o, zero_pow m.factorial_ne_zero]; exact isAlgebraic_zero)
  have ei : ∀ (z : X.Ω) (ω : Qb p), z ≠ 0 → s z = X.c ω * z → ω = 1 := fun z ω z0 e => by
    obtain ⟨n, n0, a, b, q⟩ := ProPGrothendieck.MarkedLine.exists_valuation_pow_eq_pow_div_pow X.dim tr (c_mem_valuationSubring v) l z0
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
    let y := r (n + 1) ^ n.factorial
    have y1 : y ^ (n + 1) = r 0 := by rw [← pow_mul, mul_comm, ← Nat.factorial_succ, h]
    have y0 : V.valuation y ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ (r0 _))
    have sy : s y = y := by rw [map_pow, f]
    clear_value y
    have u : V.valuation (z * y ^ b / y ^ a) = 1 := by
      refine (pow_eq_one_iff_of_nonneg zero_le n0).1 ?_
      rw [map_div₀, map_mul, map_pow, map_pow, div_pow, mul_pow, q, ← y1, map_pow, pow_right_comm _ b, pow_right_comm _ a, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ y0)), div_self (pow_ne_zero _ (pow_ne_zero _ y0))]
    obtain ⟨m, o⟩ := (valuation_eq_one_iff_mem_and_ev_ne_zero v).1 u
    have := ev_smul_apply_of_fixes_c v g m
    rw [k, map_div₀, map_mul, map_pow, map_pow, sy, e, mul_assoc, mul_div_assoc, place_ev_c_mul v _ m] at this
    exact mul_right_cancel₀ o (this.trans (one_mul _).symm)
  let K := IntermediateField.adjoin (Qb p) {r 0}
  have := ProPGrothendieck.MarkedLine.isAlgebraic_over_simple_adjoin X.dim tr
  let σ : X.Ω ≃ₐ[K] X.Ω := AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun a => apply_eq_self_of_mem_adjoin (mem_Fx_insert_Cs_iff.2 ⟨f 0, g⟩) a.2
  refine AlgEquiv.ext fun y => ?_
  obtain ⟨n, n0, e⟩ : ∃ n > 0, (σ ^ n) y = y := by
    obtain ⟨n, n0, -, e⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := MulAction.stabilizer (X.Ω ≃ₐ[K] X.Ω) y) (by
      rw [MulAction.index_stabilizer]
      refine Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self y) ((Polynomial.rootSet_finite (minpoly K y) X.Ω).subset ?_)
      rintro _ ⟨τ, rfl⟩
      exact (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (this.1 y).isIntegral)).2 (minpoly.aeval_algHom K (τ : X.Ω →ₐ[K] X.Ω) y)) σ
    exact ⟨n, n0, e⟩
  let φ : Module.End (Qb p) X.Ω := (σ.restrictScalars (Qb p)).toLinearMap
  have inj : ∀ P : Polynomial (Qb p), P.eval 1 ≠ 0 → ∀ z, Polynomial.aeval φ P z = 0 → z = 0 := fun P => by
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit u hu => exact fun _ z o => by simpa using ((Module.End.isUnit_iff _).1 (hu.map (Polynomial.aeval φ))).1 (o.trans (map_zero _).symm)
    | mul a i _ hi ih =>
      intro n z o
      rw [Polynomial.eval_mul, mul_ne_zero_iff] at n
      refine ih n.2 z (by_contra fun c => n.1 ?_)
      have d := Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible _ hi)
      have c0 := Polynomial.leadingCoeff_ne_zero.2 hi.ne_zero
      rw [map_mul, Module.End.mul_apply, d] at o
      have := ei _ (-i.coeff 0 / i.leadingCoeff) c (by
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, LinearMap.add_apply, Module.End.mul_apply, Module.algebraMap_end_apply] at o
        rw [c_eq_algebraMap₂, ← Algebra.smul_def, div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ c0, neg_smul]
        exact eq_neg_of_add_eq_zero_left o)
      rw [d]; field_simp at this; simp [← this]
  refine sub_eq_zero.1 (inj (∑ i ∈ Finset.range n, Polynomial.X ^ i) (by simpa [Polynomial.eval_finsetSum] using n0.ne') (s y - y) ?_)
  have pw : ∀ k z, (φ ^ k) z = (σ ^ k) z := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k i => exact fun z => by rw [pow_succ, pow_succ]; exact i _
  have := congrArg (fun P => Polynomial.aeval φ P y) (geom_sum_mul (Polynomial.X : Polynomial (Qb p)) n)
  simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, pw, e, sub_self] at this
  rw [map_sub]
  exact this
theorem s_fix {s : X.Au} (k : s • V = V) (f : s (r 0) = r 0) (m : ℕ) : ∃ g : X.Au, (∀ a, g (X.c a) = X.c a) ∧ g • V = V ∧ g (r 0) = r 0 ∧ g (s (r m)) = r m := by
  have t1 : Transcendental (Qb p) (r m) := fun a => tr (h m ▸ a.pow _)
  have l1 : V.valuation (r m) < 1 := by rwa [← h m, map_pow, pow_lt_one_iff m.factorial_ne_zero] at l
  obtain ⟨g, a, b, c⟩ := ProPGrothendieck.MarkedLine.exists_ringEquiv_conj_valuationSubring (V := V) (W := V) X.dim (hf2_tr s t1) (c_mem_valuationSubring v) (by rw [← k, valuation_smul_apply_lt_one_iff]; exact l1) t1 (c_mem_valuationSubring v) l1
  refine ⟨AlgEquiv.ofRingEquiv (f := g) fun x => by rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p), a], a, smul_valuationSubring_eq_iff₂.2 c, ?_, b⟩
  show g _ = _
  rw [← f, ← h m, map_pow, map_pow, b, ← map_pow, h m, f]
end
theorem s_sec {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : UnramifiedBaseExtension Z) {t} (tS : t ∈ W.S) (tr : Transcendental (Qb p) t) {V} (m : V ∈ W.P) (tV : t ∈ V) (ur : ∀ s ∈ W.X.PointwiseFixingSubgroup (insert t W.X.ConstantField₃), s • V = V → s ∈ W.X.PointwiseFixingSubgroup W.S) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* Z.E), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ ∀ x, Z.pr (s x) = x ∧ W.π (s x) • V = V := by
  have v := ((W.plc V).1.1 m).1
  choose rt hrt using fun (x : W.X.Ω) (n : ℕ) => IsAlgClosed.exists_pow_nat_eq x n.succ_pos
  let r : ℕ → W.X.Ω := fun n => n.rec (t - W.X.c (W.X.ev V t)) fun n x => rt x n
  have r1 : ∀ n, r (n + 1) ^ (n + 1) = r n := fun n => hrt _ n
  have h : ∀ n, r n ^ n.factorial = r 0 := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [Nat.factorial_succ, pow_mul, r1, i]
  have t0 : Transcendental (Qb p) (r 0) := fun a => tr (by simpa [r, c_eq_algebraMap₂] using a.add (isAlgebraic_algebraMap (W.X.ev V t)))
  have l : V.valuation (r 0) < 1 := valuation_sub_placeValue_lt_one v tV
  have pr : ∀ e, Z.pr e = W.X.res (W.π e) := fun e => by rw [W.rng.2.2]; rfl
  let F : ℕ → Subgroup Z.E := fun n => W.De V ⊓ (MulAction.stabilizer _ (r n)).comap W.π
  have cF : ∀ n, IsClosed (F n : Set Z.E) := fun n => (SurfaceActionWeightCriterion.weightCriterion_lo_holds p Y Z W V m).1.1.inter (Subgroup.isClosed_of_isOpen _ (W.con _))
  let E' := iInf F ⊓ (padicInertiaSubgroup p).comap Z.pr
  have : CompactSpace E' := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact (isClosed_iInter cF).inter ((padicInertiaSubgroup_closed p).preimage Z.con.2.2)))
  let f : E' →* padicInertiaSubgroup p := (Z.pr.comp E'.subtype).codRestrict _ fun x => x.2.2
  obtain ⟨U, hU⟩ := ((ev_holds₂ p W.X Y.odd).1 V v).2.2.2 _ (W.fin.1.insert (r 0))
  have o : IsOpen (f.range : Set (padicInertiaSubgroup p)) := Subgroup.isOpen_mono (H₁ := U.toSubgroup.comap (padicInertiaSubgroup p).subtype) (fun σ a => by
    obtain ⟨s, s1, s2, s3⟩ := hU σ a
    obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => (F n : Set Z.E) ∩ Z.pr ⁻¹' {σ.1})
      (fun n e k => ⟨⟨k.1.1, show W.π e (r n) = r n by rw [← r1, map_pow]; exact congrArg (· ^ _) k.1.2⟩, k.2⟩) (fun n => by
        obtain ⟨g, g1, g2, g3, g4⟩ := s_fix v t0 l h s2 (mem_Fx_iff_forall_apply_eq.1 s1 _ (.inl rfl)) n
        have g5 : g t = t := by simpa [r, g1] using g3
        obtain ⟨e, k⟩ := W.rng.1.ge (mul_mem (ur g (mem_Fx_insert_Cs_iff.2 ⟨g5, g1⟩) g2) (Fx_le_Fx_of_subset (Set.subset_insert _ _) s1))
        exact ⟨e, ⟨show W.π e • V = V by rw [k, mul_smul, s2, g2], show W.π e (r n) = r n by rw [k]; exact g4⟩,
          show Z.pr e = _ by rw [pr, k, map_mul, s3, res_eq_one_iff_fixes_Cs.2 (mem_Fx_iff_forall_apply_eq.2 (by rintro _ ⟨a, rfl⟩; exact g1 a)), one_mul]⟩)
      ((cF 0).inter (isClosed_singleton.preimage Z.con.2.2)).isCompact fun n => (cF n).inter (isClosed_singleton.preimage Z.con.2.2)
    rw [Set.mem_iInter] at he
    exact ⟨⟨e, Subgroup.mem_iInf.2 fun n => (he n).1, show Z.pr e ∈ _ from (he 0).2 ▸ σ.2⟩, Subtype.ext (he 0).2⟩) (U.isOpen.preimage continuous_subtype_val)
  have j1 : ∀ q, W.π (Z.j q) = 1 := fun q => W.rng.2.1.ge ⟨q, rfl⟩
  let i : Y.Q →* f.rangeRestrict.ker := (Z.j.codRestrict E' fun q => Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun n => ⟨show W.π _ • V = V by rw [j1, one_smul], show W.π _ • r n = r n by rw [j1, one_smul]⟩,
    show Z.pr _ ∈ padicInertiaSubgroup p from (Z.inn 1 q).2 ▸ one_mem _⟩).codRestrict _ fun q => Subtype.ext (Subtype.ext (Z.inn 1 q).2)
  obtain ⟨s, a, b⟩ := InertiaProjectiveLifting.inertiaProjectiveProP_holds p f.range E' f.rangeRestrict o (((Z.con.2.2.comp continuous_subtype_val).subtype_mk _).subtype_mk _) f.rangeRestrict_surjective fun N u _ => by
    rw [← N.index_comap_of_surjective (f := i)]
    · exact Y.pro ⟨_, u.preimage ((Z.con.1.subtype_mk _).subtype_mk _)⟩
    rintro ⟨⟨e, k, k'⟩, n⟩
    have n : Z.pr e = 1 := congrArg (·.1.1) n
    have k := Subgroup.mem_iInf.1 k
    obtain ⟨q, w⟩ := W.rng.2.1.le (s_one v t0 l h (fun a => mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 (pr e ▸ n)) _ ⟨a, rfl⟩) (k 0).1 fun n => (k n).2)
    exact ⟨q, Subtype.ext (Subtype.ext w)⟩
  exact ⟨_, E'.subtype.comp s, o, continuous_subtype_val.comp a, fun x => ⟨congrArg (·.1.1) (b x), (Subgroup.mem_iInf.1 (s x).2.1 0).1⟩⟩
end ProPGrothendieck.SO.G
