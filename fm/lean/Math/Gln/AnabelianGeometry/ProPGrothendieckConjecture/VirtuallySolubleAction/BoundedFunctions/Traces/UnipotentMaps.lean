import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Lemmas.Part07

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Multiplicative Filter Topology
open scoped Classical
theorem hasEigenvalue_of_trace_pow_eq {C X Y : Type} [Field C] [CharZero C] [AddCommGroup X] [Module C X] [FiniteDimensional C X] [AddCommGroup Y] [Module C Y] [FiniteDimensional C Y] {A : End C X} {B : End C Y}
    (h : ∀ n, LinearMap.trace _ _ (A ^ n) = LinearMap.trace _ _ (B ^ n)) {μ} (e : A.HasEigenvalue μ) : B.HasEigenvalue μ := by
  have t : ∀ P : Polynomial C, LinearMap.trace _ _ (P.aeval A) = LinearMap.trace _ _ (P.aeval B) := fun P => by
    induction P using Polynomial.induction_on' with
    | add _ _ a b => simp [a, b]
    | monomial n a => simp [Polynomial.aeval_monomial, ← Algebra.smul_def, h]
  have : IsArtinian (Polynomial C) (AEval C (End C X) A) := isArtinian_of_tower C inferInstance
  obtain ⟨n, y, k⟩ := IsArtinian.exists_pow_succ_smul_dvd (M := span (Polynomial C) {AEval.of C (End C X) A 1}) (minpoly C B) ⟨_, mem_span_singleton_self _⟩
  obtain ⟨_, m⟩ := y
  obtain ⟨q, rfl⟩ := mem_span_singleton.1 m
  generalize hQ : minpoly C B = Q at k
  replace k : (Q ^ (n + 1) * q).aeval A = (Q ^ n).aeval A := by
    have := congrArg (fun z => (AEval.of C (End C X) A).symm z.1) k
    simpa [← mul_smul, ← AEval.of_aeval_smul] using this
  have i : ∀ j, ((Q * q) ^ j * Q ^ n).aeval A = (Q ^ n).aeval A := fun j => by
    induction j with
    | zero => simp
    | succ j a => rw [show (Q * q) ^ (j + 1) * Q ^ n = (Q * q) ^ j * (Q ^ (n + 1) * q) by ring, map_mul, k, ← map_mul, a]
  have z : ((Q * q) ^ (n + 1)).aeval A = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff (by
    rw [IsIdempotentElem, ← map_mul, show (Q * q) ^ (n + 1) * (Q * q) ^ (n + 1) = (Q * q) ^ (n + 1) * Q ^ n * (Q * q ^ (n + 1)) by ring, map_mul, i, ← map_mul]
    congr 1; ring)).1 (by rw [t]; simp [← hQ])
  obtain ⟨v, w⟩ := e.exists_hasEigenvector
  have := End.aeval_apply_of_hasEigenvector (p := Q ^ n) w
  rw [← i (n + 1), map_mul, z, zero_mul, LinearMap.zero_apply, eq_comm, smul_eq_zero, or_iff_left w.2, Polynomial.eval_pow] at this
  exact End.hasEigenvalue_iff_isRoot.2 (hQ ▸ eq_zero_of_pow_eq_zero this)
variable {p : ℕ} [hp : Fact p.Prime]
theorem dense_compl_of_isCompact_padicComplex {K : Set ℂ_[p]} (c : IsCompact K) : Dense Kᶜ := by
  refine Metric.dense_iff.2 fun z r r0 => ?_
  obtain ⟨u, u0, u1⟩ := NormedField.exists_norm_lt ℂ_[p] r0
  obtain ⟨T, -, f, s⟩ := c.finite_cover_balls u0
  have n := norm_pos_iff.1 u0
  obtain ⟨t, t1, h⟩ := exists_norm_le_one_far_from_finset₂ (f.toFinset.image fun w => (w - z) / u)
  refine ⟨z + u * t, by simpa using (mul_le_of_le_one_right u0.le t1).trans_lt u1, fun m => ?_⟩
  obtain ⟨w, a, b⟩ := Set.mem_iUnion₂.1 (s m)
  replace h := h _ (Finset.mem_image_of_mem _ (f.mem_toFinset.2 a))
  rw [mem_ball_iff_norm, show z + u * t - w = u * (t - (w - z) / u) by field_simp; ring, norm_mul, mul_lt_iff_lt_one_right u0] at b
  generalize (w - z) / u = v at h b
  have := IsUltrametricDist.norm_add_le_max (1 - v) (-(0 - v))
  rw [norm_neg] at this
  have a := h 1
  have c := h 0
  simp only [norm_one, norm_zero, max_self, one_mul, max_eq_left zero_le_one] at a c
  exact (this.trans_lt (max_lt (a.trans_lt b) (c.trans_lt b))).ne (by simp)
theorem exists_mem_span_with_common_zeros {X I : Type} [TopologicalSpace X] [CompactSpace X] (W : Submodule ℂ_[p] (X → ℂ_[p])) (c : ∀ f ∈ W, Continuous f) (l : I → X → ℂ_[p]) (m : ∀ i, l i ∈ W) (S : Finset I) :
    ∃ f ∈ span ℂ_[p] (Set.range l), ∀ y, f y = 0 → ∀ i ∈ S, l i y = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert i S _ h =>
    obtain ⟨f, a, h⟩ := h
    have k : ∀ n : ℕ, IsCompact ((fun y => f y / l i y) '' {y | 1 / (n + 1 : ℝ) ≤ ‖l i y‖}) := fun n => (isClosed_le continuous_const (c _ (m i)).norm).isCompact.image_of_continuousOn
      ((c f (span_le.2 (Set.range_subset_iff.2 m) a)).continuousOn.div (c _ (m i)).continuousOn fun y o => norm_pos_iff.1 (lt_of_lt_of_le (by positivity) o))
    obtain ⟨t, o⟩ := (dense_iInter_of_isOpen (fun n => (k n).isClosed.isOpen_compl) fun n => dense_compl_of_isCompact_padicComplex (k n)).nonempty
    refine ⟨f - t • l i, sub_mem a (smul_mem _ _ (subset_span ⟨i, rfl⟩)), fun y e => ?_⟩
    have : l i y = 0 := by_contra fun z => (exists_nat_one_div_lt (norm_pos_iff.2 z)).elim fun n b => Set.mem_iInter.1 o n ⟨y, b.le, (div_eq_iff z).2 (sub_eq_zero.1 e)⟩
    exact Finset.forall_mem_insert _ _ _ |>.2 ⟨this, h y (by simpa [this] using e)⟩
variable {V : Type} [Group V] [TopologicalSpace V]
theorem isCutOutByPadicHoms_zeros_of_cocycle [IsTopologicalGroup V] (u : HasFreeFiniteRankHomology p V) {c : V → ℂ_[p]} (m : c ∈ ContinuousTwistedCocycles (1 : Pt p V)) : IsCutOutByPadicHoms p {y | c y = 0} := by
  obtain ⟨a1, a2, a3, n, x, χ, a4⟩ := u
  have u : IsUniversalCharacterBasis x χ := ⟨a1, a2, a3, a4⟩
  obtain ⟨c0, c1⟩ := mem_continuousTwistedCocycles_iff₂.1 m
  let h : V →* Multiplicative ℂ_[p] := .mk' (fun y => ofAdd (c y)) fun a b => by simp [c1]
  let T := span ℚ_[p] (Set.range (c ∘ x))
  have : FiniteDimensional ℚ_[p] T := .span_of_finite _ (Set.finite_range _)
  have t : ∀ y, c y ∈ T := mem_closed_subgroup_of_generators_mem₄ u (T.toAddSubgroup.toSubgroup.comap h) (T.closed_of_finiteDimensional.preimage c0) fun i => subset_span ⟨i, rfl⟩
  intro y o
  obtain ⟨f, k⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff ℚ_[p] (c y)).1 o)
  have d : Continuous fun y => f (c y) := (f.domRestrict T).continuous_of_finiteDimensional.comp (c0.subtype_mk t)
  obtain ⟨R, b⟩ := (isCompact_range d).isBounded.exists_norm_le
  obtain ⟨w, w1⟩ := NormedField.exists_lt_norm ℚ_[p] (max R 0)
  have w0 := (le_max_right _ _).trans_lt w1
  have e : ∀ y, ‖f (c y) / w‖ ≤ 1 := fun y => by rw [norm_div, div_le_one w0]; exact (b _ ⟨y, rfl⟩).trans ((le_max_left _ _).trans w1.le)
  refine ⟨.mk' (fun y => ofAdd ⟨_, e y⟩) fun a b => Subtype.ext (by simp [c1, add_div]; rfl), (d.div_const w).subtype_mk e, fun z => div_ne_zero k (norm_pos_iff.1 w0) (congrArg Subtype.val z), fun b (z : c b = 0) => Subtype.ext ?_⟩
  show f (c b) / w = 0
  simp [z]
theorem exists_character_ne_one_norm_sub_one_le {l : V →* Multiplicative ℤ_[p]} (c : Continuous l) {y} (n : l y ≠ 1) {ε : ℝ} (e : 0 < ε) : ∃ χ : Pt p V, Continuous χ ∧ χ ≠ 1 ∧ l.ker ≤ χ.ker ∧ ∀ y, ‖χ y - 1‖ ≤ ε := by
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨j, b⟩ := exists_pow_lt_of_lt_one (lt_min e one_pos) p1
  rw [← norm_pow, lt_min_iff] at b
  have tp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℚ_[p]) ^ j) (by rw [← norm_algebraMap' ℂ_[p]]; simpa using b.2)
  have : IsBoundedSMul ℤ_[p] ℚ_[p] := .of_norm_smul_le fun a b => (norm_mul_le a.1 b :)
  obtain ⟨κ, ck, k1⟩ : ∃ κ : AddChar ℤ_[p] ℂ_[p], Continuous κ ∧ κ 1 = 1 + p ^ j := ⟨(algebraMap ℚ_[p] ℂ_[p]).toMonoidHom.compAddChar (PadicInt.addChar_of_value_at_one _ tp),
    (continuous_algebraMap ℚ_[p] ℂ_[p]).comp (PadicInt.continuous_addChar_of_value_at_one tp), by simp⟩
  refine ⟨κ.toMonoidHom.comp l, ck.comp c, fun z => ?_, fun _ (z : l _ = 1) => by simp [z], fun y => ?_⟩
  · have := op_mem (l := MonoidHom.id _) continuous_id κ.toMonoidHom.ker (isClosed_eq ck continuous_const) (by simp) (DFunLike.congr_fun z y) (z := ofAdd ((p ^ (l y).toAdd.valuation : ℕ) • 1))
      (PadicInt.unitCoeff n)⁻¹.1 (by rw [Units.eq_inv_mul_iff_mul_eq]; simpa using (PadicInt.unitCoeff_spec (x := (l y).toAdd) n).symm)
    replace := (κ.map_nsmul_eq_pow _ _).symm.trans this
    rw [k1] at this
    have := hp.out.ne_zero
    norm_cast at *
    simp_all
  · refine le_trans (PadicInt.denseRange_natCast.induction_on (p := fun t => ‖κ t - 1‖ ≤ ‖(p : ℂ_[p]) ^ j‖) (l y).toAdd (isClosed_le (by fun_prop) continuous_const) fun n => ?_) b.1.le
    rw [← nsmul_one, κ.map_nsmul_eq_pow, k1]
    obtain ⟨s, o⟩ := sub_dvd_pow_sub_pow (1 + (p : ℤ) ^ j) 1 n
    replace o := congrArg (Int.cast : ℤ → ℂ_[p]) o
    push_cast at o
    rw [one_pow, add_sub_cancel_left] at o
    rw [o, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ s)
theorem exists_finiteOrderCharacter_of_generic {R : Pt p V → Prop} (h : HoldsAtGeneralFiniteOrderPoints R) : ∃ ψ ∈ FiniteOrderCharacters₂ p V, R ψ := by
  obtain ⟨S, s, h⟩ := h
  obtain ⟨l, c, n⟩ : ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ ∀ y ∈ S, (l y).toAdd ≠ 0 := by
    clear h
    induction S using Finset.induction_on with
    | empty => exact ⟨1, continuous_const, by simp⟩
    | insert z S _ i =>
      obtain ⟨l, c, n⟩ := i fun y m => s y (Finset.mem_insert_of_mem m)
      obtain ⟨l', c', n'⟩ := by simpa using s z (Finset.mem_insert_self ..)
      obtain ⟨j, o⟩ := ((insert z S).finite_toSet.biUnion fun y m => Set.Subsingleton.finite (s := {j : ℕ | (l y).toAdd + j * (l' y).toAdd = 0}) fun a u b v => by
        have : ((a : ℤ_[p]) - b) * (l' y).toAdd = 0 := by rw [Set.mem_ofPred] at u v; linear_combination u - v
        refine (mul_eq_zero.1 this).elim (fun e => Nat.cast_injective (sub_eq_zero.1 e)) fun e => ((Finset.mem_insert.1 m).elim (fun r => n' (r ▸ e)) fun r => n y r ?_).elim
        simpa [e] using u).infinite_compl.nonempty
      exact ⟨l * l' ^ j, c.mul (c'.pow j), fun y m e => o (Set.mem_biUnion m (by simpa using e))⟩
  obtain ⟨N, b⟩ := (S.image fun y => (l y).toAdd.valuation).bddAbove
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (N + 1))
  let ψ : Pt p V := ((AddChar.zmodChar _ z.pow_eq_one).compAddMonoidHom (PadicInt.toZModPow (N + 1)).toAddMonoidHom).toMonoidHom.comp l
  have m : ψ ∈ FiniteOrderCharacters₂ p V := ((IR.J2.isLocallyConstant_toZModPow₂ (N + 1)).comp_continuous c).comp (AddChar.zmodChar _ z.pow_eq_one)
  refine ⟨ψ, m, h ψ m (fun y o => by simp [ψ, o l c]) fun y o e => ?_⟩
  have : (l y).toAdd ∈ RingHom.ker (PadicInt.toZModPow (N + 1)) := ((AddChar.zmodChar_primitive_of_primitive_root _ z).zmod_char_eq_one_iff _ _).1 e
  rw [PadicInt.ker_toZModPow, PadicInt.mem_span_pow_iff_le_valuation _ (n y o)] at this
  exact absurd (b (Finset.mem_image_of_mem _ o)) (by omega)
theorem generic_at_finiteOrder_and {R R' : Pt p V → Prop} (h : HoldsAtGeneralFiniteOrderPoints R) (h' : HoldsAtGeneralFiniteOrderPoints R') : HoldsAtGeneralFiniteOrderPoints fun ψ => R ψ ∧ R' ψ :=
  let ⟨S, a, b⟩ := h
  let ⟨T, c, d⟩ := h'
  ⟨S ∪ T, fun y m => (Finset.mem_union.1 m).elim (a y) (c y), fun ψ m o k => ⟨b ψ m o fun y q => k y (Finset.mem_union_left _ q), d ψ m o fun y q => k y (Finset.mem_union_right _ q)⟩⟩
variable [IsTopologicalGroup V] [CompactSpace V]
omit [IsTopologicalGroup V] in
theorem norm_eigenvalue_sub_one_le₂ {k : V → V} (h : ∀ ψ : Pt p V, Continuous ψ → ∀ y, ψ (k y) = ψ y) {χ : Pt p V} {ε : ℝ} (e : 0 < ε) (b : ∀ y, ‖χ y - 1‖ ≤ ε) {c} (m : c ∈ ContinuousTwistedCocycles χ) (n : c ≠ 0) {μ : ℂ_[p]} (o : c ∘ k = μ • c) : ‖μ - 1‖ ≤ ε := by
  obtain ⟨c0, c1⟩ := mem_continuousTwistedCocycles_iff₂.1 m
  obtain ⟨z, -, mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c0.norm.continuousOn
  have z0 : 0 < ‖c z‖ := (Function.ne_iff.1 n).elim fun y a => (norm_pos_iff.2 a).trans_le (mx trivial)
  let D := IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] (mul_pos e z0)
  have d : ∀ t, t ∈ D.toAddSubgroup ↔ ‖t‖ ≤ ε * ‖c z‖ := fun t => mem_closedBall_zero_iff
  let f : V →* Multiplicative (ℂ_[p] ⧸ D.toAddSubgroup) := .mk' (fun y => ofAdd ↑(c y)) fun u v => congrArg ofAdd (QuotientAddGroup.eq_iff_sub_mem.2 ((d _).2 (by
    rw [c1, show c u + χ u * c v - (c u + c v) = (χ u - 1) * c v by ring, norm_mul]
    exact mul_le_mul (b u) (mx trivial) (norm_nonneg _) e.le)))
  have := QuotientAddGroup.discreteTopology D.isOpen
  have lc : IsLocallyConstant f := (IsLocallyConstant.iff_continuous _).2 (QuotientAddGroup.continuous_mk.comp c0)
  have : Finite f.range := lc.range_finite
  have : NeZero (Monoid.exponent f.range) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : f.rangeRestrict (k z / z) = 1 := by_contra fun a => (CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ_[p] a).elim fun φ w => w (Units.ext (by
    have := h ((Units.coeHom _).comp (φ.comp f.rangeRestrict)) ((IsLocallyConstant.desc f.rangeRestrict Subtype.val lc Subtype.val_injective).comp fun t => (φ t : ℂ_[p])).continuous z
    rw [map_div, map_div, show φ (f.rangeRestrict (k z)) = φ (f.rangeRestrict z) from Units.ext this, div_self']))
  rw [map_div, div_eq_one] at this
  replace := (d _).1 (QuotientAddGroup.eq_iff_sub_mem.1 (congrArg Subtype.val this))
  rw [show c (k z) = μ * c z from congrFun o z, ← sub_one_mul, norm_mul] at this
  exact le_of_mul_le_mul_right this z0
omit [IsTopologicalGroup V] [CompactSpace V] in
theorem comp_aut_mem_zc {k : MulAut V} (c : Continuous k) {χ : Pt p V} (h : ∀ y, χ (k y) = χ y) {d} (m : d ∈ ContinuousTwistedCocycles χ) : d ∘ k ∈ ContinuousTwistedCocycles χ := mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp c, fun u v => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2, h]⟩
omit [IsTopologicalGroup V] [CompactSpace V] in
theorem exists_end_hasEigenvalue_iff_cocycle {k : MulAut V} (c : Continuous k) {χ : Pt p V} (h : ∀ y, χ (k y) = χ y) : ∃ A : End ℂ_[p] (IR.TwistedFirstCohomology χ), (∀ n : ℕ, IsActionOnCohomology χ ⇑(k ^ n) (A ^ n)) ∧
    ∀ μ ≠ 1, A.HasEigenvalue μ ↔ ∃ d ∈ ContinuousTwistedCocycles χ, d ≠ 0 ∧ d ∘ k = μ • d := by
  let K : End ℂ_[p] (ContinuousTwistedCocycles χ) := (LinearMap.funLeft ℂ_[p] ℂ_[p] k).restrict fun _ => comp_aut_mem_zc c h
  have b : ∀ d ∈ TwistedCoboundaries χ, d ∘ k = d := fun d m => by
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 m
    ext; simp [h]
  let A : End ℂ_[p] (IR.TwistedFirstCohomology χ) := mapQ _ _ K fun d m => show d.1 ∘ k ∈ TwistedCoboundaries χ from (b _ m).symm ▸ m
  refine ⟨A, fun n => ?_, fun μ n => ⟨fun e => ?_, fun ⟨d, m, z, e⟩ => ?_⟩⟩
  · induction n with
    | zero => exact fun d => ⟨d, rfl, rfl⟩
    | succ n i => exact fun d => let ⟨e, u, v⟩ := i (K d); ⟨e, by rw [u, pow_succ']; rfl, by rw [pow_succ]; exact v⟩
  · obtain ⟨v, w, z⟩ := e.exists_hasEigenvector
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have m : d.1 ∘ k - μ • d.1 ∈ TwistedCoboundaries χ := (Submodule.Quotient.eq ((TwistedCoboundaries χ).submoduleOf (ContinuousTwistedCocycles χ)) (x := K d) (y := μ • d)).1 (End.mem_eigenspace_iff.1 w)
    refine ⟨d.1 ∘ k - d.1, sub_mem (K d).2 d.2, fun o => z ((Quotient.mk_eq_zero _).2 ?_), funext fun y => ?_⟩
    · rwa [sub_eq_zero.1 o, ← neg_mem_iff, neg_sub, show μ • d.1 - d.1 = (μ - 1) • d.1 by rw [sub_smul, one_smul], smul_mem_iff _ (sub_ne_zero.2 n)] at m
    · have := congrFun (b _ m) y
      simp only [Function.comp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
  · refine End.hasEigenvalue_of_hasEigenvector (x := Submodule.Quotient.mk ⟨d, m⟩) ⟨End.mem_eigenspace_iff.2 (congrArg Submodule.Quotient.mk (Subtype.ext e : K ⟨d, m⟩ = μ • ⟨d, m⟩)), fun o => z ?_⟩
    rw [b d ((Quotient.mk_eq_zero ((TwistedCoboundaries χ).submoduleOf (ContinuousTwistedCocycles χ))).1 o)] at e
    exact (smul_eq_zero.1 (show (μ - 1) • d = 0 by rw [sub_smul, ← e, one_smul, sub_self])).resolve_left (sub_ne_zero.2 n)
theorem unipotent_of_tracesInvariantUnderHull (u : HasFreeFiniteRankHomology p V) {k : MulAut V} (c : Continuous k) (h : ∀ ψ : Pt p V, Continuous ψ → ∀ y, ψ (k y) = ψ y) {N : Set (V → V)} (n : ∀ j : ℕ, ⇑(k ^ j) ∈ N) {l} (m : l ∈ ContinuousTwistedCocycles (1 : Pt p V)) (t : TracesInvariantUnderHull N l)
    {χ : Pt p V} (cχ : Continuous χ) (b : ∀ y, l y = 0 → χ y = 1) : ∀ d ∈ ContinuousTwistedCocycles χ, ∃ j, (fun d => d ∘ k - d)^[j] d = 0 := by
  have sa := isCutOutByPadicHoms_zeros_of_cocycle u m
  obtain ⟨-, -, -, _, x, -, -, -, dn⟩ := u
  have fd := i1_fd (p := p) x dn
  let K : End ℂ_[p] (ContinuousTwistedCocycles χ) := (LinearMap.funLeft ℂ_[p] ℂ_[p] k).restrict fun _ => comp_aut_mem_zc c (h χ cχ)
  have : ⊤ ≤ K.maxGenEigenspace 1 := by
    rw [← K.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun μ => (eq_or_ne μ 1).elim (fun e => e ▸ le_rfl) fun z => le_of_eq_of_le (by_contra fun o => ?_) bot_le
    obtain ⟨⟨d, dm⟩, w, d0⟩ := End.HasEigenvalue.exists_hasEigenvector ((End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one ENat.top_pos).1 o)
    replace d0 : d ≠ 0 := fun o => d0 (Subtype.ext o)
    replace w : d ∘ k = μ • d := congrArg Subtype.val (End.mem_eigenspace_iff.1 w)
    refine z (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => ?_)))
    rw [zero_add]
    rcases eq_or_ne χ 1 with rfl | o
    · exact norm_eigenvalue_sub_one_le₂ h e (by simpa using e.le) dm d0 w
    obtain ⟨y, a⟩ := DFunLike.ne_iff.1 o
    obtain ⟨f, f0, f1, f2⟩ := sa y (mt (b y) a)
    obtain ⟨ω, g0, g1, g2, g3⟩ := exists_character_ne_one_norm_sub_one_le f0 f1 e
    obtain ⟨s, s0, s1, rfl⟩ : ∃ s : Pt p V, Continuous s ∧ (∀ y, l y = 0 → s y = 1) ∧ χ * s = ω := ⟨invMonoidHom.comp χ * ω, ((cχ.comp continuous_inv).mul g0).congr fun y => by simp,
      fun y q => by simp [b y q, show ω y = 1 from g2 (f2 y q)], MonoidHom.ext fun y => by simp [((Group.isUnit y).map χ).ne_zero]⟩
    obtain ⟨A, A0, A1⟩ := exists_end_hasEigenvalue_iff_cocycle c (h χ cχ)
    obtain ⟨B, B0, B1⟩ := exists_end_hasEigenvalue_iff_cocycle c (h _ g0)
    obtain ⟨d, q0, q1, q2⟩ := (B1 μ z).1 (hasEigenvalue_of_trace_pow_eq (fun j => t _ (n j) χ s _ _ cχ s0 o g1 s1 (A0 j) (B0 j)) ((A1 μ z).2 ⟨d, dm, d0, w⟩))
    exact norm_eigenvalue_sub_one_le₂ h e g3 q0 q1 q2
  intro d m
  obtain ⟨j, e⟩ := (End.mem_maxGenEigenspace _ _ _).1 (this (mem_top (x := ⟨d, m⟩)))
  refine ⟨j, .trans ?_ (congrArg Subtype.val e)⟩
  rw [End.pow_apply]
  exact (Function.Semiconj.iterate_right (f := Subtype.val) (fun d => by simp; rfl) j ⟨d, m⟩).symm
theorem exists_cr_le_of_fv [TotallyDisconnectedSpace V] (u : HasFreeFiniteRankHomology p (⊤ : Subgroup V)) {U : Subgroup V} (o : IsOpen (U : Set V)) : ∃ O ≤ U, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O := by
  obtain ⟨a1, a2, a3, n, x, χ, a4⟩ := u
  have u : IsUniversalCharacterBasis x χ := ⟨a1, a2, a3, a4⟩
  obtain ⟨N, s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o U.one_mem
  have := N.isNormal'
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := QuotientGroup.discreteTopology N.isOpen
  have f : {f : V →* V ⧸ N.toSubgroup | Continuous f}.Finite := Set.Finite.of_injOn (f := fun (f : V →* _) i => f (x i)) (Set.mapsTo_univ _ _)
    (fun f a g b e => MonoidHom.ext fun y => mem_closed_subgroup_of_generators_mem₄ u ((f.eqLocus g).subgroupOf ⊤) ((isClosed_eq a b).preimage continuous_subtype_val) (congrFun e) ⟨y, trivial⟩) Set.finite_univ
  refine ⟨⨅ f ∈ {f : V →* V ⧸ N.toSubgroup | Continuous f}, f.ker, fun y m => s ((QuotientGroup.eq_one_iff y).1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 m (QuotientGroup.mk' _)) QuotientGroup.continuous_mk)), ?_, fun k c y m => ?_⟩
  · simp only [Subgroup.coe_iInf]
    exact f.isOpen_biInter fun g c => (isOpen_discrete {1}).preimage c
  · simp only [Subgroup.mem_iInf] at m ⊢
    exact fun g d => m (g.comp k.toMonoidHom) (d.comp c)
end ProPGrothendieck.VirtuallySolubleAction
