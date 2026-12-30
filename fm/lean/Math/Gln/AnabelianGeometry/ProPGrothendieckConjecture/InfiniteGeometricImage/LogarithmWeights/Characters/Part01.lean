import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.GradedPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.SurfaceRelation.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.SO.P
open Filter Topology Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative PadicInt
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem isNilpotent_pow_sub_one_of_eigenvalues {C V : Type} [Field C] [IsAlgClosed C] [AddCommGroup V] [Module C V] [Module.Finite C V] {T : End C V} {e : ℕ} (h : ∀ (β : C) v, v ≠ 0 → T v = β • v → β ^ e = 1) : IsNilpotent (T ^ e - 1) :=
  End.isNilpotent_iff_of_finite.2 fun v => (End.mem_maxGenEigenspace _ 1 v).1 ((T.iSup_maxGenEigenspace_eq_top.ge.trans (iSup_le fun β w m => by
    by_cases o : w = 0
    · simp [o]
    obtain ⟨u, a⟩ := (End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (f := T) (μ := β) (k := ⊤) (by simp)).1 ((Submodule.ne_bot_iff _).2 ⟨w, m, o⟩) |>.exists_hasUnifEigenvector
    obtain ⟨k, m⟩ := (End.mem_maxGenEigenspace _ _ _).1 m
    have c : Commute T (β • 1) := (Commute.one_right T).smul_right β
    refine (End.mem_maxGenEigenspace (T ^ e) 1 w).2 ⟨k, ?_⟩
    rw [← h β u a.2 a.apply_eq_smul, ← one_pow (M := End C V) e, ← smul_pow, ← c.geom_sum₂_mul, Commute.mul_pow ((c.geom_sum₂_mul e).trans (c.mul_geom_sum₂ e).symm), End.mul_apply, m, map_zero])) trivial) |>.imp fun _ t => by simpa using t
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {g : ℕ} {x : Fin g ⊕ Fin g → V} (o : p ≠ 2) (pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p V) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {k : V → V}
  (hk : ∀ φ : V → ℤ_[p], Continuous φ → (∀ a b c y, SurfaceGroupOuterActions.IteratedDifference₂ [a, b, c] φ y = 0) → ∀ y, φ (k y) = φ y)
include o pp sf hk
theorem prime_pow_dvd_cocycle_apply_sub {n : ℕ} {ψ : V →* ℤ_[p]} (cψ : Continuous ψ) (h : ∀ y, (p : ℤ_[p]) ^ n ∣ ψ y - 1) {c : V → ℤ_[p]} (cc : Continuous c) (z : ∀ u v, c (u * v) = c u + ψ u * c v) (y) : (p : ℤ_[p]) ^ (n + n) ∣ c (k y) - c y := by
  obtain ⟨A, _, _, ι, ⟨-, a1, a2⟩, un, i, e, -⟩ := truncatedGroupRingExists_holds p V g x o pp sf 3
  have e1 : ι (k y) = ι y := e.ext_elem fun w => hk (fun y => e.coord w (ι y)) (continuous_iff_continuousAt.2 fun y => Metric.tendsto_nhds.2 fun ε a => by
      obtain ⟨m, hm⟩ := exists_pow_neg_lt p a
      filter_upwards [((a1 m).preimage (continuous_mul_const y⁻¹)).mem_nhds ⟨0, by simp⟩] with u ⟨t, b⟩
      rw [dist_eq_norm, ← map_sub, show ι u - ι y = p ^ m • (t * ι y) by rw [← smul_mul_assoc, ← b, sub_mul, ← map_mul]; simp, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
      exact ((norm_le_pow_iff_mem_span_pow _ m).2 (Ideal.mem_span_singleton.2 ⟨_, rfl⟩)).trans_lt hm) (fun a b c y => by
      have := congrArg (fun t => e.coord w (t * ι y)) (a2 [c, b, a] rfl)
      simp only [List.map, List.prod_cons, List.prod_nil, mul_one, mul_sub, sub_mul, one_mul, map_sub, zero_mul, map_zero] at this
      simp only [SurfaceGroupOuterActions.IteratedDifference₂, map_mul, ← mul_assoc] at this ⊢
      linear_combination this) y
  let r := toZModPow (p := p) (n + n)
  let _ := r.toAlgebra
  have r0 : ∀ a, r a = 0 ↔ (p : ℤ_[p]) ^ (n + n) ∣ a := fun a => by rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]
  have c1 : c 1 = 0 := by simpa using z 1 1
  let j : V →* Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + n))) := ⟨⟨fun y => !![r (ψ y), r (c y); 0, 1], by simp [c1, Matrix.one_fin_two]⟩, fun u v => by simp [z, add_comm]⟩
  have lc : IsLocallyConstant r := (IsLocallyConstant.iff_eventually_eq _).2 fun a => mem_of_superset (Metric.closedBall_mem_nhds a (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-(n + n : ℕ) : ℤ))) fun b m =>
    sub_eq_zero.1 ((map_sub r b a).symm.trans ((r0 _).2 (Ideal.mem_span_singleton.1 ((norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 m)))))
  obtain ⟨f, hf⟩ := un _ j ⟨inferInstance, fun m => (((lc.comp_continuous cψ).prodMk (lc.comp_continuous cc)).comp fun t => !![t.1, t.2; 0, 1]) {t | ∃ s, t - 1 = p ^ m • s}, fun l a => by
    obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.1 a
    have : (r (ψ u) - 1) * (r (ψ v) - 1) = 0 := by rw [← map_one r, ← r.map_sub, ← r.map_sub, ← r.map_mul]; exact (r0 _).2 (pow_add (p : ℤ_[p]) n n ▸ mul_dvd_mul (h u) (h v))
    ext a b
    fin_cases a <;> fin_cases b <;> simp [j, Matrix.mul_apply, ← mul_assoc, this]⟩
  have := congrFun₂ ((congrFun hf _).symm.trans ((congrArg f e1).trans (congrFun hf y))) 0 1
  exact (r0 _).1 (by rw [map_sub]; exact sub_eq_zero.2 this)
theorem prime_pow_dvd_eigenvalue_sub_one {n : ℕ} {ψ : V →* ℤ_[p]} (cψ : Continuous ψ) (h : ∀ y, (p : ℤ_[p]) ^ n ∣ ψ y - 1) {c : V → ℂ_[p]} (cc : Continuous c) (z : ∀ u v, c (u * v) = c u + zC p (ψ u) * c v) (c0 : c ≠ 0) {a} (e : ∀ y, c (k y) = zC p a * c y) :
    (p : ℤ_[p]) ^ (n + n) ∣ a - 1 := by
  let S := Submodule.span ℚ_[p] (Set.range (c ∘ x))
  have : FiniteDimensional ℚ_[p] S := .span_of_finite _ (Set.finite_range _)
  have s : ∀ (a : ℤ_[p]) b, zC p a * b = a.1 • b := fun a b => (Algebra.smul_def a.1 b).symm
  have c1 : c 1 = 0 := by simpa using z 1 1
  have m : ∀ y, c y ∈ S := SurfaceGroupOuterActions.M.mk_dense pp sf ⟨⟨⟨c ⁻¹' S, fun {u v} a b => show c _ ∈ S by rw [z, s]; exact add_mem a (S.smul_mem _ b)⟩, show c 1 ∈ S from c1 ▸ zero_mem _⟩, fun {u} a => show c _ ∈ S by
    rw [eq_neg_of_add_eq_zero_left ((z u⁻¹ u).symm.trans (by rw [inv_mul_cancel, c1])), s]; exact neg_mem (S.smul_mem _ a)⟩ (S.closed_of_finiteDimensional.preimage cc) (by rintro (i | i) <;> exact Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨y, t⟩ := Function.ne_iff.1 c0
  obtain ⟨τ, t⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 t)
  have ct : Continuous fun y => τ (c y) := (τ.domRestrict S).continuous_of_finiteDimensional.comp (cc.subtype_mk m)
  obtain ⟨y₀, -, M⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty ct.norm.continuousOn
  have n0 : τ (c y₀) ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 t).trans_le (M trivial))
  convert prime_pow_dvd_cocycle_apply_sub o pp sf hk cψ h (c := fun y => ⟨τ (c y) / τ (c y₀), by rw [norm_div]; exact div_le_one_of_le₀ (M trivial) (norm_nonneg _)⟩) ((ct.div_const _).subtype_mk _)
    (fun u v => Subtype.ext (by simp [z, s, add_div, mul_div_assoc]; rfl)) y₀ using 1
  exact Subtype.ext (by simp [e, s, n0]; rfl)
end
theorem exists_character_congr_one_add_prime_pow_mul {n : ℕ} (n0 : n ≠ 0) : ∃ κ : Multiplicative ℤ_[p] →* ℤ_[p], Continuous κ ∧ ∀ s, (p : ℤ_[p]) ^ (n + n) ∣ κ (ofAdd s) - 1 - p ^ n * s := by
  have t : Tendsto (((p : ℤ_[p]) ^ n) ^ ·) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_lt_one_iff_dvd _).2 (dvd_pow_self _ n0))
  have c := continuous_addChar_of_value_at_one (p := p) t
  refine ⟨(addChar_of_value_at_one _ t).toMonoidHom, c, fun s => denseRange_natCast.induction_on s ?_ fun m => ?_⟩
  · simp only [← Ideal.mem_span_singleton, ← norm_le_pow_iff_mem_span_pow]
    exact isClosed_le ((c.sub continuous_const).sub (continuous_const_mul _)).norm continuous_const
  rw [← nsmul_one m, ofAdd_nsmul, map_pow, show (addChar_of_value_at_one _ t).toMonoidHom (ofAdd 1) = _ from addChar_of_value_at_one_def t, nsmul_one, pow_add]
  induction m with
  | zero => simp
  | succ m i => convert dvd_add (i.mul_right (1 + p ^ n)) (dvd_mul_right _ (m : ℤ_[p])) using 1; push_cast; ring
end ProPGrothendieck.SO.P
