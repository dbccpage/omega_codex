import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CurvesOverTowers ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {k : Type} [Field k] [Algebra ℚ_[p] k] [Algebra k (Qb p)] [IsScalarTower ℚ_[p] k (Qb p)] [FiniteDimensional ℚ_[p] k] [Algebra k X.Ω] [IsScalarTower ℚ_[p] k X.Ω] [IsScalarTower k (Qb p) X.Ω]
  {M : IntermediateField k X.Ω}
theorem near_one_and {P Q : X.Au → Prop} (a : HyperbolicCurves.HoldsNearIdentity₃ X P) (b : HyperbolicCurves.HoldsNearIdentity₃ X Q) : HyperbolicCurves.HoldsNearIdentity₃ X fun s => P s ∧ Q s :=
  let ⟨S, s, u⟩ := a
  let ⟨T, t, v⟩ := b
  ⟨S ∪ T, s.union t, fun g m => ⟨u g (Fx_le_Fx_of_subset Set.subset_union_left m), v g (Fx_le_Fx_of_subset Set.subset_union_right m)⟩⟩
theorem galois_near_one_exists_restrictScalars_eq (fg : M.FG) : HyperbolicCurves.HoldsNearIdentity₃ X fun γ => ∃ (s : X.Ω ≃ₐ[M] X.Ω) (σ : Qb p ≃ₐ[k] Qb p), restrictScalarsToAut M s = γ ∧ ⇑σ = X.res γ ∧ ∀ y, algebraMap (Qb p) X.Ω (σ y) = s (algebraMap (Qb p) X.Ω y) := by
  obtain ⟨A, hA⟩ := Module.Finite.fg_top (R := ℚ_[p]) (M := k)
  obtain ⟨S, hS⟩ := fg
  refine ⟨(fun c : k => X.c (algebraMap k (Qb p) c)) '' A ∪ S, (A.finite_toSet.image _).union S.finite_toSet, fun γ m => ?_⟩
  have r : ∀ c : k, X.res γ (algebraMap k (Qb p) c) = algebraMap k (Qb p) c := fun c => DFunLike.congr_fun (LinearMap.ext_on hA
    (f := ((X.res γ : Qb p →ₐ[ℚ_[p]] Qb p).comp (IsScalarTower.toAlgHom ℚ_[p] k (Qb p))).toLinearMap) (g := (IsScalarTower.toAlgHom ℚ_[p] k (Qb p)).toLinearMap)
    fun x o => X.c.injective ((c_res_eq_apply_c γ _).trans (mem_Fx_iff_forall_apply_eq.1 m _ (.inl ⟨x, o, rfl⟩)))) c
  have e : ∀ c : k, algebraMap k X.Ω c = X.c (algebraMap k (Qb p) c) := fun c => IsScalarTower.algebraMap_apply k (Qb p) X.Ω c
  have f : ∀ x : M, γ x = x := fun x => ringEquiv_fixes_adjoin_of_fixes_generators (F := k) γ.toRingEquiv (S : Set X.Ω) (fun c => by
    show γ _ = _
    rw [e, ← c_res_eq_apply_c, r]) (fun x o => mem_Fx_iff_forall_apply_eq.1 m x (.inr o)) x (hS.ge x.2)
  exact ⟨.ofRingEquiv (f := γ.toRingEquiv) f, .ofRingEquiv (f := (X.res γ).toRingEquiv) r, AlgEquiv.ext fun _ => rfl, rfl, fun y => c_res_eq_apply_c γ y⟩
variable {E D : Type} [Group E] [TopologicalSpace E] [Pf E] [Group D] [TopologicalSpace D] [Pf D] {N : Subgroup (E × padicAbsGaloisGroup p)}
def brB (κ : N →* MulAut D) (h : Ge M →* D) (z : N) (γ : X.Au) : Prop := z.1.2 = X.res γ ∧ ∃ s : X.Ω ≃ₐ[M] X.Ω, restrictScalarsToAut M s = γ ∧ ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → h v = κ z (h u)
variable {κ : N →* MulAut D} {J : D →* E} {h : Ge M →* D} [Algebra.IsAlgebraic M X.Ω]
omit [Algebra k (Qb p)] [IsScalarTower ℚ_[p] k (Qb p)] [FiniteDimensional ℚ_[p] k] [IsScalarTower k (Qb p) X.Ω] in
theorem exists_finite_not_acts_away_from_one (n1 : IsClosed (N : Set (E × padicAbsGaloisGroup p))) (n4 : ∀ z, z ∈ N ∧ z.2 = 1 ↔ ∃ d, z = (J d, 1)) (n5 : ∀ z d, J (κ z d) = z.1.1 * J d * z.1.1⁻¹) (Jc : Continuous J) (Ji : Function.Injective J)
    (zc : ∀ d : D, (∀ x, d * x = x * d) → d = 1) (hc : Continuous h) (hs : Function.Surjective h) {U : Set E} (hU : U ∈ 𝓝 1) :
    ∃ T : Set X.Ω, T.Finite ∧ ∀ z ∈ {z : N | z.1.1 ∉ interior U}, ∀ γ ∈ X.PointwiseFixingSubgroup T, ¬ brB κ h z γ := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 n1.isCompact
  have cK : IsCompact {z : N | z.1.1 ∉ interior U} := (isOpen_interior.preimage (continuous_fst.comp continuous_subtype_val)).isClosed_compl.isCompact
  refine cK.induction_on (p := fun B => ∃ T : Set X.Ω, T.Finite ∧ ∀ z ∈ B, ∀ γ ∈ X.PointwiseFixingSubgroup T, ¬ brB κ h z γ) ⟨∅, Set.finite_empty, fun _ o => o.elim⟩ (fun _ _ l ⟨T, f, a⟩ => ⟨T, f, fun z o => a z (l o)⟩)
    (fun _ _ ⟨T, f, a⟩ ⟨T', f', a'⟩ => ⟨T ∪ T', f.union f', fun z o γ m => o.elim (fun o => a z o γ (Fx_le_Fx_of_subset Set.subset_union_left m)) fun o => a' z o γ (Fx_le_Fx_of_subset Set.subset_union_right m)⟩) fun z hz => ?_
  by_cases z1 : z.1.2 = 1
  · obtain ⟨d, hd⟩ := (n4 z.1).1 ⟨z.2, z1⟩
    have d1 : d ≠ 1 := fun o => hz (by rw [hd, o, map_one]; exact mem_interior_iff_mem_nhds.2 hU)
    obtain ⟨x, hx⟩ : ∃ x, d * x ≠ x * d := by_contra fun o => d1 (zc d fun x => not_not.1 fun n => o ⟨x, n⟩)
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := D) (isOpen_compl_singleton (x := d * x * d⁻¹ * x⁻¹)) (fun o => hx (by
      have o' : 1 = d * x * d⁻¹ * x⁻¹ := o
      rw [eq_mul_inv_iff_mul_eq, one_mul, eq_mul_inv_iff_mul_eq] at o'
      exact o'.symm))
    have kc : Continuous fun z' : N => κ z' x := (Jc.isClosedEmbedding Ji).isInducing.continuous_iff.2 (by simp only [Function.comp_def, n5]; fun_prop)
    have kz : κ z x = d * x * d⁻¹ := Ji (by rw [n5, hd, map_mul, map_mul, map_inv])
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨W', w, kW⟩ := (mem_nhds_subtype _ _ _).1 ((V.isOpen.preimage hc).mem_nhds (show (1 : Ge M) ∈ h ⁻¹' V by rw [Set.mem_preimage, map_one]; exact one_mem V))
    obtain ⟨T', hT'⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 w
    refine ⟨{z' : N | κ z' (h u) * (d * h u * d⁻¹)⁻¹ ∈ V}, mem_nhdsWithin_of_mem_nhds ((V.isOpen.preimage (kc.mul continuous_const)).mem_nhds (by
      show κ z (h u) * (d * h u * d⁻¹)⁻¹ ∈ V
      rw [kz, mul_inv_cancel]; exact one_mem V)), ↑T' ∪ u.1.symm '' T', T'.finite_toSet.union (T'.finite_toSet.image _), fun z' o γ m ⟨_, s, e, a⟩ => ?_⟩
    have := Ge_normal₃ M
    have sf : ∀ a ∈ (↑T' ∪ u.1.symm '' ↑T' : Set X.Ω), s a = a := fun a o => (DFunLike.congr_fun e a).trans (mem_Fx_iff_forall_apply_eq.1 m a o)
    have hv := a u (MulAut.conjNormal s u) rfl
    have m2 : MulAut.conjNormal s u * u⁻¹ ∈ h ⁻¹' V := kW (hT' _ fun a o => by
      show s (u.1 (s.symm (u.1.symm a))) = a
      rw [show s.symm (u.1.symm a) = u.1.symm a from s.symm_apply_eq.2 (sf _ (.inr ⟨a, o, rfl⟩)).symm, u.1.apply_symm_apply, sf a (.inl o)])
    rw [Set.mem_preimage, map_mul, map_inv, hv] at m2
    have e3 : (κ z' (h u) * (d * h u * d⁻¹)⁻¹)⁻¹ * (κ z' (h u) * (h u)⁻¹) = d * h u * d⁻¹ * (h u)⁻¹ := by group
    exact hV (e3 ▸ mul_mem (inv_mem o) m2 : d * h u * d⁻¹ * (h u)⁻¹ ∈ V) rfl
  · obtain ⟨y, hy⟩ : ∃ y, z.1.2 y ≠ y := by_contra fun o => z1 (AlgEquiv.ext fun y => not_not.1 fun n => o ⟨y, n⟩)
    refine ⟨{z' : N | z'.1.2 y = z.1.2 y}, mem_nhdsWithin_of_mem_nhds (((continuous_snd.comp continuous_subtype_val).tendsto z).eventually (RestrictedRamification.eventually_algEquiv_apply_eq₃ z.1.2 y)), {X.c y}, Set.finite_singleton _, fun z' o γ m b => hy ?_⟩
    rw [← o, b.1]
    exact X.c.injective ((c_res_eq_apply_c γ y).trans (mem_Fx_iff_forall_apply_eq.1 m _ rfl))
theorem near_one_exists_acting_element (fg : M.FG) (n1 : IsClosed (N : Set (E × padicAbsGaloisGroup p))) (n3 : IsOpen (Prod.snd '' (N : Set (E × padicAbsGaloisGroup p)))) (n4 : ∀ z, z ∈ N ∧ z.2 = 1 ↔ ∃ d, z = (J d, 1)) (n5 : ∀ z d, J (κ z d) = z.1.1 * J d * z.1.1⁻¹)
    (Jc : Continuous J) (Ji : Function.Injective J) (zc : ∀ d : D, (∀ x, d * x = x * d) → d = 1) (hc : Continuous h) (hs : Function.Surjective h)
    (act : ∀ (s : X.Ω ≃ₐ[M] X.Ω) (σ : Qb p ≃ₐ[k] Qb p) (z : N), (∀ y, algebraMap (Qb p) X.Ω (σ y) = s (algebraMap (Qb p) X.Ω y)) → ⇑σ = z.1.2 → ∃ q, ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → h v = q * κ z (h u) * q⁻¹)
    {U : Set E} (hU : U ∈ 𝓝 1) : HyperbolicCurves.HoldsNearIdentity₃ X fun γ => ∃ z : N, z.1.1 ∈ U ∧ brB κ h z γ := by
  obtain ⟨S₁, h₁⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (n3.mem_nhds ⟨1, N.one_mem, rfl⟩)
  obtain ⟨TA, fA, a⟩ := near_one_and (galois_near_one_exists_restrictScalars_eq fg) (Q := fun γ => X.res γ ∈ Prod.snd '' (N : Set (E × padicAbsGaloisGroup p))) ⟨X.c '' S₁, S₁.finite_toSet.image _, fun γ m =>
    h₁ (X.res γ) fun x o => X.c.injective ((c_res_eq_apply_c γ x).trans (mem_Fx_iff_forall_apply_eq.1 m _ ⟨x, o, rfl⟩))⟩
  obtain ⟨TB, fB, b⟩ := exists_finite_not_acts_away_from_one (κ := κ) (h := h) n1 n4 n5 Jc Ji zc hc hs hU
  refine ⟨TA ∪ TB, fA.union fB, fun γ m => ?_⟩
  obtain ⟨⟨s, σ, e, r, c⟩, ⟨z₀, m₀, w⟩⟩ := a γ (Fx_le_Fx_of_subset Set.subset_union_left m)
  obtain ⟨q, hq⟩ := act s σ ⟨z₀, m₀⟩ c (r.trans (congrArg DFunLike.coe w.symm))
  let zq : N := ⟨(J q, 1), ((n4 _).2 ⟨q, rfl⟩).1⟩
  have kq : ∀ d, κ zq d = q * d * q⁻¹ := fun d => Ji (by rw [n5, map_mul, map_mul, map_inv])
  have B : brB κ h (zq * ⟨z₀, m₀⟩) γ := ⟨by show (1 : padicAbsGaloisGroup p) * z₀.2 = _; rw [one_mul, w], s, e, fun u v o => by rw [map_mul, MulAut.mul_apply, kq]; exact hq u v o⟩
  exact ⟨_, by_contra fun o => b _ (fun i => o (interior_subset i)) γ (Fx_le_Fx_of_subset Set.subset_union_right m) B, B⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
