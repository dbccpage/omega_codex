import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CurvesOverTowers ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
theorem eq_one_of_central_of_noncommutative_embedding {g n : ℕ} {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] (S : CuspidalExtension.ProPSurfaceGroup p g n P) (hy : 2 < 2 * g + n) (i : D →* P) (ii : Injective i) (na : ∃ x y : D, x * y ≠ y * x) (d : D)
    (c : ∀ x, d * x = x * d) : d = 1 := by_contra fun d1 => by
  obtain ⟨x, -, a, -⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p g n P S (i d) hy (mt (map_eq_one_iff i ii).1 d1)
  have : ∀ y, ∃ t, i y = x t := fun y => (a _).1 (Commute.map (show y * d = d * y from (c y).symm) i)
  obtain ⟨y, z, u⟩ := na
  obtain ⟨s, hs⟩ := this y
  obtain ⟨t, ht⟩ := this z
  exact u (ii (by rw [map_mul, map_mul, hs, ht, ← map_mul, ← map_mul, mul_comm]))
theorem open_subgroup_not_commutative {k κ Q : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Field κ] [Algebra k κ] [Group Q] [TopologicalSpace Q] {𝓘 : Set (Set Q)} {R : (κ ≃ₐ[k] κ) → (Q → Q) → Prop} (w : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} 𝓘 R)
    {U : Subgroup Q} (o : IsOpen (U : Set Q)) : ∃ x ∈ U, ∃ y ∈ U, x * y ≠ y * x := by
  obtain ⟨Ω, _, _, _, M, C, θ, h, ⟨v, c, su, ke, n, -⟩, -⟩ := w
  have := v.2.2.2.1
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  rw [klE] at n ke
  obtain ⟨x, hx, y, hy, u⟩ := klG v.1 v.2.1 v.2.2.2.2 ⟨k, inferInstance, inferInstance, intermediateField_fg_of_finiteDimensional ⊤, ⟨RingHom.id k⟩⟩ n (U := U.comap h) (o.preimage c)
  exact ⟨h x, hx, h y, hy, fun e => u (ke.le (MonoidHom.mem_ker.2 (by
    simp only [map_mul, map_inv]
    rw [e]
    group)))⟩
theorem isLocalCurveAction_open_covering {g n : ℕ} {K Ω P E D D' : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group D] [TopologicalSpace D] [Pf D] [Group D'] [TopologicalSpace D']
    (X : Mx (cy p K Ω) g n P E) (hy : 2 < 2 * g + n) (i : D →* P) (f : D' →* D) (𝓙 : Set (Set D)) (ι : Ω →+* PadicAlgCl p) (ic : Continuous i) (ii : Injective i) (fo : IsOpenEmbedding f) (na : ∃ x y : D', x * y ≠ y * x)
    (lc : IsLocalCurveAction X ι 𝓙 i) : IsLocalCurveAction X ι ((f ⁻¹' ·) '' 𝓙) (i ∘ f) := by
  obtain ⟨N, κ, n1, n2, n3, n4, n5, k, fd, fc⟩ := lc
  have : IsGalois ℚ_[p] (PadicAlgCl p) := {}
  have : CompactSpace (padicAbsGaloisGroup p) := inferInstanceAs (CompactSpace (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
  have : CompactSpace N := isCompact_iff_compactSpace.1 n1.isCompact
  let j : D →* N := ((X.j.toMonoidHom.comp i).prod 1).codRestrict N fun d => ((n4 _).2 ⟨d, rfl⟩).1
  have jc : Continuous j := ((X.j.continuous.comp ic).prodMk continuous_const).subtype_mk _
  have ji : Function.Injective j := fun a b e => ii (X.inj (congrArg (·.1.1) e))
  have kj : ∀ e x, j (κ e x) = e * j x * e⁻¹ := fun e x => Subtype.ext (Prod.ext (n5 e x) (show (1 : padicAbsGaloisGroup p) = e.1.2 * 1 * e.1.2⁻¹ by simp))
  have zc : ∀ d, κ (j d) = 1 → d = 1 := fun d o => eq_one_of_central_of_noncommutative_embedding X.S hy i ii (let ⟨x, y, u⟩ := na; ⟨f x, f y, fun e => u (fo.injective (by rw [map_mul, map_mul, e]))⟩) d fun y => ji (by
    have := kj (j d) y
    rw [o, MulAut.one_apply, eq_mul_inv_iff_mul_eq] at this
    rw [map_mul, map_mul, this])
  have kc : IsClosed (κ.ker : Set N) := by
    rw [show (κ.ker : Set N) = ⋂ x, {e | j x = e * j x * e⁻¹} from Set.ext fun e => ⟨fun o => Set.mem_iInter.2 fun x => (congrArg (fun a : MulAut D => j (a x)) o).symm.trans (kj e x),
      fun o => MulEquiv.ext fun x => ji ((kj e x).trans (Set.mem_iInter.1 o x).symm)⟩]
    exact isClosed_iInter fun x => isClosed_eq continuous_const (by fun_prop)
  obtain ⟨R, r1, r2⟩ := co_sep (H := f.range.map j ⊔ κ.ker) (by rw [Subgroup.mul_normal]; exact ((f.range.isClosed_of_isOpen fo.isOpen_range).isCompact.image jc).mul kc.isCompact)
    (fo.isOpen_range.isClosed_compl.isCompact.image jc).isClosed.isOpen_compl (by
      rw [Subgroup.mul_normal]
      rintro _ ⟨_, ⟨b, m, rfl⟩, c, o, rfl⟩ ⟨d, u, e⟩
      obtain rfl : b = d := inv_mul_eq_one.1 (zc _ (by rw [map_mul, map_inv, e, inv_mul_cancel_left]; exact o))
      exact u m)
  have jR : ∀ d, j d ∈ R ↔ d ∈ f.range := fun d => ⟨fun m => by_contra fun u => r2 m ⟨d, u, rfl⟩, fun m => r1 (Subgroup.mem_sup_left ⟨d, m, rfl⟩)⟩
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (n3.mem_nhds ⟨1, N.one_mem, rfl⟩)
  obtain ⟨k₁, f₁, Ω', _, _, _, M, C, θ, h, c1, c2⟩ := co_cm (k := k) jc ji kj (fun e => e.1.2) S (fun σ o => let ⟨e, m, w⟩ := hS (σ.restrictScalars ℚ_[p]) o; ⟨⟨e, m⟩, (congrArg DFunLike.coe w).symm⟩) fc fo na R (le_sup_right.trans r1) jR
  let ν : R.toSubgroup.map N.subtype →* N := Subgroup.inclusion (Subgroup.map_subtype_le _)
  have νR : ∀ z, ν z ∈ R := fun z => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 z.2
  choose c hc using fun z d => (jR (κ (ν z) (f d))).1 (by rw [kj]; exact mul_mem (mul_mem (νR z) ((jR _).2 ⟨d, rfl⟩)) (inv_mem (νR z)))
  let κ' : R.toSubgroup.map N.subtype →* MulAut D' := .mk' (fun z => ⟨⟨c z, c z⁻¹, fun d => fo.injective (by simp [hc]), fun d => fo.injective (by simp [hc])⟩, fun _ _ => fo.injective (by simp [hc])⟩)
    fun y z => MulEquiv.ext fun d => fo.injective (show f (c _ d) = f (c y (c z d)) by simp [hc])
  refine ⟨_, κ', (R.isClosed.isCompact.image continuous_subtype_val).isClosed, fun z m => n2 (Subgroup.map_subtype_le _ m), ?_, fun z => ⟨fun ⟨m, o⟩ => ?_, ?_⟩, fun z d => (congrArg (fun d => X.j (i d)) (hc z d)).trans (n5 _ _),
    k₁.restrictScalars ℚ_[p], show Module.Finite ℚ_[p] k₁ from .trans k k₁, Ω', _, _, ‹_›, M, C, θ, h, c1, fun s σ a o ⟨e, _, u, v⟩ => c2 s σ a o ⟨ν e, νR e, u, v ▸ hc e⟩⟩
  · have := MarkedSurfaceGroups.isOpen_image_inter_of_isOpen_map (f := (MonoidHom.snd _ _).comp N.subtype) (continuous_snd.comp continuous_subtype_val) (A := ⊤) isClosed_univ (by rw [← Subgroup.map_map, ← MonoidHom.range_eq_map, Subgroup.range_subtype]; exact n3) R.isOpen
    rw [Subgroup.coe_top, Set.univ_inter, MonoidHom.coe_comp, Set.image_comp] at this
    exact this
  · obtain ⟨d, rfl⟩ := (n4 z).1 ⟨Subgroup.map_subtype_le _ m, o⟩
    obtain ⟨d, rfl⟩ := (jR d).1 (νR ⟨_, m⟩)
    exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨⟨j (f d), (jR _).2 ⟨d, rfl⟩, rfl⟩, rfl⟩
theorem exists_curve_of_local_action {k E D : Type} [Field k] [Algebra ℚ_[p] k] [Algebra k (Qb p)] [IsScalarTower ℚ_[p] k (Qb p)] [FiniteDimensional ℚ_[p] k] [Group E] [TopologicalSpace E] [Pf E] [Group D] [TopologicalSpace D] [Pf D]
    {N : Subgroup (E × padicAbsGaloisGroup p)} {κ : N →* MulAut D} {J : D →* E} {𝓙 : Set (Set D)} (n1 : IsClosed (N : Set (E × padicAbsGaloisGroup p))) (n3 : IsOpen (Prod.snd '' (N : Set (E × padicAbsGaloisGroup p))))
    (n4 : ∀ z, z ∈ N ∧ z.2 = 1 ↔ ∃ d, z = (J d, 1)) (n5 : ∀ z d, J (κ z d) = z.1.1 * J d * z.1.1⁻¹) (Jc : Continuous J) (Ji : Injective J) (zc : ∀ d : D, (∀ x, d * x = x * d) → d = 1)
    (cm : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} 𝓙 fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e ∈ (Set.univ : Set N), ⇑σ = e.1.2 ∧ c = κ e) :
    ∃ (F : ClosedCurveField p) (W : CurveWithCusps F) (h : F.Au → D), W.IsHyperbolic₂ ∧ (∀ s ∈ W.J, (h s = 1 ↔ s ∈ CurvesOverTowers.K.ProPQuotientKernel₂ W) ∧ ∀ t ∈ W.J, h (s * t) = h s * h t) ∧ (∀ d, ∃ s ∈ W.J, h s = d) ∧
      (∀ U : Subgroup D, IsOpen (U : Set D) → ∃ H, W.IsCoveringGroup H ∧ ∀ s, s ∈ H ↔ s ∈ W.J ∧ h s ∈ U) ∧ (∀ y, y ∈ ⋃₀ 𝓙 ↔ ∃ V : F.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V ∧ ∃ s ∈ W.J, s • V = V ∧ h s = y) ∧
      (∀ V : F.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ W.C → ∀ s ∈ W.J, s • V = V → h s = 1) ∧ ∀ U ∈ 𝓝 (1 : E), HyperbolicCurves.HoldsNearIdentity₃ F fun γ => ∃ z : N, z.1.1 ∈ U ∧ z.1.2 = F.res γ ∧ W.NormalisesGroupAndCusps γ ∧ ∀ s ∈ W.J, h (γ * s * γ⁻¹) = κ z (h s) := by
  obtain ⟨Ω, _, _, _, M, C, θ, h₀, mc, act⟩ := cm
  let _ : Algebra (Qb p) Ω := θ.toRingHom.toAlgebra
  let _ : Algebra ℚ_[p] Ω := ((algebraMap k Ω).comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (Qb p) Ω := .of_algebraMap_eq fun x => (θ.commutes x).symm
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun x => by
    show algebraMap k Ω (algebraMap ℚ_[p] k x) = θ (algebraMap ℚ_[p] (Qb p) x)
    rw [IsScalarTower.algebraMap_apply ℚ_[p] k (Qb p), θ.commutes]
  have := mc.1.2.2.2.1
  have : Algebra.IsAlgebraic k (Qb p) := .tower_top (K := ℚ_[p]) k
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by
    have := trdeg_add_eq k (Qb p) (A := Ω)
    rwa [trdeg_eq_zero (A := Qb p), zero_add, ← klT (L := M), mc.1.2.1] at this
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let F : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨W, jr, -, hy, kp, op, nm, ur⟩ := exists_curve_of_marked_group (X := F) mc
  let h : F.Au → D := fun s => h₀ (Function.invFun (restrictScalarsToAutOnGe (X := F) M) s)
  have hh : ∀ u, h (restrictScalarsToAutOnGe (X := F) M u) = h₀ u := fun u => congrArg h₀ (Function.leftInverse_invFun (restrictScalarsToAutOnGe_injective (X := F) M) u)
  refine ⟨F, W, h, hy, fun s m => ?_, fun d => let ⟨u, e⟩ := mc.2.2.1 d; ⟨_, jr.le ⟨u, rfl⟩, (hh u).trans e⟩, fun U o => ⟨_, op U o, fun s => ⟨?_, fun ⟨a, b⟩ => ?_⟩⟩, fun y => ?_, fun V v c s m e => ?_, fun U hU => ?_⟩
  · obtain ⟨u, rfl⟩ := jr.ge m
    refine ⟨by rw [hh]; exact kp u, fun t n => ?_⟩
    obtain ⟨v, rfl⟩ := jr.ge n
    rw [← map_mul, hh, hh, hh, map_mul]
  · rintro ⟨u, a, rfl⟩
    exact ⟨jr.le ⟨u, rfl⟩, (hh u).symm ▸ a⟩
  · obtain ⟨u, rfl⟩ := jr.ge a
    exact ⟨u, (show h₀ u ∈ U from (hh u) ▸ b), rfl⟩
  · rw [mc.2.2.2.2.2]
    constructor
    · rintro ⟨_, ⟨V, v, rfl⟩, u, a, rfl⟩
      exact ⟨V, (Pl_iff_Pl_padic (X := F)).1 v, _, jr.le ⟨u, rfl⟩, (inertia_iff_restrictScalarsToAutOnGe_smul_eq (X := F) ((Pl_iff_Pl_padic (X := F)).1 v) u).1 a, hh u⟩
    · rintro ⟨V, v, s, m, e, rfl⟩
      obtain ⟨u, rfl⟩ := jr.ge m
      exact ⟨_, ⟨V, (Pl_iff_Pl_padic (X := F)).2 v, rfl⟩, u, (inertia_iff_restrictScalarsToAutOnGe_smul_eq (X := F) v u).2 e, (hh u).symm⟩
  · obtain ⟨u, rfl⟩ := jr.ge m
    rw [hh]
    exact ur V v c u e
  · obtain ⟨T, f, a⟩ := near_one_exists_acting_element (X := F) mc.1.1 n1 n3 n4 n5 Jc Ji zc mc.2.1 mc.2.2.1 (fun s σ z c e => act s σ (κ z) c ⟨z, trivial, e, rfl⟩) hU
    refine ⟨T, f, fun γ m => ?_⟩
    obtain ⟨z, u, e, s, rfl, b⟩ := a γ m
    refine ⟨z, u, e, nm s, fun t n => ?_⟩
    obtain ⟨w, rfl⟩ := jr.ge n
    have := Ge_normal₃ M
    rw [show restrictScalarsToAut (X := F) M s * restrictScalarsToAutOnGe (X := F) M w * (restrictScalarsToAut (X := F) M s)⁻¹ = restrictScalarsToAutOnGe (X := F) M (MulAut.conjNormal s w) from by rw [← map_inv]; rfl, hh, hh]
    exact b w _ rfl
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
