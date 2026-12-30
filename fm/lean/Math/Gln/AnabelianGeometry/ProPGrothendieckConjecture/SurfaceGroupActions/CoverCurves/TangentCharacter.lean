import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.InertiaGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise IntermediateField
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {V : X.ValuationRings}
theorem exists_generator_tangent_character (ka : EmbeddedFunctionFieldPlaces) (M : CoordinatisedFunctionField (Qb p)) (e : M.F →ₐ[Qb p] X.Ω) (v : IsPlaceTrivialOnConstants ℚ_[p] V) {u : X.Ω} (hu : IsUniformiserIn X (Set.range e) V u) (ε : ℕ → Qb p) (e1 : ∀ m, m ≠ 0 → IsPrimitiveRoot (ε m) m)
    (e2 : ∀ m n, m * n ≠ 0 → ε (m * n) ^ n = ε m) : (∀ σ ∈ X.PointwiseFixingSubgroup (Set.range e) ⊓ MulAction.stabilizer _ V, ∀ z, V.valuation (σ z) = V.valuation z) ∧ ∃ ν ∈ X.PointwiseFixingSubgroup (Set.range e) ⊓ MulAction.stabilizer _ V,
      (∀ S : Set X.Ω, S.Finite → (∃ n, n ≠ 0 ∧ ν ^ n ∈ X.PointwiseFixingSubgroup S) ∧ ∀ σ ∈ X.PointwiseFixingSubgroup (Set.range e) ⊓ MulAction.stabilizer _ V, ∃ j : ℤ, σ⁻¹ * ν ^ j ∈ X.PointwiseFixingSubgroup S) ∧
      ∀ s m, V.valuation s ^ m = V.valuation u → X.ev V (ν s / s) = ε m := by
  obtain ⟨k1, -, -, ⟨D, hD⟩, -, -, k2⟩ := ka p X M e
  obtain ⟨P, o, -⟩ := k1 V v
  obtain ⟨w, rfl⟩ := hu.1
  have hw := ((k2 V P v o).2.2.2.2 w).1.2 hu
  let _ : Algebra M.F X.Ω := (e : M.F →+* X.Ω).toAlgebra
  have : IsScalarTower (Qb p) M.F X.Ω := .of_algebraMap_eq fun a => (e.commutes a).symm
  have : CharZero M.F := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have alg : Algebra.IsAlgebraic M.F X.Ω := by
    have h1 := trdeg_add_eq (Qb p) M.F (A := X.Ω)
    rw [X.dim] at h1
    have : Algebra.Transcendental (Qb p) M.F := ⟨⟨M.x, fun h => by
      obtain ⟨a, ha⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (h.algHom e)
      rw [← ha, c_eq_algebraMap₂, D.map_algebraMap] at hD
      exact zero_ne_one hD⟩⟩
    have h2 : 0 < Algebra.trdeg (Qb p) M.F := trdeg_pos _ _
    rw [← trdeg_eq_zero_iff]
    by_contra h3
    have h4 := add_le_add (Cardinal.one_le_iff_ne_zero.2 h2.ne') (Cardinal.one_le_iff_ne_zero.2 h3)
    rw [h1] at h4
    norm_num at h4
  have gal := isGalois_of_isAlgClosed_charZero M.F X.Ω
  let R : (X.Ω ≃ₐ[M.F] X.Ω) →* X.Au := MonoidHom.mk' (fun g => (g.restrictScalars (Qb p)).restrictScalars ℚ_[p]) fun _ _ => rfl
  have up : ∀ σ ∈ X.PointwiseFixingSubgroup (Set.range e), ∃ g, R g = σ := fun σ h => ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun z => mem_Fx_iff_forall_apply_eq.1 h _ ⟨z, rfl⟩, rfl⟩
  obtain ⟨ν, n1, n2⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.stab (k := Qb p) (F := M.F) X.Ω {m | m ≠ 0} ε V P w (fun E _ _ d hd => ne_zero_of_dvd_ne_zero Module.finrank_pos.ne' hd) e1 (fun m n _ h => e2 m n h)
    (SetLike.ext fun f => (o f).symm) hw
  refine ⟨fun σ h => ?_, R ν, ⟨mem_Fx_iff_forall_apply_eq.2 (Set.forall_mem_range.2 ν.commutes), smul_valuationSubring_eq_iff₂.2 fun f => ((n1 ν).1 (subset_closure (Subgroup.mem_zpowers ν)) f).symm⟩, fun S hS => ?_, fun s m h => ev_eq_of_valuation_sub_c_lt_one v (n2 s m h)⟩
  · obtain ⟨g, rfl⟩ := up σ h.1
    exact FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V g (smul_valuationSubring_eq_iff₂.1 h.2)
  have := hS.to_subtype
  have : FiniteDimensional M.F (IntermediateField.adjoin M.F S) := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have op := (IntermediateField.adjoin M.F S).fixingSubgroup_isOpen
  have dn : ∀ g ∈ (IntermediateField.adjoin M.F S).fixingSubgroup, R g ∈ X.PointwiseFixingSubgroup S := fun g h => mem_Fx_iff_forall_apply_eq.2 ((mem_fixingSubgroup_adjoin_iff S g).1 h)
  refine ⟨?_, fun σ h => ?_⟩
  · have := Subgroup.quotient_finite_of_isOpen _ op
    obtain ⟨n, a, -, b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := (IntermediateField.adjoin M.F S).fixingSubgroup)) ν
    exact ⟨n, a.ne', map_pow R ν n ▸ dn _ b⟩
  · obtain ⟨g, rfl⟩ := up σ h.1
    obtain ⟨_, a, j, rfl⟩ := mem_closure_iff.1 ((n1 g).2 fun z => (smul_valuationSubring_eq_iff₂.1 h.2 z).symm) _ (op.preimage (continuous_const_mul g⁻¹)) (by simp [one_mem])
    exact ⟨j, by rw [← map_inv, ← map_zpow, ← map_mul]; exact dn _ a⟩
theorem exists_tangent_character (v : IsPlaceTrivialOnConstants ℚ_[p] V) (A : Subgroup X.Au) (h : ∀ σ ∈ A, σ • V = V ∧ (∀ a, σ (X.c a) = X.c a) ∧ ∀ z, V.valuation (σ z) = V.valuation z) {r : X.Ω} (hr : r ≠ 0) :
    ∃ χ : A →* (Qb p)ˣ, ∀ σ, (χ σ : Qb p) = X.ev V (σ.1 r / r) := by
  have m : ∀ σ ∈ A, σ r / r ∈ V := fun σ a => (V.valuation_le_one_iff _).1 (by rw [map_div₀, (h σ a).2.2, div_self (by simpa using hr)])
  refine ⟨MonoidHom.toHomUnits ⟨⟨fun σ => X.ev V (σ.1 r / r), by simpa [hr] using placeValue_one v⟩, fun σ τ => ?_⟩, fun _ => rfl⟩
  have a := ev_smul_apply_of_fixes_c v (h σ σ.2).2.1 (m τ τ.2)
  have b : σ.1 (τ.1 r / r) ∈ σ.1 • V := apply_mem_smul_valuationSubring_iff.2 (m τ τ.2)
  rw [(h σ σ.2).1] at a b
  show X.ev V (σ.1 (τ.1 r) / r) = X.ev V _ * X.ev V _
  rw [← a, ← place_ev_mul v (m σ σ.2) b, map_div₀, mul_comm, div_mul_div_cancel₀ (by simpa using hr)]
theorem ramificationIndexEqStabilizerIndex_of_places (ka : EmbeddedFunctionFieldPlaces) : RamificationIndexEqStabilizerIndex := by
  intro p _ X N e M V u w hx hM v hu hw
  have hc : ∀ c : RatFunc (Qb p), e (algebraMap _ _ c) ∈ M := fun c => by
    have : (Qb p)⟮RatFunc.X⟯ ≤ M.comap (e.comp (IsScalarTower.toAlgHom _ (RatFunc (Qb p)) N.F)) := IntermediateField.adjoin_simple_le_iff.2 hx
    rw [RatFunc.adjoin_X] at this
    exact this (trivial : c ∈ ⊤)
  let K : IntermediateField (RatFunc (Qb p)) N.F := (M.comap e).toSubfield.toIntermediateField hc
  let M' : CoordinatisedFunctionField (Qb p) := ⟨K⟩
  let e' : M'.F →ₐ[Qb p] X.Ω := e.comp (K.val.restrictScalars _)
  have rg : Set.range e' = M := Set.ext fun z => ⟨fun ⟨y, a⟩ => a ▸ y.2, fun a => (hM a).elim fun y b => ⟨⟨y, show e y ∈ M from b ▸ a⟩, b⟩⟩
  obtain ⟨ε, e1, e2⟩ := exists_compatible_primitiveRoots₂ (Qb p)
  obtain ⟨hv, ν, m, g1, g2⟩ := exists_generator_tangent_character ka M' e' v (rg ▸ hu) ε e1 e2
  obtain ⟨-, ν', m', -, g3⟩ := exists_generator_tangent_character ka N e v hw ε e1 e2
  rw [rg] at hv m g1
  obtain ⟨k1, -, -, -, -, -, k2⟩ := ka p X N e
  obtain ⟨P, o, -⟩ := k1 V v
  obtain ⟨w, rfl⟩ := hw.1
  obtain ⟨u, rfl⟩ := hM hu.1
  have uw := ((k2 V P v o).2.2.2.2 w).1.2 hw
  obtain ⟨w0, od⟩ := ((k2 V P v o).2.2.2.2 w).2 uw
  have u0 : u ≠ 0 := by
    obtain ⟨k1, -, -, -, -, -, k2⟩ := ka p X M' e'
    obtain ⟨P, o, -⟩ := k1 V v
    exact fun a => (((k2 V P v o).2.2.2.2 ⟨u, hu.1⟩).1.2 (by rw [rg]; exact hu)).1 (Subtype.ext a)
  obtain ⟨n, n0, hn⟩ : ∃ n : ℕ, n ≠ 0 ∧ V.valuation (e w) ^ n = V.valuation (e u) := by
    have a := od u u0
    have b : 0 < ord P u := (zpow_lt_one_iff_right_of_lt_one₀ (zero_lt_iff.2 w0) hw.2.1).1 (a ▸ hu.2.1)
    exact ⟨(ord P u).toNat, by omega, by rw [a, ← zpow_natCast, Int.toNat_of_nonneg b.le]⟩
  let b := Module.finBasis (RatFunc (Qb p)) N.F
  have hT : ∀ s ∈ X.PointwiseFixingSubgroup M, s ∈ X.PointwiseFixingSubgroup (Set.range (e ∘ b)) → s ∈ X.PointwiseFixingSubgroup (Set.range e) := fun s a c => mem_Fx_iff_forall_apply_eq.2 (Set.forall_mem_range.2 fun z => by
    rw [← b.sum_repr z, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, map_mul, mem_Fx_iff_forall_apply_eq.1 a _ (hc _), mem_Fx_iff_forall_apply_eq.1 c (e (b i)) ⟨i, rfl⟩])
  set A := X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ V
  have hA := fun r => exists_tangent_character v A (fun σ a => ⟨a.2, fun c => mem_Fx_iff_forall_apply_eq.1 a.1 _ (M.algebraMap_mem c), hv σ a⟩) (r := r)
  have one : ∀ r (χ : A →* (Qb p)ˣ), r ≠ 0 → (∀ σ, (χ σ : Qb p) = X.ev V (σ.1 r / r)) → ∀ σ : A, σ.1 r = r → χ σ = 1 := fun r χ a c σ d => Units.ext (by rw [c, d, div_self a, placeValue_one v]; rfl)
  have ew : e w ≠ 0 := by simpa using w0
  obtain ⟨χ, hχ⟩ := hA _ ew
  have pr : IsPrimitiveRoot (χ ⟨ν, m⟩) n := IsPrimitiveRoot.coe_units_iff.1 (by rw [hχ, g2 _ _ hn]; exact e1 n n0)
  have gn : ∀ σ : A, ∃ j : ℤ, σ.1⁻¹ * ν ^ j ∈ X.PointwiseFixingSubgroup (Set.range e) ∧ χ σ = χ ⟨ν, m⟩ ^ j := fun σ => by
    obtain ⟨j, a⟩ := (g1 _ (Set.finite_range (e ∘ b))).2 σ σ.2
    have c := hT _ (σ⁻¹ * ⟨ν, m⟩ ^ j).2.1 a
    exact ⟨j, c, by rw [← inv_mul_eq_one, ← map_inv, ← map_zpow, ← map_mul]; exact one _ χ ew hχ _ (mem_Fx_iff_forall_apply_eq.1 c _ ⟨w, rfl⟩)⟩
  have nu : ν ^ (n : ℤ) ∈ X.PointwiseFixingSubgroup (Set.range e) := by
    obtain ⟨d, d0, hd⟩ := (g1 _ (Set.finite_range (e ∘ b))).1
    replace hd := hT _ (pow_mem m.1 d) hd
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e w) (Nat.pos_of_ne_zero d0)
    have r0 : r ≠ 0 := fun a => ew (by rw [← hr, a, zero_pow d0])
    obtain ⟨ψ, hψ⟩ := hA _ r0
    have mA : ν' ∈ A := ⟨Fx_le_Fx_of_subset hM m'.1, m'.2⟩
    obtain ⟨j, a⟩ := (g1 _ ((Set.finite_range (e ∘ b)).insert r)).2 ν' mA
    have c := hT _ (Subgroup.mem_inf.1 (mul_mem (inv_mem mA) (zpow_mem m j))).1 (Fx_le_Fx_of_subset (Set.subset_insert r _) a)
    have f := one _ ψ r0 hψ ((⟨ν', mA⟩ : A)⁻¹ * (⟨ν, m⟩ : A) ^ j) (by rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]; exact mem_Fx_iff_forall_apply_eq.1 a r (.inl rfl))
    have q1 : (ψ ⟨ν, m⟩ : Qb p) = ε (d * n) := by rw [hψ]; exact g2 _ _ (by rw [pow_mul, ← map_pow _ r, hr, hn])
    have q2 : ψ ⟨ν', mA⟩ = ψ ⟨ν, m⟩ ^ (n : ℤ) := Units.ext (by rw [zpow_natCast, Units.val_pow_eq_pow_val, q1, e2 _ _ (mul_ne_zero d0 n0), hψ]; exact g3 _ _ (by rw [← map_pow, hr]))
    rw [map_mul, map_inv, map_zpow, q2, ← zpow_neg, ← zpow_add, (IsPrimitiveRoot.coe_units_iff.1 (q1 ▸ e1 _ (mul_ne_zero d0 n0))).zpow_eq_one_iff_dvd] at f
    obtain ⟨l, hl⟩ := f
    have : ν ^ (n : ℤ) = ν' * (ν'⁻¹ * ν ^ j) * (ν ^ d) ^ (-(n * l)) := by
      rw [mul_inv_cancel_left, ← zpow_natCast ν d, ← zpow_mul, ← zpow_add]; congr 1; push_cast at hl; linear_combination -hl
    exact this ▸ mul_mem (mul_mem (Subgroup.mem_inf.1 m').1 c) (zpow_mem hd _)
  have ke : (X.PointwiseFixingSubgroup (Set.range e)).subgroupOf A = χ.ker := Subgroup.ext fun σ => ⟨fun a => one _ χ ew hχ _ (mem_Fx_iff_forall_apply_eq.1 a _ ⟨w, rfl⟩), fun a => by
    obtain ⟨j, c, d⟩ := gn σ
    obtain ⟨l, rfl⟩ := (pr.zpow_eq_one_iff_dvd j).1 (d.symm.trans a)
    rw [zpow_mul] at c
    exact inv_mem_iff.1 ((mul_mem_cancel_right (zpow_mem nu l)).1 c)⟩
  have rn : χ.range = Subgroup.zpowers (χ ⟨ν, m⟩) := le_antisymm (by rintro _ ⟨σ, rfl⟩; exact (gn σ).imp fun _ a => a.2.symm) (Subgroup.zpowers_le.2 ⟨_, rfl⟩)
  rw [Subgroup.relIndex, ke, Subgroup.index_ker, rn, Nat.card_zpowers, ← pr.eq_orderOf]
  exact ⟨n0, hn.symm⟩
end ProPGrothendieck.NodalCurveReduction
