import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.ClassesWithoutForms.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.ClassesWithoutForms.WeightZeroSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CharacterAndRepresentation

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {k : ℕ} (β : Module.Basis (Fin k) ℤ_[p] (baM A))
theorem class_eq_sum_repr_mul_basis (x : baM A) (s : X.Au) : zC p (x.1 s) = ∑ m, zC p (β.repr x m) * zC p ((β m).1 s) := by
  conv_lhs => rw [← β.sum_repr x]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
theorem eq_of_sum_mul_basis_class_eq {u v : Fin k → ℂ_[p]} (h : ∀ s ∈ A.J, ∑ m, u m * zC p ((β m).1 s) = ∑ m, v m * zC p ((β m).1 s)) : u = v := funext fun m => sub_eq_zero.1 <|
  Fintype.linearIndependent_iff.1 (linearIndependent_zC_of_padicInt (β.linearIndependent.map' _ (Submodule.ker_subtype _))) (fun m => u m - v m) (funext fun s => by
    rw [Finset.sum_apply]
    show ∑ m, (u m - v m) * zC p ((β m).1 s) = 0
    by_cases j : s ∈ A.J
    · simp only [sub_mul, Finset.sum_sub_distrib, h s j, sub_self]
    · simp only [(β _).2.2.1 s j, map_zero, mul_zero, Finset.sum_const_zero]) m
theorem exists_continuous_inertia_matrix_on_classes (hp : p ≠ 2) {t V ρ b} (sh : A.IsDiscSheet₂ t V ρ b) : ∃ (G : Subgroup X.Au) (le : G ≤ classModuleNormalizer A) (τ : (G.map X.res).subgroupOf (padicInertiaSubgroup p) →* Matrix (Fin k) (Fin k) ℚ_[p]), HyperbolicCurves.HoldsNearIdentity₃ X (· ∈ G) ∧
    (∀ R, HyperbolicCurves.HoldsNearIdentity₃ X R → ∀ᶠ σ in 𝓝 1, ∃ g ∈ G, X.res g = σ ∧ R g) ∧ Continuous τ ∧ ∀ g (m : g ∈ G) s, X.res g = s.1.1 → ∀ i j, τ s i j = (β.repr (baR A ⟨g, le m⟩ (β j)) i : ℤ_[p]) := by
  obtain ⟨S, fS, jS, -⟩ := A.lv
  obtain ⟨G, le, nG, jG⟩ : ∃ G ≤ classModuleNormalizer A, HyperbolicCurves.HoldsNearIdentity₃ X (· ∈ G) ∧ ∀ g ∈ G, X.res g = 1 → g ∈ A.J := ⟨classModuleNormalizer A ⊓ X.PointwiseFixingSubgroup S, inf_le_left, nearOne_and (Nr_Nm hp A) ⟨S, fS, fun _ => id⟩,
    fun g m o => jS.ge (mem_Fx_iff_forall_apply_eq.2 fun x y => y.elim (mem_Fx_iff_forall_apply_eq.1 m.2 x) (mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 o) x))⟩
  have nr : ∀ R, HyperbolicCurves.HoldsNearIdentity₃ X R → ∀ᶠ σ in 𝓝 1, ∃ g ∈ G, X.res g = σ ∧ R g := fun R n => by
    obtain ⟨T, f, a⟩ := nearOne_and nG n
    obtain ⟨U, u⟩ := exists_openSubgroup_res_lift_stabilizer sh.2.2.2.1.2.1.1.1 f
    filter_upwards [U.mem_nhds_one] with σ m
    obtain ⟨g, x, -, z⟩ := u σ m
    exact ⟨g, (a g x).1, z, (a g x).2⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : classModuleNormalizer A →* GL (Fin k) ℤ_[p], ∀ g i j, (φ g).1 i j = β.repr (baR A g (β j)) i :=
    ⟨((LinearMap.toMatrixAlgEquiv β).toMulEquiv.toMonoidHom.comp (baR A)).toHomUnits, fun g i j => LinearMap.toMatrixAlgEquiv_apply β _ i j⟩
  have o1 : ∀ i j, (1 : Matrix (Fin k) (Fin k) ℤ_[p]) i j = β.repr (β j) i := fun i j => by simpa using hφ 1 i j
  obtain ⟨π, hπ⟩ := exists_monoidHom_map_factor_of_ker_le X.res G (φ.comp (Subgroup.inclusion le)) fun g o => Units.ext (Matrix.ext fun i j => (hφ _ i j).trans (by
    rw [(classModule_action_eq_one_iff _).2 fun e => conjAction_eq_self_of_mem_classModule (jG g g.2 o)]; exact (o1 i j).symm))
  replace hπ : ∀ g (m : g ∈ G) σ, X.res g = σ.1 → π σ = φ ⟨g, le m⟩ := hπ
  have ct : Continuous fun σ => (π σ).1 := continuous_of_continuousAt_one ((Units.coeHom _).comp π) (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => tendsto_of_eventually_pow_dvd_sub fun m => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (nr _ (Nr_baR_sub_eq_pow_smul l1_holds hp sh (β j) m))] with σ ⟨g, a, x, y⟩
    obtain ⟨y, z⟩ := y (le a)
    rw [map_one, MonoidHom.comp_apply, hπ g a σ x, Units.coeHom_apply, hφ, o1, ← Finsupp.sub_apply, ← map_sub, z, map_smul]
    exact ⟨_, rfl⟩)
  let ι : (G.map X.res).subgroupOf (padicInertiaSubgroup p) →* G.map X.res := ((padicInertiaSubgroup p).subtype.comp (Subgroup.subtype _)).codRestrict _ fun s => s.2
  have ci : Continuous ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨G, le, (PadicInt.Coe.ringHom.mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (π.comp ι), nG, nr,
    continuous_matrix fun i j => continuous_subtype_val.comp ((ct.comp ci).matrix_elem i j), fun g m s e i j => ?_⟩
  rw [← hφ, ← hπ g m (ι s) e]; rfl
theorem inertiaFixesClassesWithoutForm_holds : InertiaFixesClassesWithoutForm := by
  intro p _ X hp A
  obtain ⟨t₀, a₀, -⟩ := exists_transcendental_group_le_fixing_insert A
  obtain ⟨V, v, -⟩ := (((ev_holds₂ p X hp).2 t₀ a₀).2.1 0).1
  obtain ⟨t, ρ, b, sh⟩ := exists_sheet_at_place hp A v
  have := module_finite_classes hp A v
  obtain ⟨k, ⟨β⟩⟩ : ∃ k, Nonempty (Module.Basis (Fin k) ℤ_[p] (baM A)) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨n, f, hf, ze⟩ := class_without_form_mem_span_weight_zero hp sh
  obtain ⟨G, le, τ, nG, nr, ct, hτ⟩ := exists_continuous_inertia_matrix_on_classes β hp sh
  have o : IsOpen (G.map X.res : Set (padicAbsGaloisGroup p)) := Subgroup.isOpen_of_mem_nhds _ ((nr _ nG).mono fun _ ⟨g, a, b, _⟩ => ⟨g, a, b⟩)
  have key : ∀ g (m : g ∈ G) s, X.res g = s.1.1 → ∀ (u : Fin k → ℂ_[p]) y, ∑ i, (bc (τ s) *ᵥ u) i * zC p ((β i).1 y) = ∑ j, u j * zC p ((β j).1 (g⁻¹ * y * g)) := fun g m s e u y => by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (β j).1 (g⁻¹ * y * g) = (baR A ⟨g, le m⟩ (β j)).1 y from rfl, class_eq_sum_repr_mul_basis β (baR A _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bc, map_apply, hτ g m s e, ← mul_assoc, mul_comm (u j)]; rfl
  have co : ∀ i, ∃ u : Fin k → ℂ_[p], ∀ s, f i s = ∑ m, u m * zC p ((β m).1 s) := fun i => by
    obtain ⟨r, ν, w, e⟩ := (hf i).2
    refine ⟨fun m => ∑ j, w j * zC p (β.repr (ν j) m), fun s => ?_⟩
    simp only [Finset.sum_mul]
    rw [e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [class_eq_sum_repr_mul_basis β (ν j), Finset.mul_sum]; simp only [mul_assoc]
  choose u hu using co
  have fx : ∀ i, ∀ᶠ s in 𝓝 1, bc (τ s) *ᵥ (fun m => s.1 • u i m) = u i := fun i => by
    filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).continuousAt.eventually (nr _ (hf i).1)] with s ⟨g, m, e, r⟩
    refine eq_of_sum_mul_basis_class_eq β fun y j => ?_
    have q := r _ ((classModule_conj_mem_J_iff (le m)).2 j)
    rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at q
    rw [key g m s e, ← hu, q, hu]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (map_sum (galoisExtendCompletion (X.res g)) _ _).symm
    rw [map_mul, show galoisExtendCompletion (X.res g) (zC p _) = _ from galois_smul_zC _ _, e]; rfl
  obtain ⟨W, w, hW⟩ := (mem_nhds_subtype _ _ _).1 (sen_mulVec_eq_of_mem_span_semilinear_fixed hp (o.preimage continuous_subtype_val) τ ct)
  refine nearOne_mono (nearOne_and nG (near_res_mem_of_mem_nhds_one X w)) fun g ⟨m, x⟩ i e z => funext fun y => ?_
  obtain ⟨a, ha⟩ := ze e z
  let c : Fin k → ℚ_[p] := fun m => (β.repr ⟨e, z.1⟩ m : ℤ_[p])
  have ec : ∀ s, zC p (e s) = ∑ m, algebraMap ℚ_[p] ℂ_[p] (c m) * zC p ((β m).1 s) := class_eq_sum_repr_mul_basis β ⟨e, z.1⟩
  have sp : (fun m => algebraMap ℚ_[p] ℂ_[p] (c m)) = ∑ j, a j • u j := eq_of_sum_mul_basis_class_eq β fun s _ => by
    rw [← ec, ha]
    simp only [hu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have q := hW (a := ⟨X.res g, i⟩) x ⟨g, m, rfl⟩ c (sp ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (fx j)))
  have r := key g m ⟨⟨X.res g, i⟩, g, m, rfl⟩ rfl (fun m => algebraMap ℚ_[p] ℂ_[p] (c m)) y
  rw [← SO.G.algebraMap_mulVec_eq_baseChange_mulVec₂, q, ← ec, ← ec] at r
  exact ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective r).symm
end ProPGrothendieck.CurvesOverTowers
