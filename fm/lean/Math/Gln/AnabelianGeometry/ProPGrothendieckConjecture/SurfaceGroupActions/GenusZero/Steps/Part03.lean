import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.PointOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace SenTheoryCharts
open ProPGrothendieck.SurfaceGroupOuterActions.C (operatorCompared_decomposition_groups mem_nhds_one_iff_finite_fixing isClosed_decomposition_group)
open scoped Pointwise Topology
theorem genusZero_FA_holds : BasePointsGroupTheoretic := by
  intro p _ K Ω _ _ _ _ _ _ F D hp ⟨fg, dm, _, al, hD⟩
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (Qb p) Ω := (IsAlgClosed.lift (R := ℚ_[p]) (S := Qb p) (M := Ω)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := IsScalarTower.of_algebraMap_eq fun x => ((IsAlgClosed.lift (R := ℚ_[p]) (S := Qb p) (M := Ω)).commutes x).symm
  have := IntermediateField.essFiniteType_iff.2 fg
  have : IsScalarTower ℚ_[p] F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have fg' : (⊤ : IntermediateField ℚ_[p] F).FG := IntermediateField.fg_top_iff.2 (Algebra.EssFiniteType.comp ℚ_[p] K F)
  have dm' : Algebra.trdeg ℚ_[p] F = 1 := by
    have := trdeg_add_eq ℚ_[p] K (A := F)
    rw [dm, trdeg_eq_zero, zero_add] at this
    exact this.symm
  let X := frameOfTrdegOne p Ω (trdeg_eq_one_of_isAlgebraic₂ p F Ω dm')
  have ag : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic ℚ_[p] x := fun x => ⟨fun h => h.restrictScalars ℚ_[p], fun h => h.tower_top K⟩
  have pl : ∀ V : ValuationSubring Ω, ProPGrothendieck.IsPlaceTrivialOnConstants K V ↔ ProPGrothendieck.IsPlaceTrivialOnConstants ℚ_[p] V := fun V => by simp only [ProPGrothendieck.IsPlaceTrivialOnConstants, ag]
  have cs : ∀ x : Ω, IsAlgebraic K x ↔ x ∈ X.ConstantField₃ := fun x => (ag x).trans (isAlgebraic_padic_iff_mem_Cs (X := X))
  let ε : Qb p ≃+* algebraicClosure K Ω := .ofBijective (X.c.codRestrict _ fun a => mem_algebraicClosure_iff.2 ((cs _).2 ⟨a, rfl⟩))
    ⟨RingHom.injective _, fun x => ((cs _).1 (mem_algebraicClosure_iff.1 x.2)).imp fun a h => Subtype.ext h⟩
  let t : (Ω ≃ₐ[F] Ω) →* X.Au := ⟨⟨fun s => s.restrictScalars ℚ_[p], rfl⟩, fun _ _ => rfl⟩
  refine ⟨X.res.comp t, ε.symm, fun x => ε.symm_apply_eq.2 (Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) Ω x)), fun s a b k => ?_, fun V B ⟨v', u⟩ hB' => ?_⟩
  · obtain ⟨a, rfl⟩ := ε.surjective a
    obtain ⟨b, rfl⟩ := ε.surjective b
    rw [ε.symm_apply_apply, ε.symm_apply_apply]
    exact X.c.injective (k.trans (c_res_eq_apply_c (t s) a).symm)
  have v := (pl V).1 v'
  have hB : ∀ s, s ∈ (MulAction.stabilizer X.Au V).comap t ↔ ∀ y, s y ∈ V ↔ y ∈ V := fun s => smul_valuationSubring_eq_iff₂ (X := X) (s := t s)
  obtain rfl : B = (MulAction.stabilizer X.Au V).comap t := Subgroup.ext fun s => (hB' s).trans (hB s).symm
  refine ⟨continuous_of_continuousAt_one _ fun U m => ?_, ?_, fun s e g => ⟨V, ⟨v', u⟩, fun y hy => ?_⟩, fun U m => ?_, fun E n _ _ _ _ _ _ π ρ cπ oπ c h ur => ?_⟩
  · rw [map_one] at m
    obtain ⟨T, f, m⟩ := mem_nhds_one_iff_finite_fixing.1 m
    exact mem_nhds_one_iff_finite_fixing.2 ⟨X.c '' T, f.image _, fun g a => m _ fun x hx => X.c.injective ((c_res_eq_apply_c (t g) x).trans (a _ ⟨x, hx, rfl⟩))⟩
  · exact Set.ext hB ▸ isClosed_decomposition_group V
  · have b := ev_smul_apply_of_fixes_c (s := t s) v (mem_Fx_Cs_iff.1 (res_eq_one_iff_fixes_Cs.1 g)) hy
    have c := ((hB s).1 e y).2 hy
    rw [show t s • V = V from e] at b
    exact (ev_eq_zero_iff_valuation_lt_one (X := X) v (sub_mem c hy)).1 (by rw [place_ev_sub (X := X) v c hy]; exact sub_eq_zero.2 b)
  · obtain ⟨S, hS⟩ := exists_isFiniteGeneratingSet_of_fg (X := X) fg'
    obtain ⟨R, f, m⟩ := exists_finite_fixing_subset_of_mem_nhds_one₂ (X := X) m
    obtain ⟨O, k⟩ := ((ev_holds₂ p X hp).1 V v).2.2.2 _ (hS.1.union f)
    filter_upwards [O.isOpen.mem_nhds O.one_mem] with σ a
    obtain ⟨s, hs, b, c⟩ := k σ a
    obtain ⟨g, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq hS).1 (Fx_le_Fx_of_subset Set.subset_union_left hs)
    exact ⟨g, m g (Fx_le_Fx_of_subset Set.subset_union_right hs), b, c⟩
  · obtain ⟨Θ, a, b, k⟩ := operatorCompared_decomposition_groups (X := X) wh_holds₂ hp fg' dm' hD π ρ cπ oπ c h (fun W w u e k => ur e ⟨W, ⟨(pl W).2 w, u⟩, k⟩) v u
    have e : π ⁻¹' ((MulAction.stabilizer X.Au V).comap t) = {e | ∀ y, π e y ∈ V ↔ y ∈ V} := Set.ext fun e => hB _
    rw [e]
    refine ⟨Θ, a, b, fun g => k _ ⟨t g • V, Pl_smul_valuationSubring v _, fun m => u (cast (congrArg (· ∈ D) (ValuationSubring.ext _ _ fun f => ?_)) m), Set.ext fun e => ?_⟩⟩
    · simp only [ValuationSubring.mem_comap]
      rw [← apply_mem_smul_valuationSubring_iff (s := t g) (V := V)]
      exact (g.commutes f).symm ▸ Iff.rfl
    · refine Iff.trans ?_ (smul_valuationSubring_eq_iff₂ (X := X) (s := t (π e)))
      show t (g⁻¹ * π e * g) • V = V ↔ _
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff]
end ProPGrothendieck.SurfaceGroupOuterActions.K
