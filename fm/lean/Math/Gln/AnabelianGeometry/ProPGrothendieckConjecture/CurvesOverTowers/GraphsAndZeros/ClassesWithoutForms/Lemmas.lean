import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (bc cH se_holds₂)
variable {p : ℕ} [Fact p.Prime]
theorem sen_mulVec_eq_of_mem_span_semilinear_fixed (hp : p ≠ 2) {H : Subgroup (padicInertiaSubgroup p)} (o : IsOpen (H : Set (padicInertiaSubgroup p))) {ι : Type} [Fintype ι] [DecidableEq ι] (τ : H →* Matrix ι ι ℚ_[p]) (c : Continuous τ) :
    ∀ᶠ s in 𝓝 (1 : padicInertiaSubgroup p), ∀ m : s ∈ H, ∀ v : ι → ℚ_[p], (fun i => algebraMap ℚ_[p] ℂ_[p] (v i)) ∈
      Submodule.span ℂ_[p] {u : ι → ℂ_[p] | ∀ᶠ s : H in 𝓝 1, bc (τ s) *ᵥ (fun i => s.1 • u i) = u} → τ ⟨s, m⟩ *ᵥ v = v := by
  obtain ⟨Θ, -, h⟩ := se_holds₂ p H hp o
  have sn : SurfaceGroupOuterActions.IsSenOperator τ (Θ ι τ) := ((h ι τ c).1 _).2 rfl
  have k0 : {u : ι → ℂ_[p] | ∀ᶠ s : H in 𝓝 1, bc (τ s) *ᵥ (fun i => s.1 • u i) = u} ⊆ LinearMap.ker (Θ ι τ).mulVecLin := fun u hu => by
    have := SurfaceGroupOuterActions.C.senEigenvectors_of_senTheoryOnInertia se_holds₂ p H ι τ (Θ ι τ) 0 u hp o c sn (by simpa using hu)
    simpa using this
  let K : Submodule ℚ_[p] (ι → ℚ_[p]) := LinearMap.ker ((Θ ι τ).mulVecLin.restrictScalars ℚ_[p] ∘ₗ (Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft ι)
  obtain ⟨S, hS⟩ : K.FG := IsNoetherian.noetherian K
  have ev : ∀ᶠ s in 𝓝 (1 : padicInertiaSubgroup p), ∀ w ∈ S, ∀ m : s ∈ H, τ ⟨s, m⟩ *ᵥ w = w := (eventually_all_finset S).2 fun w hw =>
    SO.G.eventually_fixed_of_senOperator_mulVec_eq_zero SO.G.senTheory_third_statement_variant_holds hp o τ c sn (LinearMap.mem_ker.1 (hS.le (Submodule.subset_span hw)))
  filter_upwards [ev] with s hs m v hv
  have vK : v ∈ K := LinearMap.mem_ker.2 (LinearMap.mem_ker.1 (Submodule.span_le.2 k0 hv))
  rw [← hS] at vK
  clear hv
  induction vK using Submodule.span_induction with
  | mem w hw => exact hs w hw m
  | zero => exact mulVec_zero _
  | add a b _ _ x y => rw [mulVec_add, x, y]
  | smul a b _ x => rw [mulVec_smul, x]
theorem linearIndependent_zC_of_padicInt {I : Type} {k : ℕ} {β : Fin k → I → ℤ_[p]} (li : LinearIndependent ℤ_[p] β) : LinearIndependent ℂ_[p] fun m s => zC p (β m s) := by
  have a : LinearIndependent ℤ_[p] fun m => (Algebra.linearMap ℤ_[p] ℚ_[p]).compLeft I (β m) := li.map' _ (LinearMap.ker_eq_bot.2 fun x y e => funext fun s => Subtype.val_injective (congrFun e s))
  have b := (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 a
  refine Fintype.linearIndependent_iff.2 fun c e m => (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun l => Fintype.linearIndependent_iff.1 b (fun m => l (c m)) (funext fun s => ?_) m
  have := congrArg l (congrFun e s)
  rw [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  show l (c m) * ((β m s : ℤ_[p]) : ℚ_[p]) = l (c m * algebraMap ℚ_[p] ℂ_[p] (β m s : ℤ_[p]))
  rw [mul_comm (c m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem near_res_mem_of_mem_nhds_one (X : ClosedCurveField p) {U : Set (padicAbsGaloisGroup p)} (u : U ∈ 𝓝 1) : HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ U := by
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 u
  obtain ⟨a, rfl⟩ : ∃ a : Qb p, IntermediateField.adjoin ℚ_[p] {a} = E := (Field.exists_primitive_element ℚ_[p] E).elim fun a r =>
    ⟨a, by rw [← IntermediateField.lift_adjoin_simple, r, IntermediateField.lift_top]⟩
  have st : MulAction.stabilizer (padicAbsGaloisGroup p) a ≤ (IntermediateField.adjoin ℚ_[p] {a}).fixingSubgroup := (IntermediateField.le_iff_le _ _).1 (IntermediateField.adjoin_simple_le_iff.2 fun g => g.2)
  exact ⟨{X.c a}, Set.finite_singleton _, fun s m => h (st (X.c.injective ((c_res_eq_apply_c s a).trans (mem_Fx_iff_forall_apply_eq.1 m _ rfl))))⟩
end ProPGrothendieck.CurvesOverTowers
