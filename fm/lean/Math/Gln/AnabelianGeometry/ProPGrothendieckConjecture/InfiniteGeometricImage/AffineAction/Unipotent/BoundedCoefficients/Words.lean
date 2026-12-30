import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.PlaneShiftStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.IntegralWords.LogarithmWords

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
def BoundedCoefficientsAnyWords : Prop := P.ForallWeightPlanes fun p _ _ _ _ _ θ d α β U x a => (∀ y, x y ∈ (zC p).range) → ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ u γ, d = .single u γ → IsUnipotentOnCoset x t u → A.ShiftsPlane U x a u → ∀ r (b : Fin r → _) μ B, Ba θ d α β (PlaneCharacter x a t) b μ B →
  IsNilpotent (B.map constantCoeff) ∧ ∀ (S : Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧)) (T : Set (U →₀ ℤ)), (∀ c, c ∈ S ↔ c ∈ PlaneCocycles (PlaneCharacter x a t) ∧ ∀ ν : T, Finsupp.linearCombination ℤ c ν = 0) →
    (∀ v ∈ S.comap (Fintype.linearCombination _ b), de α β μ B 0 v ∈ S.comap (Fintype.linearCombination _ b)) → HasFiniteRankStableSet α β μ B (S.comap (Fintype.linearCombination _ b))
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {s t : MulAut Y.Q} {U : Subgroup Y.Q} {α β : ℂ_[p]} {x : Y.Q → ℂ_[p]} {a : Y.Q → Polynomial ℂ_[p]}
theorem lw_single_eq_lg (f : Y.Q → ℂ_[p]) : lw (.single s 1) f = lg s f := by simp [lw]
theorem exists_smul_integral_scaling (o : IsOpen (U : Set Y.Q)) (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (h : Tq G s U t α β x a) : ∃ c : ℂ_[p], c ≠ 0 ∧ (∀ y, (c • x) y ∈ (zC p).range) ∧ Tq G s U t α β (c • x) (c • a) := by
  obtain ⟨⟨hx, x0, e1, e2, ⟨D, hD⟩, ha⟩, lg, rt, τ, K, B, n, q, K', k1, k2, k3, hB, r⟩ := h
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hx.1.continuousOn
  obtain ⟨c, c0, l⟩ := NormedField.exists_norm_lt ℚ_[p] (show 0 < (|M| + 1)⁻¹ by positivity)
  have n0 : algebraMap ℚ_[p] ℂ_[p] c ≠ 0 := by simpa using c0
  have ho : ∀ {f : Y.Q → ℂ_[p]}, IsZeroExtendedHom U f → IsZeroExtendedHom U (algebraMap ℚ_[p] ℂ_[p] c • f) := fun m => C.Ho_of_mem_span (Submodule.smul_mem _ _ (Submodule.subset_span m))
  simp only [lw_single_eq_lg] at e1 e2 ha
  refine ⟨_, n0, fun y => ?_, ⟨ho hx, smul_ne_zero n0 x0, by rw [lw_single_eq_lg, lg_smul₂ hs o hx, e1, smul_comm], by rw [lw_single_eq_lg, lg_smul₂ ht o hx, e2, smul_zero], ⟨D, fun y => (Polynomial.natDegree_smul_le _ _).trans (hD y)⟩, fun n f e => ?_⟩, lg,
    fun y n => ⟨mul_mem ⟨c, rfl⟩ (rt y n).1, by rw [Pi.smul_apply, Polynomial.coeff_smul]; exact mul_mem ⟨c, rfl⟩ (rt y n).2⟩, τ, K, B, n, q, K', k1, k2, k3, fun y => by simp [-algebraMap_smul, hB, n0], r⟩
  · obtain ⟨z, e⟩ := (rt y 0).1
    have := hM y trivial
    rw [← e, norm_algebraMap'] at this
    refine ⟨⟨c * z, ?_⟩, by rw [Pi.smul_apply, ← e]; exact map_mul (algebraMap ℚ_[p] ℂ_[p]) c z⟩
    rw [norm_mul, ← inv_mul_cancel₀ (show |M| + 1 ≠ 0 by positivity)]
    exact mul_le_mul l.le (by linarith [le_abs_self M]) (norm_nonneg _) (by positivity)
  obtain ⟨u, v, w⟩ := ha n _ rfl
  rw [show f = algebraMap ℚ_[p] ℂ_[p] c • fun y => (a y).coeff n from e.trans (funext fun y => Polynomial.coeff_smul ..), lw_single_eq_lg, lw_single_eq_lg, lg_smul₂ ht o u, lg_smul₂ hs o u, v, w]
  exact ⟨ho u, by split_ifs <;> simp, funext fun y => by simp [-algebraMap_smul]; ring⟩
theorem Sf_of_Pn (cr : IsOpenCharacteristicSubgroup U) (c : Continuous t) (h : IsWeightPlane (.single s 1) (.single t 1) α β U x a) (g : ∃ N, IsUnipotentLogarithm U t N) : A.ShiftsPlane U x a t := by
  obtain ⟨hx, x0, -, e2, -, ha⟩ := h
  simp only [lw_single_eq_lg] at e2 ha
  have fx := form_apply_eq_of_log_eq_zero g hx e2
  refine ⟨1, fun y _ => ⟨fx y, Polynomial.ext fun n => ?_⟩⟩
  obtain ⟨u, v, -⟩ := ha n _ rfl
  rw [Polynomial.coeff_add, Polynomial.coeff_C]
  split_ifs at v ⊢
  swap
  · simpa using form_apply_eq_of_log_eq_zero g u v y
  generalize e : (fun y => (a y).coeff n) = f at u v
  rw [congrFun e, congrFun e]
  obtain ⟨N, k⟩ := id g
  have l : ∀ {f}, IsZeroExtendedHom U f → lg t f = N f := fun m => by simpa using log_pow_form_eq_smul k 1 m
  have u' : IsZeroExtendedHom U ((pb t - 1) f) := C.Ho_of_mem_span (sub_mem (Submodule.subset_span (C.isForm_comp_of_isOpenInvariant u c (C.Ke_of_Cr cr c))) (Submodule.subset_span u))
  obtain ⟨m, z, rfl⟩ := k
  have w : (pb t - 1) ((pb t - 1) f) = 0 := funext fun y => sub_eq_zero.2 (form_apply_eq_of_log_eq_zero g u' (by
    rw [l u', ← End.mul_apply, (Commute.sum_left _ _ _ fun i _ => ((Commute.refl _).pow_left _).smul_left _).eq, End.mul_apply, ← l u, v]; exact funext fun y => sub_eq_zero.2 (fx y)) y)
  rw [l u, LinearMap.sum_apply, Finset.sum_eq_single 0 (fun i _ n => by obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n; simp only [pow_succ (pb t - 1), LinearMap.smul_apply, End.mul_apply, w, map_zero, smul_zero])
    fun n => (x0 (by simpa [show m = 0 by simpa using n] using z x hx)).elim] at v
  simp [← v]
theorem Uc_of_Un (cr : IsOpenCharacteristicSubgroup U) (c : Continuous t) (hx : IsZeroExtendedHom U x) (fx : ∀ y ∈ U, x (t y) = x y) (h : ∀ ψ : U →* ℂ_[p], Continuous ψ → (∀ y : U, x y = 0 → ψ y = 1) → IsUnipotentOnCocycles (.zpowers t) ψ) {ψ} (mψ : ψ ∈ FiniteOrderCharacters₂ p U) (kψ : ∀ y : U, x y = 0 → ψ y = 1) : IsUnipotentOnCoset x ψ t := by
  obtain ⟨g, z, χ, u⟩ := SO.U.u_as' universalStatement_holds Y U cr.1
  let κ : U →* U := (t.toMonoidHom.comp U.subtype).codRestrict U fun y => cr.2 _ c _ y.2
  refine ⟨κ, Fintype.card (Fin g ⊕ Fin g), fun _ => rfl, fun φ lc k b m => ?_⟩
  replace lc : ψ * φ ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.mul mψ lc
  replace k : ∀ y : U, x y = 0 → (ψ * φ) y = 1 := fun y z => by simp [k y z, kψ y z]
  generalize ψ * φ = φ at *
  have f : ∀ y, φ (κ y) = φ y := fun y => by
    rw [← inv_mul_cancel_right (κ y) y, map_mul, k _ (right_eq_add.1 (((fx y y.2).symm.trans (congrArg x (by simp [κ]))).trans (hx.2.2 _ (κ y * y⁻¹).2 _ y.2))), one_mul]
  have i : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] z ∘ₗ (ContinuousTwistedCocycles φ).subtype) := (injective_iff_map_eq_zero _).2 fun c e => Subtype.ext (funext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv (C.proP_surfaceGroup Y) u)
    ⟨⟨⟨{y | c.1 y = 0}, fun {a b} s w => by simp only [Set.mem_ofPred_eq] at *; simp [(continuous_and_cocycle_of_mem_Zc₂ c.2).2, s, w]⟩, by simpa using (continuous_and_cocycle_of_mem_Zc₂ c.2).2 1 1⟩, fun {a} s => by
      have := (continuous_and_cocycle_of_mem_Zc₂ c.2).2 a⁻¹ a
      rw [inv_mul_cancel, show c.1 a = 0 from s, show c.1 1 = 0 by simpa using (continuous_and_cocycle_of_mem_Zc₂ c.2).2 1 1] at this
      simpa using this.symm⟩ (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ c.2).1 continuous_const) (congrFun e)))
  have : Module.Finite ℂ_[p] (ContinuousTwistedCocycles φ) := .of_injective _ i
  let T : End ℂ_[p] (ContinuousTwistedCocycles φ) := (LinearMap.funLeft _ _ κ).restrict fun d s => Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ s).1.comp ((c.comp continuous_subtype_val).subtype_mk _), fun a b => by simp [(continuous_and_cocycle_of_mem_Zc₂ s).2, f]⟩
  have it : ∀ n v, (((T - 1) ^ n) v).1 = (fun b => b ∘ κ - b)^[n] v.1 := fun n v => by rw [End.pow_apply]; exact Function.Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) n v
  have nl := LinearMap.aeval_self_charpoly (T - 1)
  rw [(End.isNilpotent_iff_of_finite.2 fun v : ContinuousTwistedCocycles φ => (h φ lc.continuous k t (Subgroup.mem_zpowers t) κ (fun _ => rfl) v v.2).imp fun n e => Subtype.ext ((it n v).trans e)).charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at nl
  rw [← it _ ⟨b, m⟩, pow_eq_zero_of_le ((LinearMap.finrank_le_finrank_of_injective i).trans (finrank_fintype_fun_eq_card _).le) nl]; rfl
end ProPGrothendieck.SO.A.U
