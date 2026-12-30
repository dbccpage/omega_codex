import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.CanonicalFormsSeparatePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part09
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Topology Module Matrix ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [hp : Fact p.Prime]

open ProPGrothendieck.IR in
theorem exists_common_scalar_not_isOfFinOrder_atEveryPrime : SO.ForallSurfaceGroupsAtEveryPrime fun p _ Y => ∀ (G : Type) [Group G] [TopologicalSpace G] [Pf G] (α : G →* MulAut Y.Q), (Continuous fun z : G × Y.Q => α z.1 z.2) → Kw p α → ∀ T : Finset (Y.Q →* ℂ_[p]), (∀ ψ ∈ T, IsOpen (ψ.ker : Set Y.Q)) →
    ∃ (g : G) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧ ∀ ψ ∈ T, S.IsScalarOnSimpleParts ψ α g (algebraMap ℚ_[p] ℂ_[p] c.1) := by
  intro p _ Y G _ _ _ α cα kw T hT
  have : Pf Y.Q := {}
  let O : OpenSubgroup Y.Q := ⟨⨅ e, ⨅ ψ ∈ T, ψ.ker.comap (α e).toMonoidHom, Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (isCompact_univ.eventually_forall_of_forall_eventually (P := fun y e => ∀ ψ ∈ T, α e y ∈ ψ.ker) fun e _ =>
    T.eventually_all.2 fun ψ m => ((hT ψ m).preimage (cα.comp continuous_swap)).mem_nhds (by simp)) fun y o => by simpa using o)⟩
  have hO y : y ∈ O ↔ ∀ e, ∀ ψ ∈ T, ψ (α e y) = 1 := show y ∈ O.toSubgroup ↔ _ by simp [O]
  obtain ⟨n, x, b, ρ, R, cρ, h⟩ := exists_basis_bc_eq_transpose_toMatrix cα ⟨Y.pro, _, _, _, Y.sf⟩ O fun e y m => (hO _).2 fun e' => by simpa using (hO y).1 m (e' * e)
  obtain ⟨g, g1, c, c0, nl⟩ := exists_scalar_isNilpotent_sub_smul cρ (fun G' => (kw G').imp fun d => .imp fun t => .imp fun c => .imp_right fun k a θ ct ⟨f, m, o⟩ => k a θ ct ⟨f, (show MatrixEntrySpan (bc <| ρ ·) ^ a ≤ CoefficientGermsOfWeight p α a from (Submodule.span_pow ..).trans_le (Submodule.span_mono fun f m => by
    obtain ⟨u, rfl⟩ := Set.mem_pow.1 m
    choose z hz using fun i => (u i).2
    choose l l1 l2 using fun i => a_ex O (b i).2
    exact ⟨a, fun _ => O, (l <| z · |>.1), (x <| z · |>.2), 1, fun _ => l1 _, by simp, .of_forall fun e => by simp [List.prod_ofFn, ← hz, (h e).2.2, ← l2, -map_apply]⟩)) m, o⟩) (eventually_act_mul_inv_mem_openSubgroup cα O)
  refine ⟨g, c, c0, fun ψ m => ?_⟩
  have o1 y (o : y ∈ O) : ψ y = 1 := by simpa using (hO y).1 o 1 ψ m
  have kg : ψ ∘ α g = ψ := funext fun y => by simpa [mul_inv_eq_one₀ ((Group.isUnit y).map ψ).ne_zero] using o1 _ (g1 y)
  let r : ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] additiveMapsSubmodule p (∅ : Set O) := (LinearMap.funLeft _ _ Subtype.val).restrict fun c m => ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp continuous_subtype_val, fun y z => ((mem_continuousTwistedCocycles_iff₂.1 m).2 y z).trans (by rw [o1 y y.2, one_mul]; rfl), nofun⟩
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have kr : (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ) = r.ker := Submodule.ext fun c => ⟨fun o => let ⟨a, o⟩ := Submodule.mem_span_singleton.1 o; Subtype.ext (funext fun y => (congrFun o y.1).symm.trans (by simp [o1 y y.2])),
    fun o => coboundary_of_vanish_on_powers c.2 fun y _ => (O.toSubgroup.exists_pow_mem_of_index_ne_zero O.toSubgroup.index_ne_zero_of_finite y).imp fun k w => ⟨w.1, congrArg (·.1 ⟨_, w.2.2⟩) o⟩⟩
  let i := Submodule.liftQ _ r kr.le
  have on e (k : ψ ∘ α e = ψ) : i ∘ₗ Classical.epsilon (IsActionOnCohomology ψ (α e)) = R e ∘ₗ i := by
    let F : End ℂ_[p] (ContinuousTwistedCocycles ψ) := (LinearMap.funLeft _ _ (α e)).restrict fun c m => mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp (cα.comp (.prodMk_right e)), fun y z => (congrArg c (map_mul ..)).trans (((mem_continuousTwistedCocycles_iff₂.1 m).2 _ _).trans (by rw [show ψ (α e y) = ψ y from congrFun k y]; rfl))⟩
    have q (c c' : ContinuousTwistedCocycles ψ) (o : c'.1 = c.1 ∘ α e) : r c' = R e (r c) := Subtype.ext (funext fun y => (congrFun o y).trans ((h e).1 (r c) y).symm)
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    obtain ⟨c', a, b⟩ := Classical.epsilon_spec (p := IsActionOnCohomology ψ (α e)) ⟨Submodule.mapQ _ _ F fun c o => kr.ge ((q c _ rfl).trans ((congrArg _ (kr.le o)).trans (map_zero _))), fun c => ⟨F c, rfl, rfl⟩⟩ c
    exact (congrArg i b).trans (q c c' a)
  refine ⟨kg, fun g' k => sub_eq_zero.1 ?_⟩
  obtain ⟨N, z⟩ : IsNilpotent (R (g * g') - algebraMap ℚ_[p] ℂ_[p] c.1 • R g') := by
    have := (nl g').map (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix
    rwa [map_sub, map_smul, show AlgHom.mapMatrix _ _ = _ from (h _).2.1, show AlgHom.mapMatrix _ _ = _ from (h _).2.1, ← algebraMap_smul ℂ_[p], ← transpose_smul, ← transpose_sub, isNilpotent_transpose_iff, ← map_smul, ← map_sub, LinearMap.isNilpotent_toMatrix_iff] at this
  rw [S.tz, S.tz, ← smul_eq_mul (algebraMap _ _ _), ← map_smul, ← map_sub]
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨N, LinearMap.ext fun v => (Submodule.ker_liftQ_eq_bot' _ r kr).le (LinearMap.mem_ker.2 <| (LinearMap.comp_apply i _ v).symm.trans <| (LinearMap.congr_fun (End.commute_pow_left_of_commute (f := i) ?_ N) v).symm.trans (LinearMap.congr_fun z _))⟩).eq_zero
  rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul, ← on g' k, ← on _ (by rw [map_mul]; exact (congrArg (· ∘ α g') kg).trans k)]

end ProPGrothendieck.MonodromyTensorLemmas.A
