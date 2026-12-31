import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Trace.Derivative
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Derivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.CharacterPreservingGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.InverseCharacter

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Function LinearMap MonoidAlgebra
open scoped Classical MvPowerSeries.WithPiTopology
theorem exists_linearMap_eq_traceOnStableSubspace {C B M : Type} [Field C] [Ring B] [Algebra C B] [AddCommGroup M] [Module C M] (ρ : B →ₐ[C] End C M) (W : Submodule C M) : ∃ L : B →ₗ[C] C, ∀ x, traceOnStableSubspace ρ W x = L x := by
  by_cases h : isStableUnderAlgebra ρ W
  · exact ⟨trace C W ∘ₗ ⟨⟨fun x => (ρ x).restrict (h x), fun x y => by ext; simp⟩, fun a x => by ext; simp⟩, fun x => dif_pos h⟩
  · exact ⟨0, fun x => dif_neg h⟩
variable {p : ℕ} [Fact p.Prime]
section
variable {V : Type} [Group V] {S' S T' T : Submodule ℂ_[p] (V → ℂ_[p])}
omit [Group V] in
theorem subquotient_trace_eq_trace_of_model {R : Type} [AddCommGroup R] [Module ℂ_[p] R] {k : V → V} (h : ∀ c ∈ S, c ∘ k ∈ S) {g : S →ₗ[ℂ_[p]] R} (s : Surjective g) (e : ∀ c, g c = 0 ↔ c.1 ∈ S') {a : End ℂ_[p] R}
    (o : ∀ c, a (g c) = g ⟨_, h _ c.2⟩) : ts S' S k = trace _ _ a := by
  have q : LinearMap.ker g = LinearMap.ker (S'.mkQ.submoduleMap S) := Submodule.ext fun c => (e c).trans (Subtype.ext_iff.trans (Quotient.mk_eq_zero _)).symm
  let f := (g.quotKerEquivOfSurjective s).symm ≪≫ₗ (quotEquivOfEq _ _ q ≪≫ₗ quotKerEquivOfSurjective _ (submoduleMap_surjective _ _))
  have hf (c : S) : f (g c) = ⟨_, c, c.2, rfl⟩ := by
    rw [LinearEquiv.trans_apply, (LinearEquiv.symm_apply_eq _).2 (show g c = g.quotKerEquivOfSurjective s (Submodule.Quotient.mk c) from rfl)]
    rfl
  have w c (m : c ∈ S) : (f.conj a ⟨_, c, m, rfl⟩).1 = S'.mkQ (c ∘ k) := by rw [← hf ⟨c, m⟩, LinearEquiv.conj_apply_apply, f.symm_apply_apply, o, hf]
  rw [← trace_conj' a f]
  refine congrArg _ (LinearMap.ext ?_)
  rintro ⟨_, c, m, rfl⟩
  exact Subtype.ext ((Classical.epsilon_spec (p := fun A : End ℂ_[p] (S.map S'.mkQ) => ∀ c (m : c ∈ S), (A ⟨_, c, m, rfl⟩).1 = S'.mkQ (c ∘ k)) ⟨_, w⟩ c m).trans (w c m).symm)
variable (Γ : Subgroup (MulAut V))
variable (p) in
def precompositionAlgHom : MonoidAlgebra ℂ_[p] Γᵐᵒᵖ →ₐ[ℂ_[p]] End ℂ_[p] (V → ℂ_[p]) := MonoidAlgebra.lift _ _ _ ⟨⟨fun k => funLeft _ _ k.unop.1, rfl⟩, fun _ _ => rfl⟩
def monoidAlgebraToMapFinsupp (x : MonoidAlgebra ℂ_[p] Γᵐᵒᵖ) : (V → V) →₀ ℂ_[p] := x.coeff.mapDomain fun k : Γᵐᵒᵖ => ⇑k.unop.1
variable {Γ} {N : Set (V → V)} (e : N = (↑) '' (Γ : Set (MulAut V)))
theorem precompositionAlgHom_single_one (k c) : precompositionAlgHom p Γ (single k 1) c = c ∘ k.unop.1 := by rw [precompositionAlgHom, lift_single, one_smul]; rfl
theorem sum_smul_comp_eq_precompositionAlgHom (x) (c : V → ℂ_[p]) : ((monoidAlgebraToMapFinsupp Γ x).sum fun k a => a • c ∘ k) = precompositionAlgHom p Γ x c := by
  rw [monoidAlgebraToMapFinsupp, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]), precompositionAlgHom, MonoidAlgebra.lift_apply, finsupp_sum_apply]
  rfl
include e
theorem forall_mem_iff_forall_mulOpposite {R : (V → V) → Prop} : (∀ k ∈ N, R k) ↔ ∀ k : Γᵐᵒᵖ, R k.unop.1 := e ▸ ⟨fun h k => h _ ⟨_, k.unop.2, rfl⟩, by rintro h _ ⟨k, m, rfl⟩; exact h (.op ⟨k, m⟩)⟩
theorem support_subset_iff_exists_monoidAlgebra {b : (V → V) →₀ ℂ_[p]} : ↑b.support ⊆ N ↔ ∃ x, monoidAlgebraToMapFinsupp Γ x = b := by
  rw [← Finsupp.mem_supported ℂ_[p], show N = (fun k : Γᵐᵒᵖ => ⇑k.unop.1) '' Set.univ from Set.ext fun f => ⟨(forall_mem_iff_forall_mulOpposite e).2 (fun k => ⟨k, trivial, rfl⟩) f, by rintro ⟨k, -, rfl⟩; exact (forall_mem_iff_forall_mulOpposite e).1 (fun _ => id) k⟩,
    ← Finsupp.lmapDomain_supported, Finsupp.supported_univ]
  exact ⟨fun ⟨y, _, o⟩ => ⟨⟨y⟩, o⟩, fun ⟨x, o⟩ => ⟨x.coeff, trivial, o⟩⟩
theorem mem_annihilator_iff_mem_subquotientAnnihilator {x} : monoidAlgebraToMapFinsupp Γ x ∈ an N S' S ↔ x ∈ subquotientAnnihilator (precompositionAlgHom p Γ) S' S := (and_iff_right ((support_subset_iff_exists_monoidAlgebra e).2 ⟨x, rfl⟩)).trans (by simp only [sum_smul_comp_eq_precompositionAlgHom, mem_subquotientAnnihilator_iff])
theorem annihilator_eq_iff_subquotientAnnihilator_eq : an N S' S = an N T' T ↔ subquotientAnnihilator (precompositionAlgHom p Γ) S' S = subquotientAnnihilator (precompositionAlgHom p Γ) T' T := ⟨fun h => Submodule.ext fun x => by rw [← mem_annihilator_iff_mem_subquotientAnnihilator e, h, mem_annihilator_iff_mem_subquotientAnnihilator e], fun h => Set.ext fun b =>
  ⟨fun m => let ⟨_, o⟩ := (support_subset_iff_exists_monoidAlgebra e).1 m.1; o ▸ (mem_annihilator_iff_mem_subquotientAnnihilator e).2 (h ▸ (mem_annihilator_iff_mem_subquotientAnnihilator e).1 (o ▸ m)), fun m => let ⟨_, o⟩ := (support_subset_iff_exists_monoidAlgebra e).1 m.1; o ▸ (mem_annihilator_iff_mem_subquotientAnnihilator e).2 (h ▸ (mem_annihilator_iff_mem_subquotientAnnihilator e).1 (o ▸ m))⟩⟩
variable [TopologicalSpace V] {ψ : Pt p V}
theorem stable_iff_isStableUnderAlgebra (W) : IsStableCocycleSubmodule N ψ W ↔ TwistedCoboundaries ψ ≤ W ∧ W ≤ ContinuousTwistedCocycles ψ ∧ isStableUnderAlgebra (precompositionAlgHom p Γ) W := and_congr_right fun _ => and_congr_right fun _ =>
  ⟨fun h x c m => sum_smul_comp_eq_precompositionAlgHom x c ▸ sum_mem fun k o => smul_mem _ _ (h k ((support_subset_iff_exists_monoidAlgebra e).2 ⟨x, rfl⟩ o) c m), fun h => (forall_mem_iff_forall_mulOpposite e).2 fun k c m => precompositionAlgHom_single_one k c ▸ h _ c m⟩
theorem step_trace_eq_traceOnStableSubspace_sub [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (h : IsSimpleStep₃ N ψ S' S) (k : Γᵐᵒᵖ) : ts S' S k.unop.1 = traceOnStableSubspace (precompositionAlgHom p Γ) S (single k 1) - traceOnStableSubspace (precompositionAlgHom p Γ) S' (single k 1) := by
  obtain ⟨_, _, π, -, o⟩ := exists_subquotient_action_trace_eq_sub (stable_iff_isStableUnderAlgebra e) h
  have := ((o (single k 1)).2 _).1.2 rfl
  simp only [precompositionAlgHom_single_one] at this
  rw [← ((o _).2 0).2]
  exact subquotient_trace_eq_trace_of_model ((forall_mem_iff_forall_mulOpposite e).1 h.2.1.2.2 k) (submoduleMap_surjective _ _) (fun c => Subtype.ext_iff.trans (Quotient.mk_eq_zero _)) fun c => Subtype.ext (this c c.2)
theorem Kw_iff_derivative_subquotient_trace_eq_zero [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (sb : IsStableCocycleSubmodule N ψ (TwistedCoboundaries ψ)) (sz : IsStableCocycleSubmodule N ψ (ContinuousTwistedCocycles ψ)) (s : IsSimpleStep₃ N ψ S' S) {f : V → ℂ_[p]} {D} (d : IsDerivationAlong₅ ψ f D) {θ : V →* DualNumber ℂ_[p]} (hθ : ∀ y, θ y = ⟨ψ y, ψ y * f y⟩)
    (tr : ∀ k : Γᵐᵒᵖ, ∃ A, IsActionOnCohomology θ k.unop.1 A ∧ (trace _ _ A).snd = D (traceOnStableSubspace (precompositionAlgHom p Γ) (ContinuousTwistedCocycles ψ) (single k 1) - traceOnStableSubspace (precompositionAlgHom p Γ) (TwistedCoboundaries ψ) (single k 1))) : Kw N ψ S' S f ↔ ∀ k ∈ N, D (ts S' S k) = 0 := by
  choose L hL using exists_linearMap_eq_traceOnStableSubspace (precompositionAlgHom p Γ)
  simp only [hL] at tr
  let δ : MonoidAlgebra ℂ_[p] Γᵐᵒᵖ →+ MonoidAlgebra ℂ_[p] Γᵐᵒᵖ := (coeffAddEquiv.symm.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom D)).comp coeffAddEquiv.toAddMonoidHom
  have d1 k r : δ (single k r) = single k (D r) := by simp [δ]
  let F (W) : _ →+ ℂ_[p] := D.comp (L W).toAddMonoidHom - (L W).toAddMonoidHom.comp δ
  have f1 W W' k r : F W (single k r) - F W' (single k r) = r * D (L W (single k 1) - L W' (single k 1)) := by
    have q W r : L W (single k r) = r * L W (single k 1) := by rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    show D (L W _) - L W (δ _) - (D (L W' _) - L W' (δ _)) = _
    rw [d1, q, q W (D r), q W' r, q W' (D r), d.1, d.1, map_sub]
    ring
  have key := trace_derivative_mul_eq_zero_iff (stable_iff_isStableUnderAlgebra e) sb sz s D δ (fun y z => by
    induction y using induction_linear with
    | zero => simp
    | add _ _ v w => simp only [add_mul, map_add, v, w]; abel
    | single k r =>
      induction z using induction_linear with
      | zero => simp
      | add _ _ v w => simp only [mul_add, map_add, v, w]; abel
      | single => simp only [single_mul_single, d1, d.1, single_add]) (E := fun W => F W) fun W y => by rw [hL, hL]; rfl
  have s0 (τ : (V → V) → (V → V) → ℂ_[p]) (a : ∀ k k' : Γᵐᵒᵖ, τ k.unop.1 k'.unop.1 = D (L (ContinuousTwistedCocycles ψ) (single (k * k') 1) - L (TwistedCoboundaries ψ) (single (k * k') 1))) y z :
      ((monoidAlgebraToMapFinsupp Γ y).sum fun k r => (monoidAlgebraToMapFinsupp Γ z).sum fun k' r' => r * r' * τ k k') = F (ContinuousTwistedCocycles ψ) (y * z) - F (TwistedCoboundaries ψ) (y * z) := by
    clear_value F
    rw [monoidAlgebraToMapFinsupp, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), ← AddMonoidHom.sub_apply, MonoidAlgebra.mul_def, map_finsuppSum]
    refine Finsupp.sum_congr fun k _ => ?_
    rw [monoidAlgebraToMapFinsupp, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul, mul_add]), map_finsuppSum]
    exact Finsupp.sum_congr fun k' _ => by rw [AddMonoidHom.sub_apply, f1, a]
  have sm (A : (V → V) → End _ (IR.TwistedFirstCohomology θ)) (a : ∀ k ∈ N, IsActionOnCohomology θ k (A k)) := s0 (fun k k' => (trace _ _ (A k * A k')).snd) fun k k' =>
    let ⟨_, u, v⟩ := tr (k * k'); (congrArg (fun B => (trace _ _ B).snd) (gi_uniq (gi_mul ((forall_mem_iff_forall_mulOpposite e).1 a k') ((forall_mem_iff_forall_mulOpposite e).1 a k)) u)).trans v
  refine .trans (.trans ⟨fun w y z i => ?_, fun w θ' A y z t a u i => ?_⟩ key) ?_
  · choose! A a using (forall_mem_iff_forall_mulOpposite e (R := fun k => ∃ A, IsActionOnCohomology θ k A)).2 fun k => (tr k).imp fun _ => And.left
    exact (sm A a y z).symm.trans (w θ A _ _ hθ a (Set.union_subset ((support_subset_iff_exists_monoidAlgebra e).2 ⟨_, rfl⟩) ((support_subset_iff_exists_monoidAlgebra e).2 ⟨_, rfl⟩)) fun T' T t n => (i T' T t (mt (annihilator_eq_iff_subquotientAnnihilator_eq e).2 n)).imp (mem_annihilator_iff_mem_subquotientAnnihilator e).2 (mem_annihilator_iff_mem_subquotientAnnihilator e).2)
  · obtain rfl : θ' = θ := MonoidHom.ext fun y => (t y).trans (hθ y).symm
    obtain ⟨y, rfl⟩ := (support_subset_iff_exists_monoidAlgebra e).1 (Set.subset_union_left.trans u)
    obtain ⟨z, rfl⟩ := (support_subset_iff_exists_monoidAlgebra e).1 (Set.subset_union_right.trans u)
    exact (sm A a y z).trans (w y z fun T' T t n => (i T' T t (mt (annihilator_eq_iff_subquotientAnnihilator_eq e).1 n)).imp (mem_annihilator_iff_mem_subquotientAnnihilator e).1 (mem_annihilator_iff_mem_subquotientAnnihilator e).1)
  rw [forall_mem_iff_forall_mulOpposite e]
  simp only [step_trace_eq_traceOnStableSubspace_sub e s, hL]
  refine ⟨fun h k => (one_mul _).symm.trans ((f1 _ _ k 1).symm.trans (h _)), fun h y => ?_⟩
  induction y using induction_linear with
  | zero => simp
  | add _ _ v w => simp only [map_add]; linear_combination v + w
  | single k r => rw [f1, h, mul_zero]
end
theorem derivative_trace_cocycles_sub_coboundaries {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
    (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {N} (H : hbN p N) {Γ : Subgroup (MulAut U)} (e : N = (↑) '' (Γ : Set (MulAut U))) {ψ : Pt p U} [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (c : Continuous ψ) (n : ψ ≠ 1)
    {f : U → ℂ_[p]} (cf : Continuous f) {D} (d : IsDerivationAlong₅ ψ f D) {θ : U →* DualNumber ℂ_[p]} (hθ : ∀ y, θ y = ⟨ψ y, ψ y * f y⟩) (k : Γᵐᵒᵖ) :
    ∃ A, IsActionOnCohomology θ k.unop.1 A ∧ (trace _ _ A).snd = D (traceOnStableSubspace (precompositionAlgHom p Γ) (ContinuousTwistedCocycles ψ) (single k 1) - traceOnStableSubspace (precompositionAlgHom p Γ) (TwistedCoboundaries ψ) (single k 1)) := by
  have ub := ub_of_uv hQ u
  have t1 y : (θ y).fst = ψ y := by rw [hθ]; rfl
  have t2 y : (θ y).snd = ψ y * f y := by rw [hθ]; rfl
  obtain ⟨ev, ce, he⟩ := (t_conj_range_of_uv foxVectorStatement_holds p2 hQ u).2.2.1 (θ.comp (Subgroup.subtype ⊤)) (((c.prodMk (c.mul cf)).congr fun y => (hθ y).symm).comp continuous_subtype_val)
  replace he : ev.toMonoidHom.comp χ = θ := MonoidHom.ext fun y => DFunLike.congr_fun he ⟨y, trivial⟩
  have he' y : ev (χ y) = θ y := DFunLike.congr_fun he y
  obtain ⟨i, hi⟩ : ∃ i, ψ (x i) - 1 ≠ 0 := not_forall.1 fun z => n (MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ ub ψ.ker (isClosed_eq c continuous_const) fun i => sub_eq_zero.1 (z i)))
  have xi : (ev (.X i)).fst = ψ (x i) - 1 := by rw [← t1, ← he', u.2.2.2]; simp
  obtain ⟨t, ht⟩ := exists_series_trace_eq_of_characterPreserving p2 hQ u H ((forall_mem_iff_forall_mulOpposite e).1 (fun _ => id) k)
  have h1 := ht _ ev ce ⟨i, TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (xi ▸ hi.isUnit)⟩
  have h2 := ht _ ((TrivSqZeroExt.fstHom ℂ_[p] _ _).toRingHom.comp ev) (continuous_fst.comp ce) ⟨i, (xi.trans_ne hi).isUnit⟩
  rw [he] at h1
  rw [show MonoidHom.comp _ χ = ψ from MonoidHom.ext fun y => (congrArg TrivSqZeroExt.fst (he' y)).trans (t1 y)] at h2
  obtain ⟨A, a1, a2⟩ := h1
  obtain ⟨A', b1, b2⟩ := h2
  refine ⟨A, a1, ?_⟩
  rw [← trace_quotient_eq_traceOnStableSubspace_sub ((stable_iff_isStableUnderAlgebra e _).1 (st_bc_of_hbN H c)).2.2 ((stable_iff_isStableUnderAlgebra e _).1 (stable_cocycles_of_characterPreserving H c)).2.2 (bc_le_zc_of_continuous c) (g := ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)).mkQ) (mkQ_surjective _) (fun _ => Quotient.mk_eq_zero _) (a := A') fun z => by
    obtain ⟨w, v, r⟩ := b1 z
    exact r.trans (congrArg _ (Subtype.ext (v.trans (precompositionAlgHom_single_one k _).symm))), a2, b2]
  have : FirstCountableTopology (SurfacePowerSeriesRing p h) := inferInstanceAs (FirstCountableTopology (_ → ℤ_[p]))
  obtain ⟨r, v, w⟩ := mem_closure_iff_seq_limit.1 (denseRange_linearCombination_character ub t)
  choose z hz using v
  have q j : ev (r j) = (z j).sum fun y t => t • θ y := by simp [← hz, Finsupp.linearCombination_apply, Finsupp.sum, he']
  exact (d.2 z _ _ ((((continuous_fst.comp ce).tendsto t).comp w).congr fun j => (congrArg TrivSqZeroExt.fst (q j)).trans (by simp [Finsupp.sum, TrivSqZeroExt.fst_sum, t1]))
    ((((continuous_snd.comp ce).tendsto t).comp w).congr fun j => (congrArg TrivSqZeroExt.snd (q j)).trans (by simp [Finsupp.sum, TrivSqZeroExt.snd_sum, t2]))).symm
theorem stepsDeterminedByTraces_holds : StepsDeterminedByTraces := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le o K l ψ S' S c n s
  have H := (eventually_commutator_of_eventually p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le o).1 K l
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U o
  obtain ⟨_, fd⟩ := h3_fd (fv_holds₂ (ub_of_uv hQ u))
  generalize rs K U = N at *
  obtain ⟨Γ, e, -⟩ := id H
  have := (fd ψ).1
  refine ⟨fun ω T' T _ t => ?_, fun f m D d => ?_⟩
  · have := (fd ω).1
    choose L hL using exists_linearMap_eq_traceOnStableSubspace (precompositionAlgHom p Γ)
    rw [annihilator_eq_iff_subquotientAnnihilator_eq e, subquotientAnnihilator_eq_iff_trace_eq (stable_iff_isStableUnderAlgebra e) (stable_iff_isStableUnderAlgebra e) s t, forall_mem_iff_forall_mulOpposite e]
    simp only [step_trace_eq_traceOnStableSubspace_sub e s, step_trace_eq_traceOnStableSubspace_sub e t, hL]
    refine ⟨fun h k => h _, fun h y => ?_⟩
    induction y using induction_linear with
    | zero => simp
    | add _ _ v w => simp only [map_add]; linear_combination v + w
    | single k r => rw [← mul_one r, ← smul_eq_mul, ← smul_single]; simp only [map_smul, smul_eq_mul]; linear_combination r * h k
  obtain ⟨cf, hf⟩ := mem_Zc_iff_continuous_cocycle.1 m
  exact Kw_iff_derivative_subquotient_trace_eq_zero e (st_bc_of_hbN H c) (stable_cocycles_of_characterPreserving H c) s d (θ := ⟨⟨fun y => ⟨ψ y, ψ y * f y⟩, TrivSqZeroExt.ext ψ.map_one (by simp [twistedCocycle_one hf])⟩, fun y z => TrivSqZeroExt.ext (ψ.map_mul y z) (by
    rw [DualNumber.snd_mul]; simp [hf]; ring)⟩) (fun _ => rfl) (derivative_trace_cocycles_sub_coboundaries p2 hQ u H e c n cf d fun _ => rfl)
end ProPGrothendieck.VirtuallySolubleAction
