import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.WeakLimits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.SeparatingCharacter

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology FreeAbelianGroup Module Multiplicative Matrix
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {h k : ℕ}
section
variable {G : Type} [Group G] [TopologicalSpace G] (S : CuspidalExtension.ProPSurfaceGroup p h k G)
def freeGroupToMarkedGroup : FreeGroup (Fin h ⊕ Fin h ⊕ Fin k) →* G := FreeGroup.lift (Sum.elim S.a (Sum.elim S.b fun i => S.c i (ofAdd 1)))
theorem freeGroup_map_one_relator_presentation [Pf G] : isOneRelatorPresentation p (freeGroupToMarkedGroup S) (tmR h k) := by
  refine ⟨?_, ?_, S.pro, fun D _ _ d μ e => ?_⟩
  · have := S.dense
    rwa [Set.union_assoc, ← Set.Sum.elim_range, ← Set.Sum.elim_range, ← FreeGroup.range_lift_eq_closure] at this
  · simpa [tmR, freeGroupToMarkedGroup, CuspidalExtension.map_rel] using S.one
  · obtain ⟨t, ⟨a, b, c, d⟩, -⟩ := S.univ D d _ _ _ ((CuspidalExtension.map_rel _ _ _ μ).symm.trans e)
    exact ⟨t, a, FreeGroup.ext_hom _ _ (by rintro (i | i | i) <;> simp [freeGroupToMarkedGroup, b, c, d])⟩
end
variable {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {O : OpenSubgroup X.F} {W W' A : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W'] [Ring A] [Algebra ℂ_[p] A]
theorem isAdmissibleFunction_linearMap_comp [Module.Finite ℂ_[p] W'] {c : X.F → W} (a : IsAdmissibleFunction O c) (L : W →ₗ[ℂ_[p]] W') : IsAdmissibleFunction O (L ∘ c) :=
  ⟨inferInstance, a.2.imp fun _ s => ⟨s.1, fun l => s.2 (l ∘ₗ L)⟩⟩
theorem exists_tendsto_lift_dual_of_Am {κ α : Type} (U : Ultrafilter κ) (j : α → O) (a : κ → FreeAbelianGroup α) {c : X.F → W} (m : IsAdmissibleFunction O c) (l : Dual ℂ_[p] W) :
    ∃ t, Tendsto (fun z => lift (fun s => l (c (j s))) (a z)) U (𝓝 t) := by
  obtain ⟨-, S, sp, i⟩ := m
  have := i l
  rw [show (fun s => l (c (j s))) = fun s => (O : Set X.F).indicator (l ∘ c) (j s) from funext fun s => (Set.indicator_of_mem (j s).2 (l ∘ c)).symm]
  generalize (O : Set X.F).indicator (l ∘ c) = F at this
  induction this using Submodule.span_induction with
  | mem F o =>
    obtain ⟨f, o, rfl⟩ := o
    obtain ⟨b, hb⟩ := (isCompact_range (sp.2.1 f o).1).isBounded.exists_norm_le
    obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : ℚ_[p]) b).ultrafilter_le_nhds' (U.map fun z => lift (fun s => f (j s)) (a z)) (Filter.mem_map.2 (Filter.univ_mem' fun z =>
      mem_closedBall_zero_iff.2 (freeAbelianGroup_hom_mem_of_of_mem (tmB b ((norm_nonneg _).trans (hb _ ⟨1, rfl⟩))) _ (fun s => by rw [lift_apply_of]; exact hb _ ⟨_, rfl⟩) (a z))))
    exact ⟨_, (((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto t).comp ht).congr fun z => map_freeAbelianGroup_lift (algebraMap ℚ_[p] ℂ_[p]) _ _⟩
  | zero => exact ⟨0, tendsto_const_nhds.congr fun z => (freeAbelianGroup_hom_mem_of_of_mem ⊥ _ (fun s => lift_apply_of _ s) (a z)).symm⟩
  | add _ _ _ _ u v => exact ⟨_, (u.choose_spec.add v.choose_spec).congr fun z => (lift_add_apply _ _ _).symm⟩
  | smul t _ _ u => exact ⟨_, (u.choose_spec.const_mul t).congr fun z => map_freeAbelianGroup_lift (AddMonoidHom.mulLeft t) _ _⟩
def monoidHomOfRh {ρ : X.F → A} (r : IsAdmissibleRepresentation₂ O ρ) : O →* A := ⟨⟨fun y => ρ y, r.2.1⟩, fun x y => r.2.2 x x.2 y y.2⟩
theorem continuous_dual_of_isAdmissibleFunction (k3 : K3) (p2 : p ≠ 2) {c : X.F → W} (a : IsAdmissibleFunction O c) (l : Dual ℂ_[p] W) : Continuous fun y : O => l (c y) :=
  continuousOn_iff_continuous_domRestrict.1 (((k3 p g n X O p2 W W ℂ_[p] c c).2 a).2.2.2.1 l)
open TrivSqZeroExt LinearMap in
theorem exists_isAdmissibleCocycle_extending_freeGroup (k3 : K3) (re : RepresentationsFromValues) (p2 : p ≠ 2) [Module.Finite ℂ_[p] W] (S : CuspidalExtension.ProPSurfaceGroup p h k O) {ρ : X.F → End ℂ_[p] W} (r : IsAdmissibleRepresentation₂ O ρ) (c : FreeGroup (Fin h ⊕ Fin h ⊕ Fin k) → W)
    (c1 : ∀ s t, c (s * t) = c s + ρ (freeGroupToMarkedGroup S s) (c t)) (c2 : c (tmR h k) = 0) : ∃ d, IsAdmissibleCocycle O ρ d ∧ ∀ i, d (freeGroupToMarkedGroup S (.of i)) = c (.of i) := by
  have := CuspidalExtension.profinite_openSubgroup O
  let Φ := prodMapAlgHom ℂ_[p] W ℂ_[p]
  have K := k3 p g n X O p2 _ _ (End ℂ_[p] ℂ_[p]) ρ fun _ => (1 : End ℂ_[p] ℂ_[p])
  have r0 : IsAdmissibleRepresentation₂ O fun y => Φ (ρ y, 1) := ⟨isAdmissibleFunction_linearMap_comp ((K.2 r.1).2.2.2.2 (K.1 _ (.inl (.const _)))).1 Φ.toLinearMap, by beta_reduce; rw [r.2.1]; exact map_one Φ,
    fun x a y b => by beta_reduce; rw [← map_mul, r.2.2 x a y b, Prod.mk_mul_mk, one_mul]⟩
  let ν : W → End ℂ_[p] (W × ℂ_[p]) := fun ξ => LinearMap.inl _ _ _ ∘ₗ toSpanSingleton _ _ ξ ∘ₗ LinearMap.snd _ _ _
  have c0 : c 1 = 0 := isTwistedCocycle_apply_one (φ := (monoidHomOfRh r).comp (freeGroupToMarkedGroup S)) c1
  have ν0 : ν 0 = 0 := LinearMap.ext fun z => by simp [ν]
  let u : FreeGroup (Fin h ⊕ Fin h ⊕ Fin k) →* DualNumber (End ℂ_[p] (W × ℂ_[p])) := ⟨⟨fun s => (monoidHomOfRh r0 (freeGroupToMarkedGroup S s), ν (c s)), by rw [map_one, map_one, c0, ν0]; rfl⟩, fun s t =>
    TrivSqZeroExt.ext (map_mul ((monoidHomOfRh r0).comp (freeGroupToMarkedGroup S)) s t) (by
      rw [DualNumber.snd_mul]
      refine LinearMap.ext fun z => Prod.ext ?_ ?_
      · change z.2 • c (s * t) = ρ (freeGroupToMarkedGroup S s) (z.2 • c t) + z.2 • c s
        rw [c1, map_smul, smul_add, add_comm]
      · exact (add_zero _).symm)⟩
  have : Module.Finite ℂ_[p] (DualNumber (End ℂ_[p] (W × ℂ_[p]))) := Module.Finite.prod (R := ℂ_[p]) (M := End ℂ_[p] (W × ℂ_[p])) (N := End ℂ_[p] (W × ℂ_[p]))
  obtain ⟨σ, s1, s2, s3, s4⟩ := re p g n X O p2 h k S _ _ (fstHom ℂ_[p] (End ℂ_[p] (W × ℂ_[p])) (End ℂ_[p] (W × ℂ_[p]))) _ _ _ _ ⟨2, by
      rw [Submodule.pow_succ, Submodule.pow_one]
      refine le_bot_iff.1 (Submodule.mul_le.2 fun a ha b hb => TrivSqZeroExt.ext ?_ ?_)
      · rw [fst_mul, show a.fst = 0 from ha, zero_mul]; rfl
      · rw [DualNumber.snd_mul, show a.fst = 0 from ha, show b.fst = 0 from hb, zero_mul, mul_zero, add_zero]; rfl⟩ r0
    ((CuspidalExtension.map_rel _ _ _ u.toHomUnits).symm.trans (Units.ext (show (monoidHomOfRh r0 (freeGroupToMarkedGroup S (tmR h k)), ν (c (tmR h k))) = (1, 0) by rw [(freeGroup_map_one_relator_presentation S).2.1, map_one, c2, ν0])))
    (fun i => ⟨congrArg (monoidHomOfRh r0) FreeGroup.lift_apply_of, congrArg (monoidHomOfRh r0) FreeGroup.lift_apply_of⟩) fun i => congrArg (monoidHomOfRh r0) FreeGroup.lift_apply_of
  refine ⟨_, ⟨isAdmissibleFunction_linearMap_comp s1.1 (LinearMap.fst _ _ _ ∘ₗ applyₗ (0, 1) ∘ₗ LinearMap.snd ℂ_[p] (End ℂ_[p] (W × ℂ_[p])) (End ℂ_[p] (W × ℂ_[p]))), fun x a y b => ?_⟩, fun i => ?_⟩
  · change ((σ (x * y)).snd (0, 1)).1 = ((σ x).snd (0, 1)).1 + ρ x ((σ y).snd (0, 1)).1
    rw [s1.2.2 x a y b, DualNumber.snd_mul, show (σ x).fst = _ from s2 x a, show (σ y).fst = _ from s2 y b, add_comm]
    change ((σ x).snd (ρ y 0, 1)).1 + _ = _
    rw [map_zero]; rfl
  · have : σ (freeGroupToMarkedGroup S (.of i)) = u (.of i) := by
      rw [freeGroupToMarkedGroup, FreeGroup.lift_apply_of]
      rcases i with i | i | i
      exacts [(s3 i).1, (s3 i).2, s4 i]
    change ((σ (freeGroupToMarkedGroup S (.of i))).snd (0, 1)).1 = _
    rw [this]
    exact one_smul _ _
theorem existsUnique_coordinates_mod_boundary (k3 : K3) (re : RepresentationsFromValues) (p2 : p ≠ 2) (S : CuspidalExtension.ProPSurfaceGroup p h k O) {D} (hD : tmF D) {v : X.F → X.F} {v' : O →* O} (vv : ∀ y, (v' y).1 = v y) (vc : Continuous v') {κ : Type} {U : Ultrafilter κ} {w : κ → _ → FreeGroup (Fin h ⊕ Fin h ⊕ Fin k)} {μ : κ → _}
    (h1 : ∀ i, Tendsto (fun z => freeGroupToMarkedGroup S (w z i)) U (𝓝 (v' (freeGroupToMarkedGroup S (.of i))))) (h2 : ∀ f : O → ℂ_[p], Continuous f → ∀ j, Tendsto (fun z => lift (f ∘ freeGroupToMarkedGroup S) (D (FreeGroup.lift (w z) (tmR h k)) j - μ z * D (tmR h k) j)) U (𝓝 0))
    {B : Type} [CommRing B] [Algebra ℂ_[p] B] {m : ℕ} {ρ : X.F → Matrix (Fin m) (Fin m) B} (r : IsAdmissibleRepresentation₂ O ρ) (hv : ∀ y ∈ O, ρ (v y) = ρ y) {a b} (ne : a ≠ b) (ua : IsUnit (ρ (freeGroupToMarkedGroup S (.of a)) - 1))
    (ub : IsUnit (lift (fun s => ρ (freeGroupToMarkedGroup S s)) (D (tmR h k) b))) : ∃ (N : ℕ) (c : Fin N → X.F → Fin m → B) (J : Matrix (Fin N) (Fin N) B), (∀ i, IsAdmissibleCocycle O (mv ρ) (c i) ∧ Bd O (mv ρ) (c i ∘ v - ∑ k, J k i • c k)) ∧
      (∀ l : Dual ℂ_[p] B, Tendsto (fun z => lift (fun s => l (ρ (freeGroupToMarkedGroup S s)).trace) (∑ i, D (w z i) i - μ z - 1)) U (𝓝 (l J.trace))) ∧
      ∀ d : X.F → Fin m → B, (∀ l : Dual ℂ_[p] _, Continuous fun y : O => l (d y)) → (∀ x ∈ O, ∀ y ∈ O, d (x * y) = d x + mv ρ x (d y)) → ∃! a : Fin N → B, Bd O (mv ρ) (d - ∑ k, a k • c k) := by
  have := CuspidalExtension.profinite_openSubgroup O
  have := r.1.1
  let τ := (toLinAlgEquiv' (R := B) (n := Fin m)).restrictScalars ℂ_[p]
  have : Module.Finite ℂ_[p] (End B (Fin m → B)) := .equiv τ.toLinearEquiv
  have : Module.Finite ℂ_[p] (Fin m → B) := .of_injective (diagonalLinearMap (Fin m) ℂ_[p] B) diagonal_injective
  have r1 : IsAdmissibleRepresentation₂ O (τ ∘ ρ) := ⟨isAdmissibleFunction_linearMap_comp r.1 τ.toLinearMap, (congrArg τ r.2.1).trans (map_one τ), fun x a y b => (congrArg τ (r.2.2 x a y b)).trans (map_mul τ _ _)⟩
  have r2 : IsAdmissibleRepresentation₂ O (mv ρ) := ⟨isAdmissibleFunction_linearMap_comp r1.1 (LinearMap.restrictScalarsₗ ℂ_[p] B _ _ ℂ_[p]), congrArg (LinearMap.restrictScalars ℂ_[p]) r1.2.1, fun x a y b => congrArg (LinearMap.restrictScalars ℂ_[p]) (r1.2.2 x a y b)⟩
  have P := freeGroup_map_one_relator_presentation S
  have hc := continuous_dual_of_isAdmissibleFunction k3 p2 r1.1
  have hv' : ∀ y, monoidHomOfRh r1 (v' y) = monoidHomOfRh r1 y := fun y => congrArg τ ((congrArg ρ (vv y)).trans (hv y y.2))
  obtain ⟨J, ν, j1, j2, j3⟩ := exists_jacobian_cocycle_on_generators hD h1 h2 (ρ := monoidHomOfRh r1) hc hv' fun a l => exists_tendsto_lift_dual_of_Am U _ a r1.1 l
  obtain ⟨N, c, K, c1, c2, c3⟩ := existsUnique_coordinates_of_cocycle hD P.1 P.2.1 (j := Subtype.val) vv vc hc hv' j2 j3 ne (by have := ua.map τ; rwa [map_sub, map_one] at this) (by have := ub.map τ; rwa [map_freeAbelianGroup_lift] at this)
    (Q := IsAdmissibleCocycle O (mv ρ)) (fun d q => ⟨continuous_dual_of_isAdmissibleFunction k3 p2 q.1, fun s t => q.2 s s.2 t t.2⟩) (fun c e => exists_isAdmissibleCocycle_extending_freeGroup k3 re p2 S r2 c e) (E := Bd O (mv ρ)) fun d => exists_congr fun y => ⟨fun t z => t z z.2, fun t z s => t ⟨z, s⟩⟩
  refine ⟨N, c, K, c1, fun l => ?_, fun d x y => c3 d x fun s t => y s s.2 t t.2⟩
  have := j1 (l ∘ₗ (LinearMap.trace B _).restrictScalars _)
  simp only [map_freeAbelianGroup_lift] at this
  rw [c2, show (fun s => l (ρ (freeGroupToMarkedGroup S s)).trace) = (l ∘ₗ (LinearMap.trace B _).restrictScalars _) ∘ (monoidHomOfRh r1).comp (freeGroupToMarkedGroup S) from funext fun s => congrArg l (trace_toLin'_eq _).symm]
  exact this
end ProPGrothendieck.IR.J2
