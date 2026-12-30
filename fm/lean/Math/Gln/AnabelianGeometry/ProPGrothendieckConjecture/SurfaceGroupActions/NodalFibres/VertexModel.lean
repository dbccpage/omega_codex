import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.NormaliserFiniteConjugates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.InertiaGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.SeparatingFunction

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem marked_group_exists_commutator_ne_one {F : Type} [Group F] [TopologicalSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (h : CuspedSurfaceGroupWeights.MarkSys p α β x) : ∃ u v : F, u * v * u⁻¹ * v⁻¹ ≠ 1 := by
  by_contra c
  push Not at c
  have key : ∀ (t : F →* heisenbergModP p) u v, t u = ⟨1, 0, 0⟩ → t v = ⟨0, 1, 0⟩ → False := fun t u v a b => heisenbergModP_generators_not_commute p (by
    rw [← a, ← b, ← map_mul, ← map_mul, mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 (c u v))])
  obtain ⟨h1, h2, -, h4⟩ := h
  have ex : ∀ m (e : n = m + 1) (a b : Fin g → heisenbergModP p) (r : Fin m → heisenbergModP p), ∃ t : F →* heisenbergModP p, (∀ i, t (α i) = a i) ∧ (∀ i, t (β i) = b i) ∧ ∀ i, ∃ u, t u = r i := by
    rintro m rfl a b r
    obtain ⟨t, ⟨-, t1, t2, t3⟩, -⟩ := h4 _ (heisenbergModP_isPGroup p) a b
      (Fin.cons ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod⁻¹ * (List.ofFn r).prod⁻¹) r) (by simp [CuspedSurfaceGroupWeights.rel, List.ofFn_succ])
    exact ⟨t, t1, t2, fun i => ⟨_, t3 i.succ⟩⟩
  rcases g with _ | g
  · obtain ⟨t, -, -, a⟩ := ex (n - 3 + 2) (by omega) 1 1 (Fin.cons ⟨1, 0, 0⟩ fun _ => ⟨0, 1, 0⟩)
    obtain ⟨u, b⟩ := a 0
    obtain ⟨v, d⟩ := a (Fin.succ 0)
    exact key t u v b d
  · obtain ⟨t, a, b, -⟩ := ex (n - 1) (by omega) (fun _ => ⟨1, 0, 0⟩) (fun _ => ⟨0, 1, 0⟩) 1
    exact key t _ _ (a 0) (b 0)
theorem inertia_iff_smul_eq_of_fixes_constants {X : ClosedCurveField p} {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {s : X.Au} (hs : ∀ a, s (X.c a) = X.c a) : (∀ x ∈ V, V.valuation (s x - x) < 1) ↔ s • V = V := by
  refine ⟨fun h => smul_valuationSubring_eq_iff₂.2 fun x => ⟨fun m => ?_, fun m => ?_⟩, fun h x m => ?_⟩
  · by_contra n
    have a : V.valuation x⁻¹ < 1 := Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr (by rwa [inv_inv]))
    have b := V.valuation.map_add_lt (h _ (inv_mem_and_ev_inv_eq_zero_of_notMem v n).1) a
    rw [sub_add_cancel, Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, map_inv₀, inv_inv] at b
    exact b.elim (fun z => n (by rw [show x = 0 by simpa using z]; exact zero_mem _)) (· m)
  · simpa using add_mem ((V.valuation_le_one_iff _).1 (h x m).le) m
  · have a := valuation_sub_placeValue_lt_one v m
    have b := (valuation_smul_apply_lt_one_iff (s := s)).2 a
    rw [h, map_sub, hs] at b
    simpa using V.valuation.map_sub_lt b a
section
variable {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g)
def vertexGroupMap (w : Fin (S.r + 1)) : S.X.PointwiseFixingSubgroup (S.M w) →* Y.Q := MonoidHom.mk' (fun s => S.π w s) fun a b => S.mul w _ a.2 _ b.2
theorem mark_inertia_iff_mem_cyclic (b : Fin S.k × Bool) (r : S.X.PointwiseFixingSubgroup (S.M (S.vx b))) (q : Y.Q) :
    (∃ s : S.X.PointwiseFixingSubgroup (S.M (S.vx b)), s.1 • r.1 • S.P b = r.1 • S.P b ∧ vertexGroupMap S _ s = q) ↔ q ∈ Cyc (vertexGroupMap S _ r * S.y b (.ofAdd 1) * (vertexGroupMap S _ r)⁻¹) := by
  have i := (NodalCurveReduction.ine p Y.Q Y.g S b Y.pro).2
  have yc := (S.marking₂ b).2.1
  constructor
  · rintro ⟨s, a, rfl⟩
    obtain ⟨z, hz⟩ := (i (vertexGroupMap S _ (r⁻¹ * s * r))).1 ⟨_, (r⁻¹ * s * r).2, by simp [mul_smul, a], rfl⟩
    have := MarkedGraphOfGroups.power_mem_aux (MarkedGraphOfGroups.padicPower_conj (vertexGroupMap S _ r) (p := p) (u := z.toAdd) ⟨S.y b, yc, rfl, hz⟩)
    simpa [mul_assoc] using this
  · intro h
    obtain ⟨u, hu⟩ := MarkedGraphOfGroups.exists_padicPower_of_mem_cyc (sg_tp_generators Y).2.1 h
    obtain rfl := MarkedGraphOfGroups.padicPower_unique hu (MarkedGraphOfGroups.padicPower_conj (vertexGroupMap S _ r) ⟨S.y b, yc, rfl, rfl⟩)
    obtain ⟨s, m, a, e⟩ := (i _).2 ⟨.ofAdd u, rfl⟩
    exact ⟨r * ⟨s, m⟩ * r⁻¹, by simp [mul_smul, a], by rw [map_mul, map_mul, map_inv, ← e]; rfl⟩
theorem exists_pl_not_mk (w : Fin (S.r + 1)) : ∃ V, IsPlaceTrivialOnConstants ℚ_[p] V ∧ ¬ S.IsMarkedPlaceAtVertex w V := by
  obtain ⟨z, hz⟩ := S.fin.1.exists_notMem
  obtain ⟨V, a⟩ := PP_singleton_nonempty S.tr z
  refine ⟨V, a.1, ?_⟩
  rintro ⟨b, -, s, m, rfl⟩
  have := smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 m _ (S.curveCondition w).1, fun c => mem_Fx_iff_forall_apply_eq.1 m _ ((S.M w).algebraMap_mem c)⟩) (S.marking₂ b).1
  exact hz ((show _ = z from a.2.2) ▸ this.2.2)
end
section
variable {X : ClosedCurveField p} {k : IntermediateField ℚ_[p] (Qb p)} (M : IntermediateField k X.Ω)
theorem isAlgebraic_iff_mem_constants₂ {x : X.Ω} : IsAlgebraic k x ↔ x ∈ X.ConstantField₃ :=
  ⟨fun h => isAlgebraic_Qb_iff_mem_Cs.1 (h.tower_top _), fun ⟨a, h⟩ => h ▸ (Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap⟩
theorem pl_iff_pl_padic₃ {V : X.ValuationRings} : IsPlaceTrivialOnConstants k V ↔ IsPlaceTrivialOnConstants ℚ_[p] V := by simp only [IsPlaceTrivialOnConstants, isAlgebraic_padic_iff_mem_Cs, isAlgebraic_iff_mem_constants₂]
def automorphismRestrictScalars : (X.Ω ≃ₐ[M] X.Ω) →* X.Au where
  toFun γ := { γ.toRingEquiv with commutes' := fun a => (by
      have : algebraMap ℚ_[p] X.Ω a = algebraMap k X.Ω (algebraMap ℚ_[p] k a) := by
        rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω, IsScalarTower.algebraMap_apply k (Qb p) X.Ω]; rfl
      rw [this]; exact γ.commutes (algebraMap k M _)) }
  map_one' := rfl
  map_mul' _ _ := rfl
theorem automorphismRestrictScalars_mem_fx (γ : X.Ω ≃ₐ[M] X.Ω) : automorphismRestrictScalars M γ ∈ X.PointwiseFixingSubgroup M := mem_Fx_iff_forall_apply_eq.2 fun z hz => γ.commutes ⟨z, hz⟩
theorem mem_geometric_iff_fixes_constants {γ : X.Ω ≃ₐ[M] X.Ω} : γ ∈ ProPGrothendieck.Ge M ↔ ∀ a, γ (X.c a) = X.c a := by
  rw [ProPGrothendieck.Ge, _root_.mem_fixingSubgroup_iff]
  simp only [Set.mem_ofPred_eq, isAlgebraic_iff_mem_constants₂]
  exact Set.forall_mem_range
def geometricGroupFixingEquiv : ProPGrothendieck.Ge M ≃* X.PointwiseFixingSubgroup (adjoin (Qb p) (M : Set X.Ω)) where
  toFun γ := ⟨automorphismRestrictScalars M γ, mem_Fx_iff_forall_apply_eq.2 ((IntermediateField.mem_fixingSubgroup_iff _ _).1
    ((mem_fixingSubgroup_adjoin_iff _ { γ.1.toRingEquiv with commutes' := (mem_geometric_iff_fixes_constants M).1 γ.2 }).2 fun z hz => γ.1.commutes ⟨z, hz⟩))⟩
  invFun s := ⟨{ s.1.toRingEquiv with commutes' := fun z => mem_Fx_iff_forall_apply_eq.1 s.2 z (subset_adjoin _ _ z.2) }, (mem_geometric_iff_fixes_constants M).2 fun a => mem_Fx_iff_forall_apply_eq.1 s.2 _ (IntermediateField.algebraMap_mem _ a)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem isOpen_geometric_subgroup_iff [IsGalois M X.Ω] (N : Subgroup (ProPGrothendieck.Ge M)) : IsOpen (N : Set (ProPGrothendieck.Ge M)) ↔ ∃ T : Set X.Ω, T.Finite ∧ ∀ s : ProPGrothendieck.Ge M, (∀ x ∈ T, s.1 x = x) → s ∈ N := by
  constructor
  · intro h
    obtain ⟨U, o, e⟩ := isOpen_induced_iff.1 h
    obtain ⟨E, d, h⟩ := (krullTopology_mem_nhds_one_iff M X.Ω _).1 (o.mem_nhds (e.ge N.one_mem))
    obtain ⟨T, rfl⟩ := E.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
    exact ⟨T, T.finite_toSet, fun s hs => e.le (h ((mem_fixingSubgroup_adjoin_iff _ _).2 hs))⟩
  · rintro ⟨T, f, h⟩
    exact N.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (((isOpen_setOf_fixes_of_finite f).preimage continuous_subtype_val).mem_nhds fun _ _ => rfl) h)
end
def V1 : Prop := SurfaceActionWeightCriterion.AA fun p _ _ Z A => ∀ S w, Z.IsVertexArithmeticGroupNearOne A S → ∃ (k : IntermediateField ℚ_[p] (Qb p)) (M : IntermediateField k S.X.Ω), FiniteDimensional ℚ_[p] k ∧ Cv M ∅ ∧
  adjoin (Qb p) (M : Set S.X.Ω) = S.M w ∧ ∀ s ∈ S.X.PointwiseFixingSubgroup M, (∀ V, S.IsMarkedPlaceAtVertex w V → S.IsMarkedPlaceAtVertex w (s • V)) ∧ ∃ e ∈ A, Z.pr e = S.X.res s ∧ ∀ γ ∈ S.X.PointwiseFixingSubgroup (S.M w), S.π w (s * γ * s⁻¹) = Z.κ e (S.π w γ)
theorem vertexCurve_V0 (h : V1) : V0 := fun p _ Y Z A l S w a => let ⟨k, M, b⟩ := h p Y Z A l S w a; ⟨k, inferInstance, inferInstance, M, b⟩
end ProPGrothendieck.NodalFibres
