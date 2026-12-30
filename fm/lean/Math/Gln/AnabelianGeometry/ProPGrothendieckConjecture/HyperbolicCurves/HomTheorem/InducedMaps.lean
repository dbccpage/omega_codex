import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.ArithmeticGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {M L L' : IntermediateField (Qb p) X'.Ω} {Q R R' : Type} [Group Q] [TopologicalSpace Q] [Group R] [TopologicalSpace R] [Group R'] [TopologicalSpace R']
theorem th_fix [Algebra.IsAlgebraic M X'.Ω] {z : X'.Ω} (h : ∀ u : ProPGrothendieck.Ge M, u.1 z = z) : z ∈ M := by
  have := AbsoluteGenusZero.isGalois_of_isAlgebraic₂ (M := M)
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) z).2 fun f => h ⟨f, AbsoluteGenusZero.algEquiv_mem_geometricGroup f⟩
  exact y.2
theorem continuousHom_comp_of_map_mul {O : Subgroup Q} {O' : Subgroup R} {l : R → ℂ_[p]} {q : Q → R} (z : NodalCurveWithGroup.IsCharacterCocyclePair O' 1 l) (c : ContinuousOn q O) (a : ∀ x ∈ O, ∀ y ∈ O, q (x * y) = q x * q y)
    (m : ∀ x ∈ O, q x ∈ O') : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l ∘ q) :=
  ⟨continuousOn_const, z.2.1.comp c m, rfl, fun x h y k => ⟨(mul_one _).symm, (congrArg l (a x h y k)).trans (z.2.2.2 _ (m x h) _ (m y k)).2⟩⟩
theorem th_ext {O : Subgroup Q} {ψ : O → ℂ_[p]} : (Continuous ψ ∧ ∀ a b, ψ (a * b) = ψ a + ψ b) ↔ ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ ψ = fun u : O => l u := by
  refine ⟨fun ⟨c, a⟩ => ?_, ?_⟩
  · have e : ∀ u : O, Function.extend Subtype.val ψ 0 u.1 = ψ u := Subtype.val_injective.extend_apply ψ 0
    refine ⟨Function.extend Subtype.val ψ 0, ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 (c.congr fun u => (e u).symm), rfl, fun x h y k => ⟨(mul_one _).symm, ?_⟩⟩, funext fun u => (e u).symm⟩
    rw [Pi.one_apply, one_mul]
    exact (e (⟨x, h⟩ * ⟨y, k⟩)).trans ((a _ _).trans (congrArg₂ _ (e ⟨x, h⟩).symm (e ⟨y, k⟩).symm))
  · rintro ⟨l, z, rfl⟩
    exact ⟨z.2.1.domRestrict, fun a b => by simpa using (z.2.2.2 _ a.2 _ b.2).2⟩
theorem th_fz {k : ProPGrothendieck.Ge M →* Q} {O : Subgroup Q} {ψ} (h : ψ ∈ HodgeTateWeightZeroPart p k O) : Continuous ψ ∧ ∀ a b, ψ (a * b) = ψ a + ψ b :=
  Submodule.span_induction (fun _ h => ⟨h.1, h.2.1⟩) ⟨continuous_const, by simp⟩ (fun _ _ _ _ a b => ⟨a.1.add b.1, fun x y => by simp [a.2, b.2, add_add_add_comm]⟩)
    (fun c _ _ a => ⟨a.1.const_smul c, fun x y => by simp [a.2, mul_add]⟩) h
variable {k : ProPGrothendieck.Ge M →* Q} {V V' : Subgroup Q} {k' : ProPGrothendieck.Ge L →* R} {k'' : ProPGrothendieck.Ge L' →* R'} {q : Q → R} {q' : Q → R'}
theorem th_rep (v : IsCompletedLevel k V k' q) {u : ProPGrothendieck.Ge M} (m : k u ∈ V) : ∃ u' : ProPGrothendieck.Ge L, (∀ z, u'.1 z = u.1 z) ∧ k' u' = q (k u) :=
  let ⟨w, e⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := L) u.1.toRingEquiv ((v.2.2.2 u).1.1 m)
  ⟨w, e, (v.2.2.2 u).2 w e⟩
theorem th_mul (s : Function.Surjective k) (v : IsCompletedLevel k V k' q) : ∀ a ∈ V, ∀ b ∈ V, q (a * b) = q a * q b := s.forall.2 fun a h => s.forall.2 fun b m => by
  obtain ⟨x, e, f⟩ := th_rep v h
  obtain ⟨y, e', f'⟩ := th_rep v m
  rw [← f, ← f', ← map_mul, ← map_mul]
  exact ((v.2.2.2 (a * b)).2 (x * y) fun z => (e (y.1 z)).trans (congrArg a.1 (e' z))).symm
theorem th_id (v : IsCompletedLevel k V k' q) {J J' : Subgroup X.Au} {π θ} (i : InducesGroupMap J π θ k) (h : ∀ s, s ∈ J' ↔ s ∈ J ∧ π s ∈ V) : InducesGroupMap J' (q ∘ π) θ k' := fun s m => by
  obtain ⟨a, b⟩ := (h s).1 m
  obtain ⟨u, e, f⟩ := i s a
  obtain ⟨w, e', f'⟩ := th_rep v (f ▸ b)
  exact ⟨w, fun x => (e x).trans (congrArg θ (e' x).symm), f'.trans (congrArg q f)⟩
theorem th_dn [T2Space R] (s : Function.Surjective k) (v : IsCompletedLevel k V k' q) (v' : IsCompletedLevel k V' k'' q') (le : V ≤ V') : ∃ w : R →* R', Continuous w ∧ ∀ a ∈ V, w (q a) = q' a := by
  have := v.2.1.1.2.2.2.1
  have := v'.2.1.1.2.2.2.1
  have l : L' ≤ L := fun z m => th_fix fun u => by
    obtain ⟨w, e⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := M) u.1.toRingEquiv fun x o => u.1.commutes ⟨x, v.1 o⟩
    exact (e z).symm.trans ((v'.2.2.2 w).1.1 (le ((v.2.2.2 w).1.2 fun x o => (e x).trans (u.1.commutes ⟨x, o⟩))) z m)
  obtain ⟨j, c, e, -⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup l
  obtain ⟨w, a, b⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker (C := ∅) v.2.1 (k''.comp j) (v'.2.1.2.1.comp c) fun n o => v'.2.1.2.2.2.ge (Subgroup.mem_sInf.2 fun U ⟨a, b, ⟨_, d⟩, f⟩ =>
    Subgroup.mem_sInf.1 o (U.comap j) ⟨a.comap _, b.preimage c, exists_eq_pow_of_dvd_prime_pow Fact.out (by rw [← d, Subgroup.index_comap]; exact U.relIndex_dvd_index_of_normal _),
      fun W x _ t i => f W x (Set.notMem_empty _) _ fun y o => by rw [e]; exact i y o⟩)
  refine ⟨w, a, s.forall.2 fun u m => ?_⟩
  obtain ⟨x, e', f⟩ := th_rep v m
  rw [← f, b]
  exact (v'.2.2.2 u).2 _ fun z => (e x z).trans (e' z)
theorem th_pre [IsTopologicalGroup Q] {V : OpenSubgroup Q} (c : ContinuousOn q V) (a : ∀ x ∈ V, ∀ y ∈ V, q (x * y) = q x * q y) (O : OpenSubgroup R) :
    ∃ W : OpenSubgroup Q, ∀ x, x ∈ W ↔ x ∈ V ∧ q x ∈ O := by
  let f : V.toSubgroup →* R := .mk' (fun x => q x) fun x y => a x x.2 y y.2
  have e : ∀ x, x ∈ (O.toSubgroup.comap f).map V.toSubgroup.subtype ↔ x ∈ V ∧ q x ∈ O := fun x => ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, m⟩, fun ⟨h, m⟩ => ⟨⟨x, h⟩, m, rfl⟩⟩
  exact ⟨⟨_, by convert c.isOpen_inter_preimage V.isOpen O.isOpen using 1; exact Set.ext e⟩, e⟩
omit [TopologicalSpace Q] [TopologicalSpace R] in
theorem th_geo [Algebra.IsAlgebraic M X'.Ω] {π : X'.Au → Q} (i : InducesGroupMap (X'.PointwiseFixingSubgroup M) π .refl k) (φ : Q →* R) (θ : X'.Ω ≃ₐ[Qb p] X'.Ω) :
    InducesGroupMap (X'.PointwiseFixingSubgroup M) (φ ∘ π) θ k' ↔ ∃ f : L →ₐ[Qb p] M, (∀ z : L, θ z = f z) ∧ ∀ (u : ProPGrothendieck.Ge M) (u' : ProPGrothendieck.Ge L), (∀ x, u.1 (θ x) = θ (u'.1 x)) → φ (k u) = k' u' := by
  have m : ∀ u : ProPGrothendieck.Ge M, restrictScalarsAut₂ u ∈ X'.PointwiseFixingSubgroup M := fun u => mem_Fx_iff_forall_apply_eq.2 fun x o => u.1.commutes ⟨x, o⟩
  refine ⟨fun h => ⟨(θ.toAlgHom.comp L.val).codRestrict M.toSubalgebra fun z => th_fix fun u => ?_, fun _ => rfl, fun u u' e => ?_⟩, fun ⟨f, a, b⟩ s o => ?_⟩
  · obtain ⟨w, e, -⟩ := h _ (m u)
    exact (e _).trans (congrArg θ (w.1.commutes z))
  · obtain ⟨w, a, b⟩ := h _ (m u)
    obtain ⟨x, c, d⟩ := i _ (m u)
    rw [show u' = w from Subtype.ext (AlgEquiv.ext fun z => θ.injective ((e z).symm.trans (a z))), b, Function.comp, ← d]
    exact congrArg (φ ∘ k) (Subtype.ext (AlgEquiv.ext c))
  · obtain ⟨x, c, d⟩ := i s o
    obtain ⟨w, e⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := L) ((θ.toRingEquiv.trans x.1.toRingEquiv).trans θ.symm.toRingEquiv) fun z o => θ.symm_apply_eq.2 (by
      show x.1 (θ z) = θ z
      rw [a ⟨z, o⟩]; exact x.1.commutes _)
    have e' : ∀ z, x.1 (θ z) = θ (w.1 z) := fun z => θ.symm_apply_eq.1 (e z).symm
    exact ⟨w, fun z => (c _).trans (e' z), (b x w e').symm.trans (congrArg φ d)⟩
end ProPGrothendieck.HyperbolicCurves
