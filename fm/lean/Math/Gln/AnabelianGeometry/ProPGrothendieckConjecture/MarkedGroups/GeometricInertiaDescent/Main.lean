import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.PointOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.HyperellipticGenus

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData EventuallyMatrixRelation)
theorem p0_of {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {r : Γ →* padicAbsGaloisGroup p} {B In}
    (P : isBasePointData r B In) (h : ∀ s, In s → r s = 1) : isBasePointData (.id (padicAbsGaloisGroup p)) ⊤ (· = 1) := by
  refine ⟨continuous_id, isClosed_univ, fun _ _ e => e, fun U m => mem_of_superset m fun t a => ⟨t, a, trivial, rfl⟩, fun E n _ _ _ _ _ _ π ρ cπ oπ c b ur => ?_⟩
  let E' : Subgroup (E × Γ) := (π.comp (.fst E Γ)).eqLocus (r.comp (.snd E Γ))
  have : CompactSpace E' := isCompact_iff_compactSpace.1 (isClosed_eq (cπ.comp continuous_fst) (P.cr.comp continuous_snd)).isCompact
  let f : E' →* E := (MonoidHom.fst E Γ).comp E'.subtype
  let q : E' →* Γ := (MonoidHom.snd E Γ).comp E'.subtype
  have cf : Continuous f := continuous_fst.comp continuous_subtype_val
  have cq : Continuous q := continuous_snd.comp continuous_subtype_val
  have k : ∀ x, r (q x) = π (f x) := fun x => x.2.symm
  have o : IsOpen (q.range : Set Γ) := by
    convert oπ.preimage P.cr using 1
    exact Set.ext fun s => ⟨fun ⟨x, e⟩ => ⟨f x, e ▸ (k x).symm⟩, fun ⟨e, a⟩ => ⟨⟨(e, s), a⟩, rfl⟩⟩
  have oq : IsOpenMap q := by
    have := q.rangeRestrict_surjective.compactSpace (cq.subtype_mk _)
    exact o.isOpenMap_subtype_val.comp (q.rangeRestrict.isOpenMap_of_sigmaCompact q.rangeRestrict_surjective (cq.subtype_mk _))
  have up : ∀ S R, EventuallyMatrixRelation (q ⁻¹' B) (r ∘ q) (ρ.comp f) R → EventuallyMatrixRelation S (MonoidHom.id _ ∘ π) ρ R := by
    rintro S R ⟨T, v⟩
    have := oq.image_mem_nhds v
    rw [map_one] at this
    refine ⟨T, ?_⟩
    filter_upwards [cπ.tendsto' 1 1 (map_one _) (P.nb _ this)]
    rintro e ⟨_, ⟨x, a, rfl⟩, m, z⟩ -
    have y := ur ((f x)⁻¹ * e) (by simp [← k, z])
    have y : ρ (f x) = ρ e := by simpa [← map_mul] using (congrArg (ρ (f x) * ·) y).symm
    have := a m
    simp only [Function.comp, MonoidHom.comp_apply, z, y] at this
    exact this
  obtain ⟨Θ, a1, a2, a3⟩ := P.fp E' n q (ρ.comp f) cq o (c.comp cf) (fun _ => b _) fun x m => ur _ ((k x).symm.trans (h _ m))
  refine ⟨Θ, up _ _ a1, fun w T e => up _ _ (a2 w T e), fun g Ξ ⟨T, v⟩ Φ l => a3 1 Ξ ⟨T, ?_⟩ Φ fun T θ u v => l T θ u fun A m => v A fun _ => m _⟩
  filter_upwards [cf.tendsto' 1 1 (map_one _) v] with x a _
  have := a trivial
  simp only [Function.comp, MonoidHom.comp_apply, k]
  exact this
theorem p0_holds : P0 := by
  intro p _ hp
  obtain ⟨Ω, _, _, _, F, -, -, -, cv, -⟩ := SurfaceActionWeightCriterion.curveWithInvolutionExists_holds ℚ_[p] 0
  obtain ⟨_, r, -, V, B, f1, f2, -, -, -, f6, -, f8, f9, f10, f11⟩ := SurfaceGroupOuterActions.C.fp_of SurfaceGroupOuterActions.wh_holds₂ p ℚ_[p] Ω F ∅ hp cv
  refine p0_of (r := r) (B := B) (In := (r · = 1)) ⟨f1, f8, fun _ _ e => e, f10, fun E n _ _ _ _ _ _ π ρ u v w x y => f11 E n π ρ u v w x fun W m e k => y e (f2.ge ?_)⟩ fun _ e => e
  refine (mem_fixingSubgroup_iff _).2 fun z (a : IsAlgebraic _ z) => sub_eq_zero.1 (by_contra fun n => ?_)
  have i : (π e z - z)⁻¹ ∈ W := m.1.2 _ ((a.algHom ((π e).restrictScalars ℚ_[p]).toAlgHom).sub a).inv
  have := mul_lt_one_of_lt_of_le (k z (m.1.2 z a)) (W.valuation_le_one ⟨_, i⟩)
  rw [← map_mul, mul_inv_cancel₀ (show π e z - z ≠ 0 from n), map_one] at this
  exact lt_irrefl _ this
theorem p0_member : ∃ Θ, EventuallyMatrixRelation Set.univ id (1 : padicAbsGaloisGroup 3 →* Matrix Unit Unit ℚ_[3]) (SurfaceGroupOuterActions.C.SenExponentialRelation Θ) :=
  ((p0_holds 3 (by decide)).fp _ Unit (.id _) 1 continuous_id (by simp) continuous_const (by simp) fun _ _ => rfl).imp fun _ h => h.1
end ProPGrothendieck.MarkedSurfaceGroups
