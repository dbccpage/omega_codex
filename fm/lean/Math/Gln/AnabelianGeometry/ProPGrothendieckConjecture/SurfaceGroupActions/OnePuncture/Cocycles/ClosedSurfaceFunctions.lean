import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.CuspLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem traceVanishingOfRigid_holds : SurfaceGroupOuterActions.PowerTraceOfRigid :=
  have rp := rp_of_an an_holds₂
  have gr := wordGrading_of an_holds₂ (li_of_an an_holds₂)
  uu_of_an_of_se_of_lo_of_ob an_holds₂ se_holds₂ inertiaRepresentationBound_holds (ob_of_an_of_go an_holds₂ (unboundedOrbitRank_of_triangularFamily an_holds₂ (li_of_an an_holds₂) rp (ar_of_rp_of_co_of_ld rp (repDeformation_co gr (repDeformation_n1 an_holds₂ rp gr (ns_of_an_of_rp_of_gr an_holds₂ rp gr))) (ld_of_an_of_rp an_holds₂ rp)) (repDeformation_id an_holds₂ rp) (familyThickening_of rp) (yf_of_rp rp)))
theorem eigenvalue_int_of_closed_surface_function {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureFrame X) {H : Subgroup (padicInertiaSubgroup p)} {s : H →* X.E} {Θ Ξ T} (a : IsInertiaSectionWithSenOperators₂ s Θ) (b : SurfaceGroupOuterActions.IsInertiaSectionWithSenOperators (M.ψ.comp s) Ξ) (r : SurfaceGroupOuterActions.IsRigidFamily₂ Ξ) (op : IsOperatorOfFamily Θ T)
    {V : Subgroup M.C.Q} (o : IsOpen (V : Set M.C.Q)) {c} {f : M.C.F} (pf : SurfaceGroupOuterActions.IsKilledByAugmentationPower V c f) (h : ∀ y ∉ V, f y = 0) (n : f ≠ 0) (z : ℂ_[p]) (e : T (f ∘ M.q) = z • f ∘ M.q) : ∃ k : ℤ, z = k := by
  have oc := op_of_an_of_rp an_holds₂ (rp_of_an an_holds₂)
  obtain ⟨S, w, -⟩ := oc p _ 1 Ξ b.2.2.2.1
  refine C.integralWeightsOnJets_of_inducedOperatorExists an_holds₂ oc C.layerCohomology_holds (C.cm_of an_holds₂ C.layerCohomology_holds) p _ Ξ S V c f z b.2.2.2.1 (iw_holds p _ Ξ b.2.2.2.1 r (traceVanishingOfRigid_holds p _ H _ Ξ b r)) w o pf h n ?_
  obtain ⟨k, ρ, φ, tf, -, sp, -⟩ := ((an_holds₂ p _).2 V c o).2.2
  obtain ⟨x, rfl⟩ := sp f pf
  obtain ⟨Φ, -, u⟩ := se_holds₂ p H X.odd a.1
  have u := (u _ (ρ.comp (M.ψ.comp s)) (tf.1.comp b.2.1)).1
  have c : Continuous (ρ.comp M.ψ) := tf.1.comp M.con.2.2.1
  have := op _ (ρ.comp M.ψ) (fun i => φ i ∘ M.q) ⟨c, fun i => ⟨(tf.2 i).1.comp M.con.2.1, fun e y => by
    simpa only [Function.comp, MonoidHom.comp_apply, M.cap.2.1, map_inv M.ψ] using (tf.2 i).2 (M.ψ e) _⟩⟩ x
  rw [((u (Θ _ (ρ.comp M.ψ))).1 (MonoidHom.comp_assoc s M.ψ ρ ▸ a.2.2.2.2 _ _ c)).trans ((u _).1 (b.2.2.2.2 _ ρ tf.1)).symm] at this
  rw [w _ ρ φ tf]
  exact funext ((quotientMap_closed_surface_surjective M).forall.2 fun y => (congrFun this y).symm.trans (congrFun e y))
theorem closedSurfaceFunctions_of_AN_OP_HA_SF : LogarithmConvergenceBounds₂ → FamilyOperatorExists → LayerCohomologyBasis → StableFunctionSpaceDescent → I0 := by
  intro an _ _ _ p _ X M H s Θ _ Ξ a _ _ _ b r T V op o k f h n z e
  have m : ∀ g, g * M.x * g⁻¹ ∈ V := fun g => k (M.q.normal_ker.conj_mem _ (quotientMap_loop_eq_one M) g)
  by_cases u : ∃ g, f (g * M.x * g⁻¹) ≠ 0
  · obtain ⟨g, u⟩ := u
    exact ⟨-1, by simpa using mul_right_cancel₀ u ((congrFun e _).symm.trans (operator_hom_cusp_line_eq_neg_mul M an a.2.2.2.1 op o h g 1 (m g)))⟩
  have h1 : f 1 = 0 := by simpa using h.2.2 1 V.one_mem 1 V.one_mem
  let D : Subgroup X.Q := ⟨⟨⟨{y | y ∈ V ∧ f y = 0}, fun x y => ⟨V.mul_mem x.1 y.1, by rw [h.2.2 _ x.1 _ y.1, x.2, y.2, add_zero]⟩⟩, V.one_mem, h1⟩,
    fun x => ⟨V.inv_mem x.1, by simpa [h1, x.2] using (h.2.2 _ x.1 _ (V.inv_mem x.1)).symm⟩⟩
  have d := (ker_quotientMap_le_of_loop_mem M D.normalCore (D.normalCore_isClosed ((V.isClosed_of_isOpen o).inter (isClosed_eq h.1 continuous_const))) fun g => ⟨m g, not_not.1 fun v => u ⟨g, v⟩⟩).trans D.normalCore_le
  have v : ∀ y, M.q y ∈ V.map M.q ↔ y ∈ V := fun y => by rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self k]
  obtain ⟨F, rfl⟩ := (Function.factorsThrough_iff f).1 (show f.FactorsThrough M.q from fun x y t => by
    have j := d (show M.q (x⁻¹ * y) = 1 by simp [t])
    by_cases l : x ∈ V
    · simpa [j.2] using (h.2.2 _ l _ j.1).symm
    · rw [h.2.1 x l, h.2.1 y (by rwa [← v, ← t, v])])
  have q := M.con.2.1.isClosedMap.isQuotientMap M.con.2.1 (quotientMap_closed_surface_surjective M)
  have i : IsZeroExtendedHom (V.map M.q) F := ⟨q.continuous_iff.2 h.1, (quotientMap_closed_surface_surjective M).forall.2 fun y l => h.2.1 y (l ∘ (v y).2), by
    rintro _ ⟨x, l, rfl⟩ _ ⟨y, j, rfl⟩
    simpa using h.2.2 x l y j⟩
  exact eigenvalue_int_of_closed_surface_function M a b r op (q.isOpen_preimage.1 (by convert o; exact Set.ext v)) ⟨i.1, iteratedDifference_two_eq_zero_of_hom i⟩ i.2.1 (fun t => n (t ▸ rfl)) z e
end ProPGrothendieck.SurfaceGroupOuterActions.K
