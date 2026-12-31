import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FreenessMarkingDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.GeneratorAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.DecompositionSurjective

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function IntermediateField AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.PuncturedLineGroup
theorem puncturedLineGroupFree_holds : PuncturedLineGroupFree := by
  intro k F _ _ _ _ _ _ ι t S ht al
  have : CharZero k := ι.charZero
  let φ := RatFunc.algEquivOfTranscendental t ht
  let _ : Algebra (RatFunc k) F := ((algebraMap k⟮t⟯ F).comp φ.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower k (RatFunc k) F := .of_algebraMap_eq fun c => (congrArg (algebraMap k⟮t⟯ F) (φ.commutes c)).symm
  have al' : Algebra.IsAlgebraic (RatFunc k) F := ⟨fun z => ((Algebra.IsIntegral.isIntegral (R := k⟮t⟯) z).map_of_comp_eq φ.symm.toRingEquiv.toRingHom (.id F) (RingHom.ext fun u => congrArg (algebraMap k⟮t⟯ F) (φ.apply_symm_apply u))).isAlgebraic⟩
  have : IsAlgClosure (RatFunc k) F := ⟨‹_›, al'⟩
  have X : algebraMap (RatFunc k) F RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t ht
  have ac : ∀ z : F, IsAlgebraic k z → ∃ c, algebraMap k F c = z := fun z h => minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
  have ge : ∀ γ, γ ∈ Geo k F := fun γ z h => let ⟨c, e⟩ := ac z h; e ▸ (γ.restrictScalars k).commutes c
  let ψ : (F ≃ₐ[k⟮t⟯] F) ≃* Geo k F := ⟨⟨fun γ => ⟨{ γ.toRingEquiv with commutes' := fun z => γ.commutes (φ z) }, ge _⟩, fun γ => { γ.1.toRingEquiv with commutes' := φ.surjective.forall.2 γ.1.commutes }, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  have c : Continuous ψ := continuous_induced_rng.2 (continuous_galois_monoidHom_of_apply_eq ((Geo k F).subtype.comp ψ.toMonoidHom) fun _ _ => rfl)
  let j := (MonoidHom.id _).codRestrict _ ge
  have c' : Continuous ψ.symm := (continuous_galois_monoidHom_of_apply_eq (ψ.symm.toMonoidHom.comp j) fun _ _ => rfl).comp continuous_subtype_val
  have ia : ∀ a V γ, γ ∈ InertiaOverPoint t a V ↔ IsPlaceOverPoint k V (algebraMap k F a) ∧ Ine k V (ψ γ).1 := fun a V γ => by
    rw [IsPlaceOverPoint, X, V.mem_nonunits_iff]
    exact ⟨fun ⟨a, b, d⟩ => have e := fun c => a.2 _ (isAlgebraic_algebraMap c); ⟨⟨isAlgebraic_algebraMap _, e, b⟩, ge _, (mem_iff_map_mem_iff_valuation_sub_lt_one V γ.toRingEquiv (γ.restrictScalars k).commutes (rational_residue_of_isAlgebraic _ F t al ⟨V, e, a.1⟩)).2 d⟩, fun ⟨⟨_, e, b⟩, _, d⟩ =>
      have n : V ≠ ⊤ := fun o => ((V.mem_nonunits_iff_or).1 b).elim (fun z => ht (sub_eq_zero.1 z ▸ isAlgebraic_algebraMap a)) (· (o ▸ trivial))
      ⟨⟨n, fun z h => let ⟨c, o⟩ := ac z h; o ▸ e c⟩, b, (mem_iff_map_mem_iff_valuation_sub_lt_one V γ.toRingEquiv (γ.restrictScalars k).commutes (rational_residue_of_isAlgebraic _ F t al ⟨V, e, n⟩)).1 d⟩⟩
  let e := S.equivFin.symm
  obtain ⟨H, _, _, _, _, _, _, π, h⟩ := line_groupProperty_holds k F _ fun i => (e i).1
  have cd : Cardinal.mk k ≤ _ := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
  have ij := Subtype.val_injective.comp e.injective
  obtain ⟨δ, -, fr⟩ := line_freeness_holds k F _ _ H π cd ij h
  obtain ⟨ζ, -, sy, -⟩ := markingTheorem_holds k F _ _ H π cd ij h
  refine ⟨H, _, _, { }, π.comp ψ.toMonoidHom, fun a => π (δ (e.symm a)), h.1.comp c, h.2.1.comp ψ.surjective, fun γ => (h.2.2 _).trans ⟨fun ⟨_, o⟩ N n => o (N.toSubgroup.comap ψ.symm.toMonoidHom) ⟨inferInstance, N.isOpen.preimage c', fun d ⟨V, a, a1, a2, a3⟩ => ?_⟩,
    fun o => ⟨ge _, fun N n => o ⟨⟨N.comap ψ.toMonoidHom, n.2.1.preimage c⟩, n.1.comap _⟩ fun a m V d l => n.2.2 _ ⟨V, _, ((ia ..).1 l).1, fun i z => m ((algebraMap k F).injective z ▸ (e i).2), ((ia ..).1 l).2⟩⟩⟩,
    fun Q _ _ ξ => (existsUnique_congr fun f => and_congr_right' ?_).1 (fr Q (ξ ∘ e)), fun a _ => ?_⟩
  · obtain ⟨a, rfl⟩ := ac a a1.1
    exact n a (fun m => a2 (e.symm ⟨a, m⟩) (by simp)) V ((ia ..).2 ⟨a1, a3⟩)
  · simp [funext_iff, e.surjective.forall, -Subtype.forall]
  obtain ⟨V, ν, a1, -, a2, -⟩ := In.exists_canonical_inertia_generator_at_point sy.1 sy.2 a
  have := In.on_cpt (K := k) (Ω := F)
  exact ⟨V, _, .symm ((In.closedCyclic_map_eq_image (π.comp j) (h.1.comp (continuous_id.subtype_mk _)) ν).trans (Set.ext fun _ => ⟨fun ⟨γ, b, d⟩ => ⟨ψ.symm (j γ), (ia ..).2 ⟨a1, (a2 γ).2 b⟩, d⟩, fun ⟨γ, b, d⟩ => ⟨_, (a2 _).1 ((ia ..).1 b).2, d⟩⟩))⟩
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
