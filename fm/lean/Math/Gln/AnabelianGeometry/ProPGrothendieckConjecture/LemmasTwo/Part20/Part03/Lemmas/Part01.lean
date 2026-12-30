import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CentralExtension

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
open ProPGrothendieck.CurveTowers ProPGrothendieck.SO.V
open scoped commutatorElement
theorem not_commutator_le_maxProPUnramifiedKernel {p g n : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) {Q Ω : Type} [Group Q] [TopologicalSpace Q] (S : CuspidalExtension.ProPSurfaceGroup p (g + 2) n Q) [Field Ω] [Algebra (PadicAlgCl p) Ω] {M : IntermediateField (PadicAlgCl p) Ω} {C} {h : Ge M →* Q}
    (b : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} (CuspGroups₄ S) M C h) : ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M ∅ p := fun o => by
  have pg : IsPGroup p (cuH (ZMod p)) := fun a => ⟨1, by simpa using centralExtension_pow_prime p2 a⟩
  obtain ⟨t, ⟨t0, t1, t3, t2⟩, -⟩ := S.univ _ pg (fun i => ⟨0, 0, if i = 0 then 1 else 0, if i = 1 then 1 else 0, 0⟩) (fun i => ⟨0, 0, if i = 1 then 1 else 0, if i = 0 then 1 else 0, 0⟩) (fun _ => 1)
    (Eq.trans (b := ProPGrothendieck.rel _ _) (by simp [CuspidalExtension.rel, ProPGrothendieck.rel, -List.ofFn_succ]; rfl) (by rw [centralExtension_relator, centralExtension_one]; simp))
  obtain ⟨s, e⟩ := b.2.2.1 (S.a 0)
  obtain ⟨s', e'⟩ := b.2.2.1 (S.b 0)
  have : t.comp h ⁅s, s'⁆ = 1 := Subgroup.mem_sInf.1 (o (Subgroup.commutator_mem_commutator trivial trivial)) (t.comp h).ker ⟨inferInstance, (t0 {1}).preimage b.2.1, (pg.to_subgroup _).exists_card_eq.imp fun _ => (Subgroup.index_ker (t.comp h)).trans, fun V v _ u i => by
    obtain e | ⟨k, q, e⟩ := b.2.2.2.2.2.ge ⟨V, v, rfl⟩
    · exact (congrArg t (e.le ⟨u, i, rfl⟩)).trans t.map_one
    obtain ⟨a, e⟩ := e.le ⟨u, i, rfl⟩
    exact show h u ∈ t.ker from e ▸ t.normal_ker.conj_mem _ (padicLine_mem_closed_of_generator_mem _ _ (t0.isClosed_fiber 1) (t2 k) a) q⟩
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
  simpa [e, e', t1, t3, centralExtension_mul] using congrArg cuH.z this
theorem markedMotivesCurveAtPlaces_of_motivesGiveCurve (ng : MotivesGiveCurveAtPlaces) (lo : CurveOverClosure) (cu : CurveTowers.W.CanonicalCuspTheorem) : MarkedMotivesCurveAtPlaces := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hg g2 lx ι
  refine ⟨lo p g _ K Ω P E X p2 (by omega) ι (ng p g n K Ω P E X p2 hg lx ι), fun F _ _ _ M C h mc l o => ?_⟩
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' g2
  obtain ⟨γ, gn⟩ := A.P.exists_genus_of_Cv mc.1
  exact (cu p F P M C (2 * g + n + 2) _ h _ p2 (A.P.isFreeProPOn_of_surfaceGroup_with_cusp X.S (Fintype.equivOfCardEq (by simp; omega))) mc K Ω E ι _ _ X.j.continuous X.inj X.π.continuous X.surj (Subgroup.ext X.ex) (cusp_union_conj_stable X rfl) l (not_commutator_le_maxProPUnramifiedKernel p2 X.S mc) γ ‹_› gn o).2
    (lm_holds p _ n K Ω P E X p2 hg lx)
theorem closedMotivesTowerGiveCurve_of_lemmas (na : MotivesGiveCurveAllTypes) (lo : CurveOverClosure) (tw : TowerAtEachPlace) (cw : CurveTowers.V.HyperellipticOrdinaryTheorem) (cx : CurveTowers.X.CompleteCurveLogFormOneZero) : ClosedMotivesTowerGiveCurve := by
  intro p _ Y K Ω E _ _ _ _ _ _ _ _ X ι lx
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have hg : 3 ≤ 2 * Y.g + 0 := by have := Y.sf.1; omega
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  refine ⟨tw p Y K Ω E X ι (lo p _ _ K Ω _ E X Y.odd hg ι (na p _ _ K Ω _ E X Y.odd hg lx ι)), fun W N a b c ⟨v, D, x, d, e, f, i, o⟩ => ?_⟩
  have mt : CurveTowers.M.CyclicLayersMotivic X.j.toMonoidHom X.π.toMonoidHom := fun O ψ Γ H η l u w => lm_main X.j.continuous X.inj (Subgroup.ext X.ex) (lm_cusp X) lx O ψ Γ H η l u fun l => (w l).trans (and_congr_left' ⟨fun z => ⟨z.1, z.2.1, fun y m => by
    rw [show y = 1 by simpa [CuspGroups₄] using m]; simpa using z.2.1 1 1⟩, fun z => ⟨z.1, z.2.1, fun _ => False.elim⟩⟩)
  exact o.elim (fun o => (cw p Y W v D x a d e f i K Ω E N ι _ _ X.j.continuous X.inj X.π.continuous X.surj (Subgroup.ext X.ex) b c o.1 o.2).2 mt)
    fun o => (cx p Y W v D x a d e f i K Ω E N ι _ _ X.j.continuous X.inj X.π.continuous X.surj (Subgroup.ext X.ex) b c o).2 mt
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
