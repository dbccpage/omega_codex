import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeightsLemmas.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCoverNumberField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.CompleteCurves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ClosureOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceAndFreeGroups.FreeProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.SurfaceWithAddedCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeightsLemmas.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part22.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
open ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionLimitTower Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable {p : ℕ} [hp : Fact p.Prime] {Q Ω : Type} [Group Q] [TopologicalSpace Q] [Field Ω] [Algebra (PadicAlgCl p) Ω] {M : IntermediateField (PadicAlgCl p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem two_le_genus_of_not_abelian [Pf Q] [IsAlgClosed Ω] {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q) (b : IsHyperbolicCurveProGroup p {p} (CuspGroups₄ S) M C h) (f : ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M ∅ p) : 2 ≤ g := by
  have := b.1.2.2.2.1
  have := compactSpace_Ge M
  by_contra hg
  refine f (le_trans ?_ (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.1).le)
  rw [commutator_def, Subgroup.commutator_le]
  intro u _ w _
  refine Subgroup.mem_sInf.2 fun N hN => ?_
  have := hN.1
  have : DiscreteTopology (Ge M ⧸ N) := QuotientGroup.discreteTopology hN.2.1
  obtain ⟨t, ht, o⟩ := as_lift h (QuotientGroup.mk' N) b.2.1 b.2.2.1 QuotientGroup.continuous_mk fun δ e =>
    (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 (b.2.2.2.1.le e) N ⟨hN.1, hN.2.1, hN.2.2.1, fun V v _ => hN.2.2.2 V v id⟩)
  have c1 : ∀ i, t (S.c i (ofAdd 1)) = 1 := fun i => by
    obtain ⟨V, v, e⟩ := b.2.2.2.2.2.le (.inr ⟨i, 1, rfl⟩)
    obtain ⟨u, i, e⟩ := e.le ⟨ofAdd 1, rfl⟩
    simpa using (congrArg t e).symm.trans ((o u).trans ((QuotientGroup.eq_one_iff _).2 (hN.2.2.2 V v id u i)))
  have cl : ∀ A : Subgroup (Ge M ⧸ N), IsClosed ((A.comap t : Subgroup Q) : Set Q) := fun A => (isClosed_discrete (A : Set (Ge M ⧸ N))).preimage ht
  have key : ∀ y z : Q, t y * t z = t z * t y := by
    obtain _ | _ | g := g
    · intro y z
      have e : ∀ y, t y = 1 := CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ S t.ker ((isClosed_discrete {1}).preimage ht) (·.elim0) (·.elim0) c1
      rw [e y, e z]
    · have r := (CuspidalExtension.map_rel (t := t) (a := S.a) (b := S.b) (c := fun i => S.c i (ofAdd 1))).symm.trans ((congrArg t S.one).trans (map_one t))
      simp only [c1] at r
      have r' : t (S.a 0) * t (S.b 0) = t (S.b 0) * t (S.a 0) := by
        simpa [CuspidalExtension.rel, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using r
      have i0 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
      have s1 : ∀ y, t y ∈ Subgroup.centralizer {t (S.a 0), t (S.b 0)} := CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ S ((Subgroup.centralizer {t (S.a 0), t (S.b 0)}).comap t) (cl _)
        (fun i => Subgroup.mem_centralizer_iff.2 (by rintro _ (rfl | rfl) <;> simp [i0 i, r']))
        (fun i => Subgroup.mem_centralizer_iff.2 (by rintro _ (rfl | rfl) <;> simp [i0 i, r']))
        (fun i => Subgroup.mem_centralizer_iff.2 (by simp [c1]))
      have s2 : ∀ y, t y ∈ Subgroup.centralizer (Set.range t) := CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ S ((Subgroup.centralizer (Set.range t)).comap t) (cl _)
        (fun i => Subgroup.mem_centralizer_iff.2 (by rintro _ ⟨z, rfl⟩; exact (Subgroup.mem_centralizer_iff.1 (s1 z) _ (by simp [i0 i])).symm))
        (fun i => Subgroup.mem_centralizer_iff.2 (by rintro _ ⟨z, rfl⟩; exact (Subgroup.mem_centralizer_iff.1 (s1 z) _ (by simp [i0 i])).symm))
        (fun i => Subgroup.mem_centralizer_iff.2 (by simp [c1]))
      exact fun y z => Subgroup.mem_centralizer_iff.1 (s2 z) _ ⟨y, rfl⟩
    · omega
  refine (QuotientGroup.eq_one_iff _).1 ((o _).symm.trans ?_)
  rw [map_commutatorElement, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.2 (key _ _)
end
theorem nm_of_nc_cm_hk_gx (nc : FirstCurveCriterionStatement) (cv : CurveTowers.V.CurveMembersStatement) (hk' : SO.CyclotomicWeightsLemmas.CyclotomicWeightAuxiliary) (cw : CurveTowers.W.MembersOfGenusPredPrime) (gx : OpenCurveMarkedExtension) : GenusTwoMembersExist := by
  refine fun q hq q2 => ⟨fun H => cv q hq q2 ?_, fun H => cw q hq q2 ?_⟩
  · intro p _ Y T v D x _ _ _ _ _ K κ E _ _ _ _ _ _ _ _ _ _ N ι j π cj ij cπ sπ hk _ _ _ pq _ gc
    have := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension j π cj ij cπ hk
    have := IsAlgClosure.isAlgClosed K (K := κ)
    have : Pf Y.Q := {}
    have : Pf E := {}
    obtain ⟨-, hx⟩ := hk' p Y K κ E j π (sp_of_numberField p K) cj ij cπ sπ hk gc
    have g2 := Y.sf.1
    let S : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q := ⟨Y.a, Y.b, Fin.elim0, Y.pro, (mul_one _).trans Y.sf.2.1, fun D _ _ h u v w o => by
      simpa [funext_iff] using Y.sf.2.2 D h u v ((mul_one _).symm.trans o)⟩
    let X : CuspidalExtension.Mx (cy p K κ) Y.g 0 Y.Q E := ⟨S, ⟨j, cj⟩, ⟨π, cπ⟩, ij, sπ, SetLike.ext_iff.1 hk, fun e c o => ⟨fun i => i.elim0, fun l m _ _ => hx e c o l.toMonoidHom m.toMonoidHom l.continuous m.continuous⟩⟩
    refine H p Y.g 0 K κ Y.Q E X Y.odd (by omega) pq rfl (nc p Y.g 0 K κ Y.Q E X Y.odd (by omega) ?_)
    have e : CuspGroups₄ X.S = {{1}} := by
      rw [CuspGroups₄, show {H : Set Y.Q | ∃ (i : Fin 0) (q : Y.Q), H = Set.range fun t => q * X.S.c i t * q⁻¹} = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0]
      exact insert_empty_eq _
    rw [e]
    exact (MarkedSurfaceGroups.Gm_iff_Gc_completeCurve cj ij hk (SurfaceGroupCocycleLayers.auxiliary_group_statement_of p Y.Q Y.odd (.inl ⟨_, _, _, Y.sf⟩) Y.pro).2.1).2 gc
  · intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 p2 fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π cj ij cπ sπ hk _ _ g2 g nf _ pq _ _ c
    have := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension j π cj ij cπ hk
    have : Pf Q := {}
    have : Pf E := {}
    have n1 : 𝓘 ≠ {{1}} := by
      obtain ⟨G, x0, y0, ne⟩ := A.q2_gh mc
      obtain ⟨g₀, n₀, S₀, V₀, T, ε, m₀, -, -⟩ := A.P.exists_surface_tower_genus p2 G
      have ne' : x0 * y0 * x0⁻¹ * y0⁻¹ ≠ 1 := fun o => ne (commutatorElement_eq_one_iff_mul_comm.1 o)
      have b₀ := MarkedSurfaceGroups.three_le_two_mul_genus_add_of_noncomm S₀ ne'
      have n0 : n₀ ≠ 0 := by rintro rfl; exact W.not_free_closed_surface_of_commutator_ne_one fe S₀ ne'
      have cu₀ := CuspidalExtension.unitriangular_CU_holds p g₀ _ Q S₀ (by omega)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0
      intro e
      have m : AbsoluteGenusZero.InertiaImage h (V₀ 0) = {1} := e.le (mc.2.2.2.2.2.ge ⟨V₀ 0, (m₀.1 0).1, rfl⟩)
      exact one_ne_zero (α := ℤ_[p]) ((cu₀.2.2 0).1 (a₁ := ofAdd 1) (a₂ := 1) ((((m₀.1 0).2.1.symm.trans m).le ⟨_, rfl⟩).trans (map_one _).symm))
    obtain ⟨k, l, X, o, ej, eπ, rfl⟩ := gx p K κ Q E ⟨j, cj⟩ ⟨π, cπ⟩ 𝓘 p2 ij sπ hk c n1
    refine H p k (l + 1) K κ Q E X p2 (by omega) pq (two_le_genus_of_not_abelian X.S mc g2) (Nat.succ_ne_zero l) (nc p k (l + 1) K κ Q E X p2 (by omega) ?_)
    rw [ej, eπ]
    exact c
theorem genusTwoMembersExist_of_threePointCase (nc : FirstCurveCriterionStatement) : GenusTwoMembersExist := nm_of_nc_cm_hk_gx nc CurveTowers.V.cm_holds SO.CyclotomicWeightsLemmas.cyclotomicWeightAuxiliary_holds CurveTowers.W.cm_of openCurveMarkedExtension_holds
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
