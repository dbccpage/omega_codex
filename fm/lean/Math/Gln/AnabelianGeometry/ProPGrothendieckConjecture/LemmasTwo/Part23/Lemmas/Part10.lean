import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.Lemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
open ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionLimitTower Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def ClosedMarkedCurvesMembers : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ A0 fun p _ _ n _ _ _ _ _ _ _ _ _ _ _ _ X => p = q → n = 0 → ¬ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom) ∧
  ¬ A0 fun p _ g n _ _ _ _ _ _ _ _ _ _ _ _ X => p = q → 2 ≤ g → n ≠ 0 → ¬ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom
theorem closedMarkedCurvesMembers_of_openCurve (cv : CurveTowers.V.CurveMembersStatement) (hk' : SO.CyclotomicWeightsLemmas.CyclotomicWeightAuxiliary) (cw : CurveTowers.W.MembersOfGenusPredPrime) (gx : OpenCurveMarkedExtension) : Z.ClosedMarkedCurvesMembers := by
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
    refine H p Y.g 0 K κ Y.Q E X Y.odd (by omega) pq rfl ?_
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
    refine H p k (l + 1) K κ Q E X p2 (by omega) pq (two_le_genus_of_not_abelian X.S mc g2) (Nat.succ_ne_zero l) ?_
    rw [ej, eπ]
    exact c
theorem gm_holds : Z.ClosedMarkedCurvesMembers := closedMarkedCurvesMembers_of_openCurve CurveTowers.V.cm_holds SO.CyclotomicWeightsLemmas.cyclotomicWeightAuxiliary_holds CurveTowers.W.cm_of openCurveMarkedExtension_holds
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
