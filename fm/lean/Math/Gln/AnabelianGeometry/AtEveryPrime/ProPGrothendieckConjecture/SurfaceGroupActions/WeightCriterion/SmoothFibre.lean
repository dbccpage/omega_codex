import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SmoothFibre
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise

theorem smoothFibreOfCurve_of_vertexCurveExists_atEveryPrime : ExtensionDictionaryAtEveryPrime → VertexCurveExistsAtEveryPrime → SmoothFibreOfCurveAtEveryPrime := fun di vx p _ Y Z φ ex hφ cu X t ht => by
  classical
  obtain ⟨c1, c2, -⟩ := di p Y Z φ ex hφ
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := cu
  have : CompactSpace Z.pr.rangeRestrict.ker := ⟨by rw [← φ.surjective.range_eq]; exact isCompact_range c1⟩
  let C : MarkedGraphOfGroups.Cv p Z.pr.rangeRestrict.ker Z.E (Fin 0) := { M := M, b := b, S := S, π := π, a := a.comp Z.pr.rangeRestrict, Φ := Φ }
  obtain ⟨L, π', P, e, B, n1, n2, av, w⟩ := vx p X _ Z.E (Fin 0) C Z.pr.rangeRestrict.ker.subtype Z.pr (fun c => c.elim0) 1 Y.g (fun c => c.elim0) ex.2
    ⟨h1, h2, h3, ⟨h4, h5, fun γ => (h6 γ).trans ⟨fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O hV hO δ hδ => h4 V O δ hV ⟨hO, hδ⟩,
      fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O δ hV hδ => h4 V O hV hδ.1 δ hδ.2⟩⟩, fun e => ⟨(h7 _).1, (h7 _).2⟩, h8, h9, h10, h11,
      fun T k => h12 T fun z l => k z fun e => l _, fun c => c.elim0⟩ Y.odd t ht
  have g2 := Y.sf.1
  replace w := w (insert 0 B : Finset _) (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have jφ : ∀ d, Z.j (φ.symm d) = d := fun d => by rw [← hφ, φ.apply_symm_apply]
  have ar : ∀ U : OpenSubgroup Z.E, ∃ T : Set X.Ω, T.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup T, ∃ e ∈ (⊤ : Subgroup Z.E), e ∈ U ∧ Z.pr e = X.res s ∧
      ∀ γ ∈ X.PointwiseFixingSubgroup L, s * γ * s⁻¹ ∈ X.PointwiseFixingSubgroup L ∧ φ.symm (π' (s * γ * s⁻¹)) = Z.κ e (φ.symm (π' γ)) := fun U => by
    obtain ⟨T, f, k⟩ := av U
    refine ⟨T, f, fun s m => ?_⟩
    obtain ⟨e, u, r, l⟩ := k s m
    refine ⟨e, trivial, u, r, fun γ o => ⟨(l γ o).1, Z.con.2.1 ?_⟩⟩
    rw [(Z.inn _ _).1, jφ, jφ]
    exact (l γ o).2
  refine ⟨{
    X := X, t := t, B := (insert 0 B : Finset _), r := 0, k := 0, M := fun _ => L, π := fun _ s => φ.symm (π' s), gv := fun _ => Y.g, u := 1, vx := 0
    P := fun b => b.1.elim0, e := 0, y := 1, τ := 1, tr := ht, fin := ⟨Finset.finite_toSet _, 0, by simp⟩, curveCondition := fun _ => w.curveCondition
    mul := fun _ s k s' k' => by rw [w.mul s k s' k', map_mul]
    con := fun _ N => w.con (N.comap φ.symm.toMonoidHom c2)
    et := fun _ => w.et
    ker := fun _ s => by simpa using w.ker s
    sep := fun b => b.1.elim0, marking₂ := fun b => b.1.elim0, edge := fun i => i.elim0
    conn := fun ψ _ k _ v v' f f' => by
      obtain ⟨s, m, l⟩ := w.ont (φ (f⁻¹ * f'))
      have := k v f s m
      rw [l, φ.symm_apply_apply, mul_inv_cancel_left] at this
      rw [← this, Subsingleton.elim (α := Fin 1) v v']
    cnt := by simp
    stb := fun _ => by omega
    sur := fun _ _ _ => ⟨0, fun _ => IsLocallyConstant.const _, fun _ _ _ _ => rfl, fun i => i.elim0⟩ }, ⟨rfl, fun _ U => ?_, Nat.zero_le _, Nat.zero_le _, ?_, fun _ => n2.trans (by omega)⟩, rfl⟩
  · exact ar U
  · have := Finset.card_insert_le 0 B
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at n1
    simp only [Set.ncard_coe_finset]
    omega

end ProPGrothendieck.SurfaceActionWeightCriterion
