import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ ProPGrothendieck.SO.M
theorem marked_level_lemma_two_holds : DPe := by
  intro p _ Y k G k0 gd rg
  classical
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have cD : ∀ v, CompactSpace (G.D v) := fun v => isCompact_iff_compactSpace.1 (gd.1.1 v).1.isCompact
  choose V oV u hu1 hu2 using fun v => exists_four_unjoined_cusp_elements Y.odd (SO.V.pro_sub (SurfaceActionWeightCriterion.proP_su_group Y) (G.D v)) (gd.1.1 v).2.1
  choose W oW hW using fun v => isOpen_induced_iff.1 (oV v)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_iInter_of_finite oW) (Set.mem_iInter.2 fun v => by
    have : (1 : G.D v) ∈ Subtype.val ⁻¹' W v := hW v ▸ (V v).one_mem
    exact this)
  have nV : ∀ v (d : G.D v), (d : Y.Q) ∈ N.toSubgroup → d ∈ V v := fun v d m => (hW v).le (Set.mem_iInter.1 (hN m) v)
  refine ⟨N.toOpenSubgroup, fun O hO A hA => ?_⟩
  obtain ⟨v, g, rfl⟩ := hA
  have fi : O.toSubgroup.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen O.toSubgroup O.isOpen'
    exact Subgroup.index_ne_zero_of_finite
  choose n n0 _ hn using fun i => Subgroup.exists_pow_mem_of_index_ne_zero fi (g * (u v i : Y.Q) * g⁻¹)
  refine ⟨fun i => g * (u v i : Y.Q) ^ n i * g⁻¹, fun i => ⟨⟨by have := hn i; rwa [conj_pow] at this, ⟨_, pow_mem (u v i).2 _, rfl⟩⟩, (inConjugateEdgeGroup_conj_iff g).2 ?_⟩, fun i j ne a ha o => ?_⟩
  · have : u v i ^ n i ∈ Cusp (G.z v) := let ⟨c, t, m⟩ := (hu1 v i).2; ⟨c, t, pow_mem m _⟩
    exact isEdgeElem_of_mem_cusp gd.1 this
  · obtain ⟨d, hd, rfl⟩ := ha.2
    have dN : d ∈ N.toSubgroup := by
      have := N.isNormal'.conj_mem _ (hO ha.1) g⁻¹
      simpa [mul_assoc] using this
    have e : g * ((⟨d, hd⟩ * u v i ^ n i * ⟨d, hd⟩⁻¹ * u v j ^ n j : G.D v) : Y.Q) * g⁻¹ =
        (MulAut.conj g).toMonoidHom d * (g * (u v i : Y.Q) ^ n i * g⁻¹) * ((MulAut.conj g).toMonoidHom d)⁻¹ * (g * (u v j : Y.Q) ^ n j * g⁻¹) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    exact hu2 v i j ne ⟨d, hd⟩ (nV v ⟨d, hd⟩ dN) (n i) (n j) (n0 i).ne' (n0 j).ne' (mem_cusp_of_isEdgeElem gd.1 rg _ ((inConjugateEdgeGroup_conj_iff g).1 (by rw [e]; exact o)))
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
