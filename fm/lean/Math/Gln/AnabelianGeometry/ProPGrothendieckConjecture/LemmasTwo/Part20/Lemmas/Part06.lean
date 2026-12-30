import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part42

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
theorem isLocalCurveAction_of_graph_without_edges (X : Mx (cy p K Ω) g n P E) {ι} (κ : E →* MulAut P) (hκ : ∀ e q, X.j (κ e q) = e * X.j q * e⁻¹) (Γ : CuspidalGraphOfGroups P 0 n) (h : Γ.Good p (fun i => X.S.c i (ofAdd 1)) g)
    (lc : IsLocalCurveAction X ι (MarkedSurfaceGroups.VertexEdgeMarkGroups Γ 0) Subtype.val) : IsLocalCurveAction X ι (CuspGroups₄ X.S) id := by
  have r0 : Γ.r = 0 := by have := vertices_le_edges_of_connected Γ h.2.2.1; omega
  have tp := vertexGroup_eq_top_of_no_edge Γ h.2.2.1 rfl r0 (h.1.1 0).1
  have mm : ∀ q, q ∈ Γ.D 0 := fun q => tp.ge trivial
  have sj : Surjective (Subtype.val : Γ.D 0 → P) := fun q => ⟨⟨q, mm q⟩, rfl⟩
  have : Subsingleton (Fin (Γ.r + 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
  have ik : CuspGroups₄ X.S = (Subtype.val '' ·) '' MarkedSurfaceGroups.VertexEdgeMarkGroups Γ 0 := by
    choose w hw using fun j => isConj_iff.1 (h.2.2.2.2.2.2 j)
    beta_reduce at hw
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ (rfl | ⟨i, q, rfl⟩)
      · exact ⟨_, .inl rfl, Set.image_singleton⟩
      · refine ⟨_, .inr ⟨.inr i, Subsingleton.elim _ _, q * w i, mm _, rfl⟩, (Set.image_preimage_eq _ sj).trans ?_⟩
        rw [range_conj_eq_cyc_conj, ← hw i]
        simp [mul_assoc]
    · rintro _ ⟨_, rfl | ⟨b | i, -, q, -, rfl⟩, rfl⟩
      · exact .inl Set.image_singleton
      · exact b.1.elim0
      · refine .inr ⟨i, q * (w i)⁻¹, (Set.image_preimage_eq _ sj).trans ?_⟩
        rw [range_conj_eq_cyc_conj, ← hw i]
        simp [mul_assoc]
  obtain ⟨N, μ, c1, c2, c3, c4, c5, L, fd, F, _, _, _, M, C, θ, η, ⟨m1, m2, m3, m4, m5, m6⟩, H⟩ := lc
  refine ⟨N, κ.comp ((MonoidHom.fst _ _).comp N.subtype), c1, c2, c3, fun w => (c4 w).trans ⟨fun ⟨d, e⟩ => ⟨d, e⟩, fun ⟨d, e⟩ => ⟨⟨d, mm d⟩, e⟩⟩, fun w d => hκ _ d, L, fd, F, _, _, ‹_›, M, C, θ,
    (Γ.D 0).subtype.comp η, ⟨m1, continuous_subtype_val.comp m2, sj.comp m3, (MonoidHom.ker_comp_of_injective _ _ Subtype.val_injective).trans m4, m5, ?_⟩, ?_⟩
  · rw [ik, m6]
    exact Set.Subset.antisymm (by rintro _ ⟨_, ⟨V, v, rfl⟩, rfl⟩; exact ⟨V, v, Set.image_image ..⟩) (by rintro _ ⟨V, v, rfl⟩; exact ⟨_, ⟨V, v, rfl⟩, Set.image_image ..⟩)
  · rintro s σ _ a ⟨e, -, b, rfl⟩
    obtain ⟨q, u⟩ := H s σ _ a ⟨e, trivial, b, rfl⟩
    exact ⟨q, fun x y o => (congrArg Subtype.val (u x y o)).trans (congrArg (q.1 * · * q.1⁻¹) (X.inj ((c5 e _).trans (hκ _ _).symm)))⟩
theorem curveOrPreservedClass_holds : CurveOrPreservedClass := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 h3 ι w
  obtain ⟨κ, h⟩ := exists_mulAut_hom_of_conj_stable X.j.toMonoidHom X.inj (MonoidHom.id E) fun e q => (X.ex (e * X.j q * e⁻¹)).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
  replace h : ∀ e q, X.j (κ e q) = e * X.j q * e⁻¹ := h
  have c : Continuous fun x : E × P => κ x.1 x.2 := (X.j.continuous.isClosedEmbedding X.inj).isEmbedding.continuous_iff.2 (by
    show Continuous fun x : E × P => X.j (κ x.1 x.2)
    simp only [h]; fun_prop)
  obtain ⟨_, k, Γ, -, -, -, -, -, -, gd, -, -, -, ke, lc⟩ := G.c1_gr X p2 h3 h (fun e => c.comp (Continuous.prodMk_right e))
    (W.eventually_cusp_class_isConj (cyclotomicCharacter.continuous p K Ω) X (κ ·) h) ι w
  by_cases k0 : k = 0
  · subst k0
    exact .inl (isLocalCurveAction_of_graph_without_edges X κ h Γ gd (lc 0))
  obtain ⟨m, cu⟩ := gd.2.1.1 ⟨0, Nat.pos_of_ne_zero k0⟩
  refine .inr ⟨Γ.c ⟨0, Nat.pos_of_ne_zero k0⟩, fun o => ?_, ke _⟩
  obtain e | ⟨i, q, t, e⟩ := (G.mem_sUnion_cuspGroups_iff X.S).1 o
  · exact m.1 e
  · refine cu ⟨i, q, ?_⟩
    have r := range_conj_eq_cyc_conj (X.S.c i) q
    exact r.le ⟨t, e.symm⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
