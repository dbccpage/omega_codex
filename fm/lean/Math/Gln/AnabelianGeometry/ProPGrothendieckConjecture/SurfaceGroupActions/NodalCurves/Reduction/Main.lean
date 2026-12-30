import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Determinant

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
private theorem red_ev {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {a : k} (ha : a ≠ 0) (f : M.F) : CoordinatisedFunctionField.ev P (M.κ a * f) = a * CoordinatisedFunctionField.ev P f := by
  by_cases hf : f ∈ P.1
  · rw [place_ev_mul₂ P (const_mem_place₂ P a) hf, place_ev_const]
  · rw [place_ev_of_not_mem P hf, mul_zero, place_ev_of_not_mem P fun h => hf ?_]
    have := P.1.mul_mem _ _ (const_mem_place₂ P a⁻¹) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at this
theorem red_of_reduction_statements : FunctionAndNormValues₂ → GaussFamilyFirstStatement → GaussFamilySecondStatement → DiscTreeStatement → RegionValuesAndResidues → CharacterMultisetStatement → SheetsStatement → ReductionGraphStatement → ReductionNodesStatement → ReductionActionStatement → ReductionDifferentialsStatement → SemistableReduction := by
  intro _ h0 h3 hT hR hC hS hG hN hA hW K _ _ _ k _ _ _ O π hπ B h X ad
  obtain ⟨T, tk⟩ := hT K k O π hπ B ad.2.2.2.1
  have ne := fun j => (tk.ne j).1
  have Φ := fun a => (h0 K k O π hπ (X.C a) T.I T.c T.ρ ne).some
  obtain ⟨H, _, nd, hi, ι, hv, pr⟩ := hG K k O π hπ T B h X Φ tk ad
  obtain ⟨ω, b1, b2, b3⟩ := hW K k O π hπ T B h X Φ H nd hi ι hv tk ad pr
  have sh := fun a => hS K k O π hπ T B (X.C a) (Φ a) tk (ad.2.2.2.2.1 a)
  simp only [eventually_iff_exists_mem] at sh
  choose G hG sh using sh
  refine ⟨rc Φ H nd hi ι hv, ω, _, {z | (⟨z.1.2, z.2⟩ : (Φ z.1.1).GaussFamilyDirection) ∉ G z.1.1},
    fun z => {U | ∃ P, U.P = ⟨z.1.1, P⟩ ∧ (Φ z.1.1).SpecializesToDirection P ⟨z.1.2, z.2⟩ ∧ U.ρ = T.ρ ((Φ z.1.1).i z.1.2) ∧ U.U = Sigma.mk z.1.1 '' {Q | (Φ z.1.1).SpecializesToDirection Q ⟨z.1.2, z.2⟩}},
    (hN K k O π hπ T B h X Φ H nd hi ι hv tk ad pr).1, (hN K k O π hπ T B h X Φ H nd hi ι hv tk ad pr).2, hA K k O π hπ T B h X Φ H nd hi ι hv tk ad pr,
    b1, b2, fun j => (b3 j).2, ?_, ?_⟩
  · refine (Set.finite_iUnion fun a => (mem_cofinite.1 (hG a)).image fun δ => (⟨⟨a, δ.1⟩, δ.2⟩ : (rc Φ H nd hi ι hv).Pt)).subset ?_
    rintro ⟨⟨a, v⟩, Q⟩ hz
    exact Set.mem_iUnion.2 ⟨a, ⟨v, Q⟩, hz, rfl⟩
  rintro ⟨⟨a, v⟩, Q⟩ hz
  obtain ⟨s1, s2, s3, ⟨u, s4⟩, s5⟩ := sh a ⟨v, Q⟩ (not_not.1 hz)
  have c1 := (hC K k O π hπ T B (X.C a) (Φ a) tk (ad.2.2.2.2.1 a)).1 ((Φ a).dw ⟨v, Q⟩)
  have g3 := h3 K k O π hπ (X.C a) T.I T.c T.ρ (Φ a) ne v
  have mk : ∀ P, (Φ a).SpecializesToDirection P ⟨v, Q⟩ → ∃ U : X.Sk (sm O) (sm O) B, U.P = ⟨a, P⟩ ∧ U.ρ = T.ρ ((Φ a).i v) ∧ U.U = Sigma.mk a '' {Q' | (Φ a).SpecializesToDirection Q' ⟨v, Q⟩} := fun P hP =>
    ⟨⟨⟨a, P⟩, _, Pi.single a u, by simpa only [Pi.single_eq_same] using (s4 P hP).1⟩, rfl, rfl, by
      simp only [NodalCurve.Sk.U, Pi.single_eq_same]; rw [(s4 P hP).2]⟩
  have g0 : ∀ j, (Φ a).fm (ω j a) v ∈ (Φ a).B ((Φ a).dw ⟨v, Q⟩) := fun j =>
    s3 _ (fun P hP => (mem_place_and_dx_mem_of_mem_W ad (z := ⟨a, P⟩) hP (b1.2 ▸ Submodule.subset_span ⟨j, rfl⟩)).1) ((b3 j).1 a)
  have g1 := fun j => (s5 _ (g0 j)).1
  refine ⟨?_, ?_, fun c hc e0 e1 => ?_⟩
  · obtain ⟨P, hP⟩ := s2
    obtain ⟨U, u1, u2⟩ := mk P hP
    exact ⟨U, P, u1, hP, u2⟩
  · rintro U ⟨P, u1, hP, u2, u3⟩
    refine ⟨fun j e he => ?_, ?_⟩
    · unfold NodalCurve.Sk.jt
      rw [u1, u2]
      interval_cases e
      · have : T.ρ ((Φ a).i v) ^ (0 + 1) * NodalCurve.ev (NodalCurve.d^[0] (ω j)) ⟨a, P⟩ = CoordinatisedFunctionField.ev P ((Φ a).fm (ω j a) v) := by
          rw [Fa.fm, red_ev P (ne _), zero_add, pow_one]; rfl
        rw [this]
        exact ⟨(c1 _ (g0 j)).1 P hP.1, hP.2 _ (g0 j)⟩
      · have : T.ρ ((Φ a).i v) ^ (1 + 1) * NodalCurve.ev (NodalCurve.d^[1] (ω j)) ⟨a, P⟩ = CoordinatisedFunctionField.ev P ((Φ a).fm (dx K _ ((Φ a).fm (ω j a) v)) v) := by
          rw [Fa.fm, Fa.fm, red_ev P (ne _), ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def, red_ev P (ne _), pow_add, pow_one, mul_assoc]; rfl
        rw [this]
        exact ⟨(c1 _ (g1 j)).1 P hP.1, (hP.2 _ (g1 j)).trans (congrArg (CoordinatisedFunctionField.ev Q) (g3 _ ((b3 j).1 a v)).2)⟩
    · rintro ⟨⟨a', v'⟩, Q'⟩ - U' ⟨-, -, -, -, u4⟩ hn
      rw [u3, u4, Set.disjoint_left]
      rintro _ ⟨P1, p1, rfl⟩ ⟨P2, p2, e⟩
      cases e
      cases s1 _ (Fa.SpecializesToDirection.edge_of₂ (hR K k O π hπ T B tk).1 p2 p1)
      exact hn rfl
  · have f1 : (Φ a).fm ((∑ j, c j • ω j) a) v = ∑ j, (X.C a).κ (c j) * (Φ a).fm (ω j a) v := by
      simp only [Fa.fm, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_left_comm]
    have cR := fun j => (((Φ a).ga v).1 _).2 (hc j)
    have f2 : (Φ a).r v ((Φ a).fm ((∑ j, c j • ω j) a) v) = ∑ j, π (c j) • (Φ a).r v ((Φ a).fm (ω j a) v) := by
      rw [f1, ((Φ a).rs v).sum _ _ fun j _ => mul_mem (cR j) ((b3 j).1 a v)]
      exact Finset.sum_congr rfl fun j _ => by rw [((Φ a).rs v).mul _ (cR j) _ ((b3 j).1 a v), (Φ a).cs v _ (hc j), Algebra.smul_def]
    obtain ⟨P, hP, hv⟩ := (s5 ((Φ a).fm ((∑ j, c j • ω j) a) v) (by
      rw [f1]; exact ((Φ a).RegionSubring _).sum_mem fun j _ => ((Φ a).RegionSubring _).mul_mem (const_mem_directionRing _ _ (hc j)) (g0 j))).2
      (by
        change CoordinatisedFunctionField.ev Q ((Φ a).r v _) = 0
        rw [f2, place_ev_sum_smul Q _ fun j => (c1 _ (g0 j)).2 _ rfl]; exact e0)
      (by
        change CoordinatisedFunctionField.ev Q (dx k _ ((Φ a).r v _)) ≠ 0
        rw [f2, map_sum]
        simp only [Derivation.map_smul]
        rw [place_ev_sum_smul Q _ fun j => (g3 _ ((b3 j).1 a v)).2 ▸ (c1 _ (g1 j)).2 _ rfl]; exact e1)
    obtain ⟨U, u1, u2, u3⟩ := mk P hP
    refine ⟨U, ⟨P, u1, hP, u2, u3⟩, ?_⟩
    rw [u1, u2, u3]
    rintro _ ⟨P', p1, rfl⟩
    have := hv P' p1
    rw [Fa.fm, red_ev P' (ne _), ← mul_assoc, ← sq] at this
    exact this
end ProPGrothendieck.NodalCurveReduction
