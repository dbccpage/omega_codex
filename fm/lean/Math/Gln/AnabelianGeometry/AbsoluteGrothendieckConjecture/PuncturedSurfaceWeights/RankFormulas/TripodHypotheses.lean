import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def emptyFamily {F : Type} : Fin 0 → F := fun i => i.elim0

theorem freeP_top_of_free_two_generators {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x y : F)
    (h : isFreeProPOnPair p F x y) : IsFreeProP p (⊤ : Subgroup F) := by
  refine ⟨2, ![⟨x, trivial⟩, ⟨y, trivial⟩], fun P _ _ hP α => ?_⟩
  obtain ⟨f, ⟨hfl, hfx, hfy⟩, hfu⟩ := h.2 P hP (α 0) (α 1)
  refine ⟨f.comp (⊤ : Subgroup F).subtype, ⟨hfl.comp_continuous continuous_subtype_val, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · simpa using hfx
    · simpa using hfy
  · rintro t' ⟨ht'l, ht'⟩
    let f' : F →* P := t'.comp (Subgroup.topEquiv (G := F)).symm.toMonoidHom
    have hf'c : Continuous fun z : F => ((Subgroup.topEquiv (G := F)).symm z) :=
      continuous_id.subtype_mk _
    have hs : ∀ z : F, (Subgroup.topEquiv (G := F)).symm z = ⟨z, trivial⟩ := fun z =>
      Subtype.ext (by simp)
    have hs' : ∀ z : (⊤ : Subgroup F), (Subgroup.topEquiv (G := F)).symm (z : F) = z := fun z =>
      Subtype.ext (by simp)
    have hf' : f' = f := hfu f' ⟨ht'l.comp_continuous hf'c, by simpa [f', hs] using ht' 0,
      by simpa [f', hs] using ht' 1⟩
    ext z
    have := congrArg (fun k : F →* P => k z) hf'
    simpa [f', hs'] using this

theorem markSys_emptyFamily_tripod {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x y : F)
    (h : isFreeProPOnPair p F x y) : MarkSys p (emptyFamily : Fin 0 → F) emptyFamily (threeCusps x y) := by
  refine ⟨by norm_num, by norm_num, by simp [rel, threeCusps, List.ofFn_succ], ?_⟩
  intro P _ _ hP a b ξ hrel
  simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, one_mul,
    mul_one] at hrel
  have h2 : ξ 2 = (ξ 0 * ξ 1)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hrel)
  obtain ⟨f, ⟨hfl, hfx, hfy⟩, hfu⟩ := h.2 P hP (ξ 0) (ξ 1)
  refine ⟨f, ⟨hfl, fun i => i.elim0, fun i => i.elim0, ?_⟩, ?_⟩
  · intro c
    fin_cases c
    · simpa [threeCusps] using hfx
    · simpa [threeCusps] using hfy
    · simp [threeCusps, hfx, hfy, h2]
  · rintro t' ⟨ht'l, -, -, ht'⟩
    exact hfu t' ⟨ht'l, by simpa [threeCusps] using ht' 0, by simpa [threeCusps] using ht' 1⟩

theorem marked_tripod_cusps {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (x y : F) (ρ : H0 →* MulAut F) (h : isCuspMarkedAction p H0 F ρ x y) :
    Marked p ρ (threeCusps x y) := fun c => h c

theorem mHyp_tripod {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (x y : F) (ρ : H0 →* MulAut F) (hp : p ≠ 2) (h : isMarkedHodgeTateFreeProPAction p H0 F x y ρ) :
    MarkedGaloisHypotheses p H0 F ρ (emptyFamily : Fin 0 → F) emptyFamily (threeCusps x y) :=
  ⟨⟨hp, h.1, h.2.1.1, freeP_top_of_free_two_generators p x y h.2.1, h.2.2.1, h.2.2.2.2⟩, markSys_emptyFamily_tripod p x y h.2.1,
    marked_tripod_cusps p x y ρ h.2.2.2.1⟩

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas
