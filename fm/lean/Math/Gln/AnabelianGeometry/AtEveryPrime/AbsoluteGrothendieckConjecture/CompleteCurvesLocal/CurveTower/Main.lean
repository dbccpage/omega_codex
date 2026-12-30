import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CurveTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TheoremsFromClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CurveTower.TowerWithSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.ActionOnForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CurveTowerFromActions
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.L1 (IsCurve1)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem curveGivesTower_holds_atEveryPrime : N.CompleteCurveGivesTowerAtEveryPrime p := by
  classical
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g hg ha hX
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, rfl, -, hS, hc, hsu, hk, hcont, hσ, hε, -⟩ := hX
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => by
    obtain ⟨c, -⟩ := (hS V).1 hV
    exact c.elim0
  have hπ : Grp p ∅ π := ⟨hc, hsu, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ ∅ γ)⟩
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y0, hy0⟩ := Field.exists_primitive_element (RatFunc (Qb p)) M
  obtain ⟨Ux, hUx, hx⟩ := hcont (algebraMap (RatFunc (Qb p)) M RatFunc.X)
  obtain ⟨Uy, hUy, hy'⟩ := hcont y0
  obtain ⟨G, s, H3, ρ3, ρ', hGle, ha', hs, hfx, hj, hM, -, -⟩ := exists_section_at_point_atEveryPrime hp π hπ (by omega)
    {algebraMap M (AlgebraicClosure M) (algebraMap (RatFunc (Qb p)) M RatFunc.X), algebraMap M (AlgebraicClosure M) y0}
    (G1 ⊓ Ux ⊓ Uy) ((ha.1.inter hUx).inter hUy)
  have hle : G ≤ G1 := fun σ h => (hGle h).1.1
  have hsa : ∀ (σ : G) (z : M), s σ (algebraMap M (AlgebraicClosure M) z) =
      algebraMap M (AlgebraicClosure M) (a (Subgroup.inclusion hle σ) z) := by
    intro σ z
    refine as_ext ((s σ).toRingHom.comp (algebraMap M (AlgebraicClosure M)))
      ((algebraMap M (AlgebraicClosure M)).comp (a (Subgroup.inclusion hle σ)).toRingHom) hy0 (fun c => ?_) ?_ ?_ z
    · exact (hs.1 σ c).trans (congrArg _ ((hσ (Subgroup.inclusion hle σ)).1 c).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hx (Subgroup.inclusion hle σ) (hGle σ.2).1.2).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hy' (Subgroup.inclusion hle σ) (hGle σ.2).2).symm)
  have hinn : ∀ τ : G, ∃ u : F, ∀ w : F, ρ3 τ w = u * ρ1 (Subgroup.inclusion hle τ) w * u⁻¹ := by
    intro τ
    obtain ⟨T, hT1, hT2⟩ := (hσ (Subgroup.inclusion hle τ)).2.2
    obtain ⟨δ, hδ⟩ := as_quot T (s τ) _ hT1 (hsa τ)
    refine ⟨π δ, fun w => ?_⟩
    obtain ⟨γ, rfl⟩ := hsu w
    obtain ⟨γ', hγ'⟩ := as_conj (M := M) T (fun z => ⟨(a (Subgroup.inclusion hle τ)).symm z, by rw [hT1]; simp⟩) γ
    rw [← hT2 γ γ' hγ', ← map_inv, ← map_mul, ← map_mul]
    refine (hj τ γ _ fun z => ?_).symm
    rw [← hδ, ← hδ, ← hγ']
    simp
  have hX := isCurve1_of_section (b := Fin.elim0) (O := Fin.elim0) (γ := Fin.elim0) hπ hε (fun c => c.elim0)
    (fun V => by simp) (fun c => c.elim0) hs (by simp) hj
  rw [Subsingleton.elim (fun c : Fin 0 => π (Fin.elim0 c)) (nil F)] at hX
  obtain ⟨h1, h2, -, -, ⟨a0, b0, h3⟩, h4⟩ := localTheoremConverse_holds₅_atEveryPrime p hp G H3 F ρ3 ρ' _ hg ha' hX
  obtain ⟨T, i, k1, k2⟩ := exists_tower_genus_eq_atEveryPrime _ (CompleteCurveRecognition.as_arith_atEveryPrime h1 h3 ha' (h4 a0 b0 h3) h2) M π ε s hπ hε hs hj
  refine ⟨_, CompleteCurveRecognition.as_arith_atEveryPrime h1 h3 ha' (h4 a0 b0 h3) h2, MulEquiv.refl F, T, i, continuous_id, hle,
    fun τ τ1 e => ?_, hM, k1, k2⟩
  obtain rfl : τ1 = Subgroup.inclusion hle τ := Subtype.ext e.symm
  exact hinn τ

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CurveTowerFromActions
