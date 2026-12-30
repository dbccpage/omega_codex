import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.SectionAtPoint

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
variable (p : ℕ) [Fact p.Prime]

theorem sa_main : cuspidalSectionExists p := by
  intro hp M _ _ _ _ _ S B G2 hG2
  classical
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := M)
  obtain ⟨S', hSS, hcard⟩ := Infinite.exists_superset_card_eq S (S.card + 3) (by omega)
  let b : Fin S'.card → Place (Qb p) M := fun c => (S'.equivFin.symm c : S')
  have hb : Function.Injective b := Subtype.val_injective.comp S'.equivFin.symm.injective
  have hS : ∀ V : Place (Qb p) M, V ∈ S' ↔ ∃ c, b c = V := fun V =>
    ⟨fun h => ⟨S'.equivFin ⟨V, h⟩, by simp [b]⟩, fun ⟨c, h⟩ => h ▸ (S'.equivFin.symm c).2⟩
  let c0 : Fin S'.card := ⟨0, by omega⟩
  obtain ⟨⟨ε, hε⟩, ⟨E, _, _, _, _, _, _, π, hπ⟩, h3⟩ := curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) S'
  obtain ⟨hP, h4⟩ := h3 E π hπ
  choose O hO using fun c => (inertia_image_finite_pGroup_holds p (Qb p) M (AlgebraicClosure M) ε (b c) hε).1
  choose γ hγ using fun c => h4 ε hε (b c) (O c) (hO c)
  obtain ⟨G, s, hG, hle, hs, hf, hB, hsO⟩ := w86_Sec p M (AlgebraicClosure M) S' B (b c0) (O c0) G2 (hO c0) hG2
  obtain ⟨H, ρ1, ρ, ha, hj⟩ := w86_Rho p M (AlgebraicClosure M) E π S' G s hG hπ hs hf
  have hX := ClosedSurfaceTowers.Cv.isCurve1_of_section hπ hε hb hS hγ hs hf hj
  obtain ⟨α, β, y, -, hc0, hM, -, -, hW, -⟩ := localTheoremConverse_holds₄ p hp G H E ρ1 ρ _ _ _ c0 (by omega) ha hX
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  have hA : MagnusFoxCusps.AtCusp p ρ (y c0) := by
    rw [hc0]
    obtain ⟨e, he1, he2⟩ := (curveGroup_hypotheses_hold p).zp E (π (γ c0)) hP
    refine ⟨e, he1, he2, fun τ => ?_⟩
    let σ : G := ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (ha.2.2.1 τ).1 τ.2⟩
    obtain ⟨γ', hγ'⟩ := as_conj (M := M) (s σ) (fun z => ⟨(a σ).symm z, by rw [hsa]; simp⟩) (γ c0)
    obtain ⟨t, ht, ht1⟩ := surfaceGroup_marking_holds p M (AlgebraicClosure M) E π ε (b c0) (O c0) (γ c0) γ' σ (a σ) (s σ) e hP hπ.1 hε
      (hγ c0) (fun c => hi (by rw [← hsa, hs.1])) (fun z => hf (b c0) ((hS _).2 ⟨c0, rfl⟩) σ z _ (hsa σ z)) (hsa σ)
      hγ' he1 he2
    rw [ht1 (hsO σ), one_mul, inv_one, mul_one] at ht
    rw [← ha.2.2.2 τ σ rfl, ← hj σ _ _ hγ', ht]
    rfl
  exact ⟨S', E, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π, G, s, H, ρ1, ρ, hSS, hπ, hle, ha, hs,
    hB, hj, SenOperatorOnFunctions.Top.inertiaFrobeniusOutsideFiniteSet_holds p H E ρ _ _ α β y hM hW c0 hA, hW, homologyHodgeTateWeightsLeOne_holds p hp G H E ρ1 ρ _ _ _ ha hX⟩

end ProPGrothendieck
