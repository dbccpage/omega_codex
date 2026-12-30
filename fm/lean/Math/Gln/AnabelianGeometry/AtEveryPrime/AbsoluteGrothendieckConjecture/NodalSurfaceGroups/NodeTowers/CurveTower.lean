import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.CurveTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.SubgroupTower

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime ArithAtEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.N (FinitelyRamifiedPretowerAtEveryPrime)
open AbsoluteGrothendieck.SmoothCurveNoNode.VertexCurve (exists_open_subgroup_subset_image isClosed_normalizer_of_isClosed₂ isScalarTower_fx fx_semilinear_on_constants vertex_curve_exists_stable_places)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem subgroup_field_action_of_semilinear_atEveryPrime {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} [IsTopologicalGroup (galoisSemidirect A.ρ1)] [CompactSpace (galoisSemidirect A.ρ1)]
    {D J M K : Type} [Group D] [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K] [IsScalarTower (Qb p) (RatFunc (Qb p)) K]
    [Algebra M K] [IsScalarTower (RatFunc (Qb p)) M K] {E : Subgroup (galoisSemidirect A.ρ1)} (Φ : E →* RingAut K)
    (ι : D →* E) (y : J → D) (h1 : IsClosed (E : Set (galoisSemidirect A.ρ1)))
    (h2 : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)).range : Set (padicAbsGaloisGroup p)))
    (hin : ∀ e : E, galoisSemidirectRight A.ρ1 e = 1 → ∃ d : D, ι d = e) (hin' : ∀ d : D, galoisSemidirectRight A.ρ1 (ι d) = 1)
    (c6 : Function.Injective Φ) (c7 : ∀ z : K, IsOpen {e : E | Φ e z = z})
    (c8 : ∀ (e : E) (s : Qb p), Φ e (algebraMap (Qb p) K s) =
      algebraMap (Qb p) K (((galoisSemidirectRight A.ρ1 e : A.G1) : padicAbsGaloisGroup p) s))
    (q1 : ∀ z : K, (∀ d : D, Φ (ι d) z = z) ↔ ∃ a : M, algebraMap M K a = z)
    (q2 : ∃ S : Finset (Place (Qb p) K), ∀ (O : Place (Qb p) K) (d : D), d ≠ 1 →
      (∀ z, z ∈ O.1 ↔ Φ (ι d) z ∈ O.1) → ∃ O0 ∈ S, ∃ f : D, ∀ z, z ∈ O0.1 ↔ Φ (ι f) z ∈ O.1)
    (q3 : ∀ c : J, ∃ (O : Place (Qb p) K) (t : D), ∀ z, z ∈ O.1 ↔ Φ (ι (t * y c * t⁻¹)) z ∈ O.1) :
    ∃ T : FinitelyRamifiedPretowerAtEveryPrime A, (∀ (d : X.F) (f : D), ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) = ι f → d ∈ T.D) ∧
      ∀ c : J, ∃ (O : Place (Qb p) T.KK) (t : D), ∀ d : X.F,
      ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) = ι (t * y c * t⁻¹) → T.MapsTowerPlaceTo d O O := by
  obtain ⟨S, q2⟩ := q2
  have H : IsClosedSubgroupFieldActionAtEveryPrime M E Φ := by
    refine ⟨h1, h2, c6, c7, c8,
      fun z => Iff.trans ⟨fun a d => a _ (hin' d), fun a e he => ?_⟩ (q1 z), S, fun O e a1 a2 a3 => ?_⟩
    · obtain ⟨d, rfl⟩ := hin e he
      exact a d
    · obtain ⟨d, rfl⟩ := hin e a1
      obtain ⟨O0, a4, f, a5⟩ := q2 O d (fun a => a2 (by rw [a, map_one])) a3
      exact ⟨O0, a4, _, hin' f, a5⟩
  refine ⟨subgroupActionTower₂AtEveryPrime H, fun d f hd => show ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) ∈ E from hd ▸ (ι f).2,
    fun c => ?_⟩
  obtain ⟨O, t, ht⟩ := q3 c
  refine ⟨O, t, fun d hd => subgroupActionTower_fixes_place_atEveryPrime H d (hd ▸ (ι (t * y c * t⁻¹)).2) O fun z => (ht z).trans ?_⟩
  exact iff_of_eq (congrArg (fun e : E => Φ e z ∈ O.1) (Subtype.ext hd.symm))

theorem crossedProduct_action_of_semilinear_atEveryPrime {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} [IsTopologicalGroup (galoisSemidirect A.ρ1)] [CompactSpace (galoisSemidirect A.ρ1)]
    {D J M : Type} [Group D] [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (π : ClassGroupPTorsion.GaM M →* D)
    {E : Subgroup (galoisSemidirect A.ρ1)} (Φ : E →* RingAut (CrossedProductExtension.Fx π))
    (ι : D →* E) (y : J → D) (h1 : IsClosed (E : Set (galoisSemidirect A.ρ1)))
    (h2 : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)).range : Set (padicAbsGaloisGroup p)))
    (hin : ∀ e : E, galoisSemidirectRight A.ρ1 e = 1 → ∃ d : D, ι d = e) (hin' : ∀ d : D, galoisSemidirectRight A.ρ1 (ι d) = 1)
    (c6 : Function.Injective Φ) (c7 : ∀ z : CrossedProductExtension.Fx π, IsOpen {e : E | Φ e z = z})
    (c8 : ∀ (e : E) (s : Qb p), Φ e (algebraMap (Qb p) (CrossedProductExtension.Fx π) s) =
      algebraMap (Qb p) (CrossedProductExtension.Fx π) (((galoisSemidirectRight A.ρ1 e : A.G1) : padicAbsGaloisGroup p) s))
    (q1 : ∀ z : CrossedProductExtension.Fx π, (∀ d : D, Φ (ι d) z = z) ↔ ∃ a : M, algebraMap M (CrossedProductExtension.Fx π) a = z)
    (q2 : ∃ S : Finset (Place (Qb p) (CrossedProductExtension.Fx π)), ∀ (O : Place (Qb p) (CrossedProductExtension.Fx π)) (d : D), d ≠ 1 →
      (∀ z, z ∈ O.1 ↔ Φ (ι d) z ∈ O.1) → ∃ O0 ∈ S, ∃ f : D, ∀ z, z ∈ O0.1 ↔ Φ (ι f) z ∈ O.1)
    (q3 : ∀ c : J, ∃ (O : Place (Qb p) (CrossedProductExtension.Fx π)) (t : D), ∀ z, z ∈ O.1 ↔ Φ (ι (t * y c * t⁻¹)) z ∈ O.1) :
    ∃ T : FinitelyRamifiedPretowerAtEveryPrime A, (∀ (d : X.F) (f : D), ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) = ι f → d ∈ T.D) ∧
      ∀ c : J, ∃ (O : Place (Qb p) T.KK) (t : D), ∀ d : X.F,
      ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) = ι (t * y c * t⁻¹) → T.MapsTowerPlaceTo d O O := by
  have := isScalarTower_fx (p := p) π
  exact subgroup_field_action_of_semilinear_atEveryPrime (M := M) Φ ι y h1 h2 hin hin' c6 c7 c8 q1 q2 q3

theorem exists_curveTower_cusp_fixes_place_atEveryPrime (hP : ProPCurveIsomorphisms.Plc_Cut p) {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} [IsTopologicalGroup (galoisSemidirect A.ρ1)]
    [CompactSpace (galoisSemidirect A.ρ1)] {D J : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    [T2Space D] [TotallyDisconnectedSpace D] {E : Subgroup (galoisSemidirect A.ρ1)} (C : MarkedGraphOfGroups.Cv p D E J) {ε : ℕ → Qb p}
    {ι : D →* E} {y : J → D} {u : ℤ_[p]ˣ} {g m : ℕ} (ev : Fin m ≃ J) (hε : CurveSurfaceGroup.Eps p ε)
    (hC : C.IsCurveGaloisGroup ε ι (A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)) y u g) (h1 : IsClosed (E : Set (galoisSemidirect A.ρ1)))
    (h2 : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)).range : Set (padicAbsGaloisGroup p)))
    (hin : ∀ e : E, galoisSemidirectRight A.ρ1 e = 1 → ∃ d : D, ι d = e) (hin' : ∀ d : D, galoisSemidirectRight A.ρ1 (ι d) = 1) :
    ∃ T : FinitelyRamifiedPretowerAtEveryPrime A, (∀ (d : X.F) (f : D), ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) = ι f → d ∈ T.D) ∧
      ∀ c : J, ∃ (O : Place (Qb p) T.KK) (t : D), ∀ d : X.F,
      ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) = ι (t * y c * t⁻¹) → T.MapsTowerPlaceTo d O O := by
  obtain ⟨q1, q2, q3⟩ := vertex_curve_exists_stable_places hP C ev hε hC
  obtain ⟨-, -, -, -, c5, c6, c7, -, c9, -, -⟩ := hC
  exact crossedProduct_action_of_semilinear_atEveryPrime C.π C.Φ ι y h1 h2 hin hin' c6 c7
    (fun e s => fx_semilinear_on_constants (p := p) C.π _ _ (c9 e) _ _ ((c5 e).1 s)) q1 q2 q3

end

end AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
