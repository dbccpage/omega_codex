import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.PuncturedCurveTower.UnramifiedSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.TowerEmbedding

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F hyp)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure.towerEmbeddingOverFixedField
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure.towerEmbeddingOverFixedField
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem map_inertia_eq_one_of_towerEmbedding (T : Pre A) {V : Subgroup X.F} {ι : T.KK →+* AlgebraicClosure (T.M V)} {π : GaM (T.M V) →* X.F}
    (h : towerEmbeddingOverFixedField T.toPre0 V ι π) (W : Place (Qb p) (T.M V)) (O : ValuationSubring (AlgebraicClosure (T.M V)))
    (δ : GaM (T.M V)) (hδ : AbsoluteGrothendieck.CurveSurfaceGroup.Ine W O δ) : π δ = 1 := by
  have key : ∀ r : T.M V, (r : T.KK) ∈ O.comap ι ↔ r ∈ W.1 := fun r => by
    rw [← hδ.1, ValuationSubring.mem_comap, ValuationSubring.mem_comap, h.alg]
  let O' : Place (Qb p) T.KK := ⟨O.comap ι, fun c => (key (algebraMap (Qb p) (T.M V) c)).2 (W.2.1 c),
    fun e => W.2.2 (eq_top_iff.2 fun r _ => (key r).1 (by rw [e]; exact ValuationSubring.mem_top _))⟩
  have := T.cusp O' ⟨SemidirectProduct.inl (π δ), (h.mem δ).1⟩ rfl fun z => by
    show ι z ∈ O ↔ ι _ ∈ O
    rw [← towerAction_eq_act_inl T.toPre0 (h.mem δ).1, ← h.act]
    exact hδ.2 _
  exact SemidirectProduct.inl_injective ((congrArg Subtype.val this).trans (map_one _).symm)

theorem map_eq_one_of_mem_inertia_generated (T : Pre A) {V : Subgroup X.F} {ι : T.KK →+* AlgebraicClosure (T.M V)} {π : GaM (T.M V) →* X.F}
    (h : towerEmbeddingOverFixedField T.toPre0 V ι π) (S : Finset (Place (Qb p) (T.M V))) (γ : GaM (T.M V)) (hγ : AbsoluteGrothendieck.CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ) :
    π γ = 1 := by
  refine AbsoluteGrothendieck.CurveSurfaceGroup.as_eq_one _ fun N hN hNo => ?_
  refine hγ (N.comap π) (hN.comap π) (hNo.preimage h.cont) ?_ fun W O δ _ hδ => ?_
  · obtain ⟨e, he⟩ := X.hyp.1.2.2.1 N hNo hN
    have h1 : (N.comap π).index ∣ p ^ e := by
      rw [Subgroup.index_comap, ← he]
      exact Subgroup.relIndex_dvd_index_of_normal _ _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 h1
    exact ⟨j, hj⟩
  · show π δ ∈ N
    rw [map_inertia_eq_one_of_towerEmbedding T h W O δ hδ]
    exact N.one_mem

theorem exists_tower_lift_of_section (T : Pre0 A) {V : Subgroup X.F} [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) {ι : T.KK →+* AlgebraicClosure (T.M V)} {π : GaM (T.M V) →* X.F}
    (h : towerEmbeddingOverFixedField T V ι π) : ∃ (B : Finset (AlgebraicClosure (T.M V))) (G2 : Subgroup (padicAbsGaloisGroup p)),
      IsOpen (G2 : Set (padicAbsGaloisGroup p)) ∧ ∀ (G : Subgroup (padicAbsGaloisGroup p)) (s : G →* RingAut (AlgebraicClosure (T.M V))),
        AbsoluteGrothendieck.CurveSurfaceGroup.Sec p (T.M V) s → G ≤ G2 → (∀ σ : G, ∀ z ∈ B, s σ z = z) → ∀ σ : G, ∃ e : T.E,
          (e : GaloisSemidirectProduct A).left ∈ V ∧ (((e : GaloisSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) = σ ∧ ∀ z, s σ (ι z) = ι (T.act e z) := by
  classical
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y0, hy0⟩ := Field.exists_primitive_element (RatFunc (Qb p)) (T.M V)
  let x0 : T.M V := algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X
  obtain ⟨N1, U1, a1, a2, a3⟩ := T.cont x0
  obtain ⟨N2, U2, b1, b2, b3⟩ := T.cont y0
  obtain ⟨U3, c1, c2⟩ := T.img (N1 ⊓ N2 ⊓ V) ((a1.inter b1).inter hV)
  refine ⟨{ι x0, ι y0}, U1 ⊓ U2 ⊓ U3, (a2.inter b2).inter c1, fun G s hs hle hB σ => ?_⟩
  obtain ⟨e, he1, he2⟩ := c2 σ (hle σ.2).2
  obtain ⟨a, ha⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_restr s hs.2.1
  obtain ⟨T1, hT1⟩ := h.ext (T.act e)
  have key : ∀ z : T.M V, T1 (algebraMap (T.M V) (AlgebraicClosure (T.M V)) z) =
      s σ (algebraMap (T.M V) (AlgebraicClosure (T.M V)) z) := fun z => by
    refine AbsoluteGrothendieck.CurveSurfaceGroup.as_ext (T1.toRingHom.comp (algebraMap (T.M V) (AlgebraicClosure (T.M V))))
      ((s σ).toRingHom.comp (algebraMap (T.M V) (AlgebraicClosure (T.M V)))) hy0 (fun c => ?_) ?_ ?_ z
    · refine Eq.trans ?_ (hs.1 σ c).symm
      show T1 _ = _
      rw [← h.alg, ← h.alg, hT1, ← he2]
      exact congrArg ι (T.semi e c)
    · show T1 (algebraMap _ _ x0) = s σ (algebraMap _ _ x0)
      rw [← h.alg, hT1, hB σ _ (by simp), a3 e he1.1.1 (he2 ▸ (hle σ.2).1.1)]
    · show T1 (algebraMap _ _ y0) = s σ (algebraMap _ _ y0)
      rw [← h.alg, hT1, hB σ _ (by simp), b3 e he1.1.2 (he2 ▸ (hle σ.2).1.2)]
  obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_quot T1 (s σ) (a σ) (fun z => (key z).trans (ha σ z)) (ha σ)
  refine ⟨⟨SemidirectProduct.inl (π δ), (h.mem δ).1⟩ * e, ?_, ?_, fun z => ?_⟩
  · simpa using V.mul_mem (h.mem δ).2 he1.2
  · simpa using he2
  · rw [← hδ, hT1, h.act, towerAction_eq_act_inl T (h.mem δ).1, map_mul]
    rfl

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure
