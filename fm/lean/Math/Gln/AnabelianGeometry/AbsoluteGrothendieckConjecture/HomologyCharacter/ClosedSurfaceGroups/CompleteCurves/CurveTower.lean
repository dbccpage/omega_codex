import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TowerOfCompleteCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Embedding

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g hyp x α β)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers (QuotientBoundByGenus)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CompleteCurveConclusion
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CompleteCurveConclusion
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
export _root_.AbsoluteGrothendieck.CrossedProductTowers.LN (rootOfUnityPadicPow₂)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding.lnA
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding.lnA
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.SplitEmbeddingAuxiliary.SplitEmbeddingLemma
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.SplitEmbeddingAuxiliary.SplitEmbeddingLemma


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CompleteCurveConclusion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitTowerEmbedding AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.SplitEmbeddingAuxiliary.SplitEmbeddingLemma AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_last (hG : CrossedProductTowers.GaloisTheoryStatement p) (hGen : QuotientBoundByGenus p) : FullTowerIsCurveTower p := by
  classical
  intro X A T _ hE hg
  obtain ⟨ι, π, i1, i3, i4, i5, i6, -⟩ := exists_embedding_algebraicClosure_galois_proj T.toPre0 hG hE
  have hP : ProP p X.F := X.hyp.1.2.2.1
  have hker : ∀ γ, FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) (T.M ⊤))) γ → π γ = 1 := by
    intro γ hγ
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := π γ)) (Ne.symm hne)
    refine hN (hγ (N.toSubgroup.comap π) inferInstance (N.isOpen.preimage i3) ?_ ?_) rfl
    · rw [Subgroup.index_comap_of_surjective _ i4]
      exact hP _ N.isOpen inferInstance
    · intro a O' _ hO' δ hδ
      have h0 : ∀ r : T.M ⊤, (r : T.KK) ∈ O'.comap ι ↔ r ∈ a.1 := fun r => by
        rw [← hO', ValuationSubring.mem_comap, i1]; rfl
      let O1 : Place (Qb p) T.KK := ⟨O'.comap ι, fun c => (h0 (algebraMap (Qb p) (T.M ⊤) c)).mpr (a.2.1 c),
        fun ht => a.2.2 (eq_top_iff.mpr fun r _ => (h0 r).mp (ht ▸ ValuationSubring.mem_top _))⟩
      have h6 := T.cusp O1 ⟨SemidirectProduct.inl (π δ), mem_geometric_of_eq_top _ hE _⟩ rfl fun z => by
        show ι z ∈ O' ↔ ι (lnA T.toPre0 hE (π δ) z) ∈ O'
        rw [← i5]
        exact hδ _
      have h7 : π δ = 1 := SemidirectProduct.inl_injective ((congrArg Subtype.val h6).trans (map_one _).symm)
      show π δ ∈ N.toSubgroup
      rw [h7]
      exact one_mem _
  obtain ⟨g1, g2⟩ := hGen X.hyp.1.1 (T.M ⊤) X.F X.g X.α X.β π hP X.hyp.2.1 i3 i4 hker
  let el : A.G1 →* T.E := SemidirectProduct.inr.codRestrict T.E fun _ => hE ▸ Subgroup.mem_top _
  have hel : ∀ (σ : A.G1) (g : X.F) z, T.act (el σ) (lnA T.toPre0 hE g z) =
      lnA T.toPre0 hE (A.ρ1 σ g) (T.act (el σ) z) := fun σ => by
    let e : T.E := el σ
    have he : ∀ (g : X.F) z, T.act e (lnA T.toPre0 hE g z) = lnA T.toPre0 hE (A.ρ1 σ g) (T.act e z) := by
      intro g z
      have h6 : e * ⟨SemidirectProduct.inl g, mem_geometric_of_eq_top _ hE g⟩ = ⟨SemidirectProduct.inl (A.ρ1 σ g), mem_geometric_of_eq_top _ hE _⟩ * e := by
        apply Subtype.ext
        show SemidirectProduct.inr σ * SemidirectProduct.inl g =
          SemidirectProduct.inl (A.ρ1 σ g) * (SemidirectProduct.inr σ : GaloisSemidirectProduct A)
        rw [SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]
      have h7 := congrArg (fun u => T.act u z) h6
      simp only [map_mul] at h7
      exact h7
    exact he
  have hM : ∀ (σ : A.G1) (r : T.M ⊤), T.act (el σ) r ∈ T.M ⊤ := fun σ r => (mem_fixedField_iff_fullAction₂ _ hE ⊤ _).2 fun d _ => by
    obtain ⟨d, rfl⟩ := (A.ρ1 σ).surjective d
    rw [← hel, (mem_fixedField_iff_fullAction₂ _ hE ⊤ _).1 r.2 d trivial]
  have hinv : ∀ (σ : A.G1) z, T.act (el σ⁻¹) (T.act (el σ) z) = z := fun σ z => by
    rw [← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]; rfl
  let a : A.G1 →* RingAut (T.M ⊤) := MonoidHom.mk' (fun σ =>
    { toFun := fun r => ⟨_, hM σ r⟩
      invFun := fun r => ⟨_, hM σ⁻¹ r⟩
      left_inv := fun r => Subtype.ext (hinv σ r)
      right_inv := fun r => Subtype.ext (by simpa using hinv σ⁻¹ r)
      map_mul' := fun r r' => Subtype.ext (map_mul (T.act (el σ)) (r : T.KK) r')
      map_add' := fun r r' => Subtype.ext (map_add (T.act (el σ)) (r : T.KK) r') }) fun σ τ =>
    RingEquiv.ext fun r => Subtype.ext (by
      change T.act (el (σ * τ)) r = T.act (el σ) (T.act (el τ) r)
      rw [map_mul, map_mul]; rfl)
  refine ⟨T.M ⊤, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Fin.elim0, ∅, π,
    a, AbsoluteGrothendieck.CrossedProductTowers.LN.rootOfUnityPadicPow₂ p 1, le_antisymm hg g1, fun c => c.elim0, fun V => by simp, i3, i4,
    fun γ => ⟨g2 hg γ, hker γ⟩, fun z => ?_, fun σ => ⟨fun s => Subtype.ext (T.semi (el σ) s), fun c => c.elim0, ?_⟩,
    AbsoluteGrothendieck.CrossedProductTowers.LN.rootOfUnityPadicPow_primitive_compatible p 1, fun c => c.elim0⟩
  · obtain ⟨N, U, -, u1, u2⟩ := T.cont z
    exact ⟨U, u1, fun σ hσ => Subtype.ext (u2 (el σ) N.one_mem hσ)⟩
  · obtain ⟨T1, hT⟩ := i6 (T.act (el σ))
    refine ⟨T1, fun z => by rw [← i1, hT, ← i1]; rfl, fun γ γ' hγ => ?_⟩
    refine eq_of_fullAction_eq₂ T.toPre0 hE fun z => ι.injective ?_
    obtain ⟨z, rfl⟩ := (T.act (el σ)).surjective z
    rw [← i5, ← hT, hγ, i5, hT, hel]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CompleteCurveConclusion
