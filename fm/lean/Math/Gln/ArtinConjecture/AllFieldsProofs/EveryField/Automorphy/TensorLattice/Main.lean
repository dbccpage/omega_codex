import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.TowerIsomorphism
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.CompactInductionTensor
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.SemilinearTensor
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.Algebraicity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.EfAuto.S1OffLatP
open CategoryTheory MonoidalCategory ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An ArtinSoluble.L ArtinSoluble.L.Loc

theorem not_isUnit_p {p : ℕ} [Fact p.Prime] {E : PField p} (B : EveryFieldAutomorphy.Dom E) : ¬ IsUnit (p : B) := by
  intro h
  have h' : IsUnit (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E) B (p : EveryFieldAutomorphy.IntegerSubring₂ E)) := by rwa [map_natCast]
  obtain ⟨u, hu⟩ := (isUnit_of_map_unit (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E) B) _ h').exists_left_inv
  have hu1 : ‖(u : PadicAlgCl p)‖ ≤ 1 := (show (u : PadicAlgCl p) ∈ E ∧ ‖(u : PadicAlgCl p)‖ ≤ 1 from u.2).2
  have n : ‖((u * (p : EveryFieldAutomorphy.IntegerSubring₂ E) : EveryFieldAutomorphy.IntegerSubring₂ E) : PadicAlgCl p)‖ < 1 := by
    rw [Subring.coe_mul, norm_mul, Subring.coe_natCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans_lt ((Pow.norm_p p (PadicAlgCl p)).trans_lt (Pow.inv_p_lt p))
  rw [hu] at n
  simp at n

abbrev blockWeights₄ {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) (𝒱' : Weight D.N) (u : V.ι) :
    Emb p (V.𝒦 u) → Weight D.N := fun σ => if ArtinSoluble.L.side σ = V.s u then V.𝒱 else 𝒱'

abbrev lat {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) (𝒱' : Weight D.N) (V' : Places p 𝔫.K)
    {R : Type} [CommRing R] (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (j' : ∀ u, NormalClosureIntegers (V'.𝒦 u) →+* R) :
    Rep.{0} R (grp V.set V'.set (V.J D.N) (V'.J D.N)) :=
  tens (V.rep fun u => LocalMonoidModule.rows' (blockWeights₄ V 𝒱' u) (V.k u) (j u)) (V'.rep (V'.alg V.𝒱 (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.kOff 𝔫 V V') j'))

theorem set_sub_wild {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) :
    V.set ⊆ ArtinAllFields.Cx.wild p 𝔫.K := by
  rintro _ ⟨u, rfl⟩
  rw [← V.pl_eq u 0]
  exact (Sh.Num.stagePlace_wild 𝔫 _ 0).1.2 (V.idx u).1.2

set_option maxHeartbeats 2000000 in
theorem offLatticeOfThreePieces_holds : OffLatticeOfThreePieces := by
  intro hT hA hS p _ D 𝔫 V S δ ρ L hC 𝒱' V' hV' jB hjB ι hLat
  have hsub := set_sub_wild V
  have dis : Disjoint V.set V'.set := by rw [hV']; exact Set.disjoint_sdiff_right
  have hU : V.set ∪ V'.set = ArtinAllFields.Cx.wild p 𝔫.K := by rw [hV', Set.union_sdiff_cancel hsub]
  have hJ : Sh.IsCompactOpenSubgroupAt (ArtinAllFields.Cx.wild p 𝔫.K) (grp V.set V'.set (V.J D.N) (V'.J D.N)) :=
    hU ▸ isCompactOpenSubgroupAt_union dis V.isCompactOpenSubgroupAt_J V'.isCompactOpenSubgroupAt_J
  have nil (j : ℕ) : IsNilpotent (p : Sh.TruncatedStageRing L.B j) := (Sh.isSt_st (p := p) (not_isUnit_p L.B) j).nil
  let fC : L.B →+* ℂ := (ι : PadicAlgCl p →+* ℂ).comp L.b.f
  have semi := fun {R' : Type} [CommRing R'] (f : L.B →+* R') =>
    hS V.toPlaces V' f (fun u => LocalMonoidModule.rows' (blockWeights₄ V 𝒱' u) (V.k u) (L.j u))
      (fun u => LocalMonoidModule.rows' (blockWeights₄ V 𝒱' u) (V.k u) (f.comp (L.j u))) (V'.alg V.𝒱 (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.kOff 𝔫 V V') jB)
      (V'.alg V.𝒱 (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.kOff 𝔫 V V') fun u => f.comp (jB u))
      (act_rows' V.toPlaces (blockWeights₄ V 𝒱') V.k L.j) (act_rows' V.toPlaces (blockWeights₄ V 𝒱') V.k fun u => f.comp (L.j u))
      (act_alg V' V.𝒱 _ jB) (act_alg V' V.𝒱 _ fun u => f.comp (jB u))
      (fun u => baseChangeRowVectors (blockWeights₄ V 𝒱' u) (V.k u) (L.j u) f) (fun u => LocalMonoidModule.baseChangeRows V.𝒱 _ (jB u) f)
      (fun u => (inferInstance : Module.Finite L.B ((∀ σ, (blockWeights₄ V 𝒱' u σ).d) → L.B)))
      (fun u => (inferInstance : Module.Finite L.B ((Emb p (V'.𝒦 u) → V.𝒱.d) → L.B)))
  obtain ⟨⟨wc, bcc⟩, fin⟩ := semi fC
  have free : Module.Free L.B (lat V 𝒱' V' L.j jB) := by
    obtain ⟨_, b₀, -, -⟩ := bcc
    exact Module.Free.of_basis b₀
  have alg := hA 𝔫 V.toPlaces V' (blockWeights₄ V 𝒱') V.k V.𝒱 (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.kOff 𝔫 V V') ι (fun u => fC.comp (L.j u))
    (fun u => fC.comp (jB u)) (fun u a => congrArg ι (L.j_eq u a)) (fun u a => congrArg ι (hjB u a))
  have H := hLat (grp V.set V'.set (V.J D.N) (V'.J D.N)) hJ (lat V 𝒱' V' L.j jB) free fin _ wc bcc alg
    (fun j => lat V 𝒱' V' (fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B j)).comp (L.j u)) fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B j)).comp (jB u))
    (fun j => (semi (algebraMap L.B (Sh.TruncatedStageRing L.B j))).1.choose) (fun j => (semi (algebraMap L.B (Sh.TruncatedStageRing L.B j))).1.choose_spec)
  have E : ∀ i : Sh.StageIndex₂, Nonempty (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.LatTw 𝔫 L.B (grp V.set V'.set (V.J D.N) (V'.J D.N))
      (fun j => lat V 𝒱' V' (fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B j)).comp (L.j u))
        fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B j)).comp (jB u)) i ≅ ArtinAllFieldsProofs.EfAuto.AlgebraicModule.TwInd 𝔫 S V L 𝒱' V' jB i) := by
    intro i
    have e := hT dis V.isCompactOpenSubgroupAt_J V'.isCompactOpenSubgroupAt_J
      (V.rep fun u => LocalMonoidModule.rows' (blockWeights₄ V 𝒱' u) (V.k u) ((algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u)))
      (V'.rep (V'.alg V.𝒱 (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.kOff 𝔫 V V') fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)))
      (good_rows' V.toPlaces (blockWeights₄ V 𝒱') V.k _ (nil i.1)).isSm_rep (V'.good_alg V.𝒱 _ _ (nil i.1)).isSm_rep
    rw [hU] at e
    exact ⟨Sh.one.mapIso (Classical.choice e).symm⟩
  exact isAbsentAtWildLevel_of_iso 𝔫 S _ (towerIso fun i => Classical.choice (E i)) ρ H

theorem smoothCompactInductionTensor_holds : SmoothCompactInductionTensor := by
  intro K _ _ N R _ T₁ T₂ dis J₁ J₂ h₁ h₂ W₁ W₂ sm₁ sm₂
  exact compactInduction_tensor_iso dis h₁ h₂ W₁ W₂ sm₁ sm₂

theorem algAtP_holds : AlgAtP := by
  intro p _ D 𝔫 V₁ V₂ 𝒲 k₁ 𝒱 k₂ ι j₁ j₂ hj₁ hj₂
  exact algAt 𝔫 V₁ V₂ 𝒲 k₁ 𝒱 k₂ ι j₁ j₂ hj₁ hj₂

theorem s1OffLat_of_algAt (h : AlgAtP) : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.S1OffLat := offLatticeOfThreePieces_holds smoothCompactInductionTensor_holds h semiTensP_holds

end ArtinAllFieldsProofs.EfAuto.S1OffLatP

namespace ArtinAllFieldsProofs.EfAuto.fa

theorem S1OffLat_holds : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.S1OffLat :=
  ArtinAllFieldsProofs.EfAuto.S1OffLatP.s1OffLat_of_algAt ArtinAllFieldsProofs.EfAuto.S1OffLatP.algAtP_holds

end ArtinAllFieldsProofs.EfAuto.fa
