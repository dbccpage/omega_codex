import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.InvariantCochainBoundStatement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Frobenius.InertiaFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.WeightLine
set_option autoImplicit false
open Matrix Complex
open scoped Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_CoBound
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.ExteriorWeightCohomology UnitaryBaseChange.ExteriorMultiplicationMatrices UnitaryTraceFormula.WeylCharacterFormula₂ AutomorphicCohomology.ComplexPlaceStatements AutomorphicCohomology.PermutedWeightBasis AutomorphicCohomology.TorusWeightExponents AutomorphicCohomology.TorusWeightDegree
variable {N d d' : ℕ}

theorem split (π : Equiv.Perm (Fin N)) (S : Finset (Fin N × Fin N)) (h : ∀ c, wtS S c = twoRhoArrangement π c) :
    positivePairs (twoRhoArrangement π) ∪ (Finset.univ.filter fun i => (i, i) ∈ S).image (fun i => (i, i)) = S := by
  have e1 := off_eq (twoRhoArrangement_inj π) (twoRhoArrangement_wt π) h
  rw [← e1]
  ext x
  obtain ⟨i, j⟩ := x
  simp only [Finset.mem_union, offDiagonalPart, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨k, hk, rfl, rfl⟩)
    · exact h.1
    · exact hk
  · intro h
    by_cases e : i = j
    · subst e
      exact Or.inr ⟨i, h, rfl, rfl⟩
    · exact Or.inl ⟨h, e⟩

theorem exists_small_index_set_detecting_extremal_weight {a b : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ} {s : ℝ}
    {c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')} (ha : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hb : DefiniteUnitaryGroup.IsHighestWeightRep b ξ') (hc : IsTensorCoefficientSystem ξ ξ' s c) :
    ∃ (T : Finset (Finset (Sy.ιP N) × (Fin d × Fin d')))
      (A : Matrix (Finset (Sy.ιP N) × (Fin d × Fin d')) (Finset (Sy.ιP N) × (Fin d × Fin d')) ℂ),
      T.card ≤ 2 ^ N ∧ ∀ v, HasTorusWeight c (ArtinGalois.CochainHighestWeightDetection.k0 a b) v → (∀ q ∈ T, (A *ᵥ v) q = 0) → v = 0 := by
  classical
  obtain ⟨B1, B1', x, k1, p1, p1', x0, xa, xs, t1⟩ := perm_basis ha (Equiv.refl _)
  obtain ⟨B2, B2', y, k2, p2, p2', y0, ya, ys, t2⟩ :=
    perm_basis hb ((Equiv.refl (Fin N)).trans Fin.revPerm)
  have hA := core hc p1 p1' p2 p2' t1 t2
  set π : Equiv.Perm (Fin N) := Equiv.refl _ with hπ
  refine ⟨(Finset.univ : Finset (Fin N)).powerset.image fun D =>
      ((positivePairs (twoRhoArrangement π) ∪ D.image fun i => (i, i)).map (eN N).symm.toEmbedding, k1, k2), WeightBasisChange B1' B2',
    Finset.card_image_le.trans (by simp), fun v hv h0 => ?_⟩
  suffices hz : WeightBasisChange B1' B2' *ᵥ v = 0 by
    have e : v = InverseBasisChangeMatrix B1 B2 *ᵥ (WeightBasisChange B1' B2' *ᵥ v) := by
      rw [mulVec_mulVec, ai_mul_am_eq_one p1 p2, one_mulVec]
    rw [e, hz, mulVec_zero]
  funext q
  by_contra hu
  apply hu
  have w := wt_ne hA hv hu
  set S := q.1.map (eN N).toEmbedding with hS
  have w' : ∀ i, wtS S i + x q.2.1 i - y q.2.2 i = a (π i) - b (π i).rev + twoRhoArrangement π i := fun i => by
    have e4 : ArtinGalois.CochainHighestWeightDetection.k0 a b i + (wtS S i + x q.2.1 i - y q.2.2 i) = 0 := w i
    simp only [ArtinGalois.CochainHighestWeightDetection.k0, twoRhoArrangement, hπ, Equiv.refl_apply] at e4 ⊢
    omega
  have hX : ∑ i, x q.2.1 i * rr N (π i) ≤ pr a (rr N) := xa _ _ strictAnti_rr.antitone
  have hY : ∑ i, y q.2.2 i * rr N (π i).rev ≤ pr b (rr N) := ya _ _ strictAnti_rr.antitone
  obtain ⟨fX, fY⟩ := force π S hX hY w'
  have k1e : q.2.1 = k1 := by
    by_contra hn
    have : ∑ i, x q.2.1 i * rr N (π i) < pr a (rr N) := xs _ hn _ strictAnti_rr
    omega
  have k2e : q.2.2 = k2 := by
    by_contra hn
    have : ∑ i, y q.2.2 i * rr N (π i).rev < pr b (rr N) := ys _ hn _ strictAnti_rr
    omega
  have hw : ∀ i, wtS S i = twoRhoArrangement π i := fun i => by
    have e1 := w' i
    have y1 := y0 i
    simp only [Equiv.trans_apply, Fin.revPerm_apply] at y1
    rw [k1e, k2e, x0, y1] at e1
    simp only [hπ, Equiv.refl_apply] at e1 ⊢
    omega
  refine h0 q (Finset.mem_image.2 ⟨Finset.univ.filter fun i => (i, i) ∈ S, by simp, ?_⟩)
  refine Prod.ext ?_ (Prod.ext k1e.symm k2e.symm)
  show (positivePairs (twoRhoArrangement π) ∪ _).map _ = q.1
  rw [split π S hw, hS, Finset.map_map]
  simp

end ArtinAllFieldsLemmas.JO3_d11_CoBound

namespace ThetaMeasures
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open AutomorphicCohomology.ComplexPlaceStatements

theorem coBound_holds : ThetaMeasures.CoBound := by
  unfold ThetaMeasures.CoBound
  intro N d d' a b ξ ξ' s c Y u₀ _ _ ha hb hc _ hu hm hs
  have hF := ArtinGalois.CochainHighestWeightDetection.inertia_frobenius_holds
  unfold ArtinGalois.CochainHighestWeightDetection.FrobeniusReciprocityCochains at hF
  obtain ⟨ev, hev⟩ := hF N (Fin d × Fin d') c Y u₀ (ArtinGalois.CochainHighestWeightDetection.k0 a b) hu hm hs
  obtain ⟨T, A, hT, hdet⟩ := ArtinAllFieldsLemmas.JO3_d11_CoBound.exists_small_index_set_detecting_extremal_weight ha hb hc
  let L : c.RelativeLieCochains (ur Y) →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun x q => (A *ᵥ fun p => ev (x.1 p)) q.1
      map_add' := fun x y => by
        funext q
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        funext q
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx =>
    Subtype.ext ((hev x.1 x.2).2 (hdet _ (hev x.1 x.2).1 fun q hq => congrFun hx ⟨q, hq⟩))
  refine (LinearMap.rank_le_of_injective L hL).trans ?_
  rw [rank_fun', Fintype.card_coe]
  exact_mod_cast hT

end ThetaMeasures
