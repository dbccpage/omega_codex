import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.FrobeniusReciprocity02
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.TorusWeights
set_option autoImplicit false
open Matrix Complex
open scoped Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ExtremalWeightLine
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.ExteriorWeightCohomology UnitaryBaseChange.ExteriorMultiplicationMatrices UnitaryTraceFormula.WeylCharacterFormula₂ AutomorphicCohomology.ComplexPlaceStatements AutomorphicCohomology.PermutedWeightBasis AutomorphicCohomology.TorusWeightExponents AutomorphicCohomology.TorusWeightDegree
variable {N d d' : ℕ}

theorem eq_pos (π : Equiv.Perm (Fin N)) (S : Finset (Fin N × Fin N)) (h : ∀ c, wtS S c = twoRhoArrangement π c)
    (hc : S.card = N * (N - 1) / 2) : S = positivePairs (twoRhoArrangement π) := by
  have e1 := off_eq (twoRhoArrangement_inj π) (twoRhoArrangement_wt π) h
  rw [← e1]
  refine (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_).symm
  rw [hc, ← card_pos π, ← e1]
  exact le_rfl

theorem Am_deg {B1 : Matrix (Fin d) (Fin d) ℂ} {B2 : Matrix (Fin d') (Fin d') ℂ}
    {v : Finset (ιP N) × (Fin d × Fin d') → ℂ} {q} {D : ℕ}
    (hv : ∀ q, q.1.card ≠ D → v q = 0) (h : (WeightBasisChange B1 B2 *ᵥ v) q ≠ 0) : q.1.card = D := by
  by_contra hn
  apply h
  refine Finset.sum_eq_zero fun q' _ => ?_
  by_cases hc : q'.1.card = D
  · have : Lam (ReindexedBasisMatrix N) q.1 q'.1 = 0 := Lam_deg' _ _ _ (by rw [hc]; exact hn)
    simp [WeightBasisChange, kroneckerMap_apply, this]
  · simp only [hv q' hc, mul_zero]

theorem detect {ι : Type} [Fintype ι] [DecidableEq ι] {A A' : Matrix ι ι ℂ} (h1 : A * A' = 1) (h2 : A' * A = 1)
    (q0 : ι) : ∃ p0, ∀ v : ι → ℂ, (∀ q, q ≠ q0 → (A *ᵥ v) q = 0) → v p0 = 0 → v = 0 := by
  obtain ⟨p0, hp⟩ : ∃ p0, A' p0 q0 ≠ 0 := by
    by_contra hn
    push Not at hn
    have e := congrFun (congrFun h1 q0) q0
    simp [Matrix.mul_apply, hn] at e
  refine ⟨p0, fun v hv h0 => ?_⟩
  have e : ∀ p, v p = A' p q0 * (A *ᵥ v) q0 := fun p => by
    have e1 : (A' *ᵥ (A *ᵥ v)) p = v p := by rw [mulVec_mulVec, h2, one_mulVec]
    rw [← e1]
    refine Finset.sum_eq_single q0 (fun q _ hq => ?_) (fun hq => absurd (Finset.mem_univ _) hq)
    rw [hv q hq, mul_zero]
  have t : (A *ᵥ v) q0 = 0 := by
    rw [e p0] at h0
    exact (mul_eq_zero.1 h0).resolve_left hp
  funext p
  rw [e p, t, mul_zero, Pi.zero_apply]

theorem line {a b : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ} {s : ℝ}
    {c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')} (ha : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hb : DefiniteUnitaryGroup.IsHighestWeightRep b ξ') (hc : IsTensorCoefficientSystem ξ ξ' s c) :
    ∃ p0 : Finset (Sy.ιP N) × (Fin d × Fin d'),
    ∀ v, HasTorusWeight c (ArtinGalois.CochainHighestWeightDetection.k0 a b) v → (∀ q, q.1.card ≠ N * (N - 1) / 2 → v q = 0) → v p0 = 0 → v = 0 := by
  obtain ⟨B1, B1', x, k1, p1, p1', x0, xa, xs, t1⟩ := perm_basis ha (Equiv.refl _)
  obtain ⟨B2, B2', y, k2, p2, p2', y0, ya, ys, t2⟩ :=
    perm_basis hb ((Equiv.refl (Fin N)).trans Fin.revPerm)
  have hA := core hc p1 p1' p2 p2' t1 t2
  set q0 : Finset (ιP N) × (Fin d × Fin d') :=
    ((positivePairs (twoRhoArrangement (Equiv.refl _))).map (eN N).symm.toEmbedding, k1, k2) with hq0
  obtain ⟨p0, hp⟩ := detect (weightBasisChange_mul_Ai p1' p2') (ai_mul_am_eq_one p1 p2) q0
  refine ⟨p0, fun v hv hdeg h0 => hp v (fun q hq => ?_) h0⟩
  by_contra hu
  apply hq
  have w := wt_ne hA hv hu
  set π : Equiv.Perm (Fin N) := Equiv.refl _ with hπ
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
    omega
  have hSc : S.card = N * (N - 1) / 2 := by
    rw [hS, Finset.card_map]
    exact Am_deg hdeg hu
  have eS := eq_pos π S hw hSc
  have e1 : q.1 = (positivePairs (twoRhoArrangement π)).map (eN N).symm.toEmbedding := by
    rw [← eS, hS, Finset.map_map]
    simp
  exact Prod.ext e1 (Prod.ext k1e k2e)

end ArtinGaloisProofs.ExtremalWeightLine

namespace ArtinGalois.CochainHighestWeightDetection
theorem wtOne_holds : ArtinGalois.CochainHighestWeightDetection.WtOne := by
  unfold ArtinGalois.CochainHighestWeightDetection.WtOne
  intro N d d' a b ξ ξ' s c _ _ ha hb hc _
  exact ArtinGaloisProofs.ExtremalWeightLine.line ha hb hc
end ArtinGalois.CochainHighestWeightDetection
