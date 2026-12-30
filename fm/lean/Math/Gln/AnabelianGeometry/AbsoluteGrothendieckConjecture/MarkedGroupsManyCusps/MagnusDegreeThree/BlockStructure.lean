import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.InverseCuspGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation

namespace AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_sum_magnus_length_two_eq_zero {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (c : nonemptyWordLe R 2 → ℤ_[p])
    (h : ∀ v, ∑ i, c i * μ v i.1 = 0) : c = 0 := by
  have h1 : ∀ j, c (wordOfLetter j) = 0 := by
    intro j
    have e := h (b j : V)
    rw [hμ.2.2.2 j, sum_nonemptyWordLe_two] at e
    simpa [wordSeriesOnePlusX, wordOfLetter_val, wordOfPair_val] using e
  have h2 : ∀ j l, c (wordOfPair j l) = 0 := by
    intro j l
    have e := h ((b j : V) * (b l : V))
    rw [hμ.2.2.1, hμ.2.2.2 j, hμ.2.2.2 l, sum_nonemptyWordLe_two] at e
    simpa [wordSeriesMul, Finset.sum_range_succ, wordSeriesOnePlusX, wordOfLetter_val, wordOfPair_val, h1] using e
  funext w
  rcases nonemptyWordLe_two_cases w with ⟨i, rfl⟩ | ⟨i, l, rfl⟩
  · exact h1 i
  · exact h2 i l

theorem handle_word_injective {g n : ℕ} (m : ℕ) : Function.Injective (includeGenusWord (g := g) (n := n) m) := by
  intro a b h
  exact Subtype.ext (map_ab_inj (congrArg Subtype.val h))

theorem sum_handleWordMatrix_mul {g : ℕ} (m : ℕ) {M : Type} [CommRing M] (φ : ℤ_[p] →+* M)
    (f : nonemptyWordLe (g * 2 + m) 2 → M) (j : nonemptyWordLe (g * 2) 2) :
    ∑ i', φ (WordInclusionMatrix p m j i') * f i' = f (includeGenusWord m j) := by
  simp [WordInclusionMatrix, apply_ite φ]

theorem sum_mul_handleWordMatrix_handle {g : ℕ} (m : ℕ) {M : Type} [CommRing M] (φ : ℤ_[p] →+* M)
    (f : nonemptyWordLe (g * 2) 2 → M) (j : nonemptyWordLe (g * 2) 2) :
    ∑ j', f j' * φ (WordInclusionMatrix p m j' (includeGenusWord m j)) = f j := by
  simp [WordInclusionMatrix, apply_ite φ, (handle_word_injective m).eq_iff]

theorem sum_mul_handleWordMatrix_of_ne {g : ℕ} (m : ℕ) {M : Type} [CommRing M] (φ : ℤ_[p] →+* M)
    (f : nonemptyWordLe (g * 2) 2 → M) (i : nonemptyWordLe (g * 2 + m) 2) (hi : ∀ j', i ≠ includeGenusWord m j') :
    ∑ j', f j' * φ (WordInclusionMatrix p m j' i) = 0 := by
  simp [WordInclusionMatrix, hi]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V} {x : Fin (m + 1) → V}
  {μ : V → List (Fin (g * 2 + m)) → ℤ_[p]}
  {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2 + m) 2) (nonemptyWordLe (g * 2 + m) 2) ℤ_[p]}
  {B : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 2) (nonemptyWordLe (g * 2) 2) ℤ_[p]}

theorem inter0 (hμ : IsMagnusSeries₂ p (bs α β x) μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (hB : isMagnusCoordAction p ρ (magnusCoordHandleWords p μ) 2 B) (σ : H0) (j : nonemptyWordLe (g * 2) 2)
    (i : nonemptyWordLe (g * 2 + m) 2) :
    A σ (includeGenusWord m j) i = ∑ j', B σ j j' * WordInclusionMatrix p m j' i := by
  have hc := eq_zero_of_sum_magnus_length_two_eq_zero hμ (fun i => A σ (includeGenusWord m j) i - ∑ j', B σ j j' * WordInclusionMatrix p m j' i) (by
    intro v
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [← hA.1 σ v (includeGenusWord m j), Finset.sum_comm]
    have e : ∀ j', ∑ i, B σ j j' * WordInclusionMatrix p m j' i * μ v i.1 = B σ j j' * magnusCoordHandleWords p μ v j'.1 := by
      intro j'
      have := sum_handleWordMatrix_mul (p := p) m (RingHom.id ℤ_[p]) (fun i => μ v i.1) j'
      simp only [RingHom.id_apply] at this
      simp only [mul_assoc, ← Finset.mul_sum, this]
      rfl
    simp only [e]
    rw [← hB.1 σ v j]
    exact sub_self _)
  exact sub_eq_zero.1 (congrFun hc i)

theorem inter (hμ : IsMagnusSeries₂ p (bs α β x) μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (hB : isMagnusCoordAction p ρ (magnusCoordHandleWords p μ) 2 B) : ∀ σ ∈ H0, ∀ j i,
    ∑ i', padicIntToComplexPadic p (WordInclusionMatrix p m j i') * repMatrixComplexPadic p A σ i' i =
      ∑ j', repMatrixComplexPadic p B σ j j' * padicIntToComplexPadic p (WordInclusionMatrix p m j' i) := by
  intro σ hσ j i
  rw [sum_handleWordMatrix_mul (p := p) m (rankOneBaseCp p).ι (fun i' => repMatrixComplexPadic p A σ i' i) j]
  have h := congrArg (padicIntToComplexPadic p) (inter0 hμ hA hB ⟨σ, hσ⟩ j i)
  simp only [map_sum, map_mul] at h
  exact h

theorem blk_of (hN : SenDerivativeProperty p) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hμ : IsMagnusSeries₂ p (bs α β x) μ)
    (hA : isMagnusCoordAction p ρ μ 2 A) (hB : isMagnusCoordAction p ρ (magnusCoordHandleWords p μ) 2 B)
    {Θ : nonemptyWordLe (g * 2 + m) 2 → nonemptyWordLe (g * 2 + m) 2 → ℂ_[p]}
    {Θb : nonemptyWordLe (g * 2) 2 → nonemptyWordLe (g * 2) 2 → ℂ_[p]}
    (hΘ : isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ) (hΘb : isSenDerivMatrix p H0 (repMatrixComplexPadic p B) Θb) :
    Blk p Θ Θb := by
  have hNat := hN (nonemptyWordLe (g * 2 + m) 2) (nonemptyWordLe (g * 2) 2) H0 H0 H0 (repMatrixComplexPadic p A)
    (repMatrixComplexPadic p B) Θ Θb (WordInclusionMatrix p m) hH0 le_rfl le_rfl (inter hμ hA hB) hΘ hΘb
  have hrow : ∀ j i, Θ (includeGenusWord m j) i = ∑ j', Θb j j' * padicIntToComplexPadic p (WordInclusionMatrix p m j' i) := by
    intro j i
    rw [← hNat j i, sum_handleWordMatrix_mul (p := p) m (rankOneBaseCp p).ι (fun i' => Θ i' i) j]
  refine ⟨fun j j' => ?_, fun j i hi => ?_⟩
  · rw [hrow, sum_mul_handleWordMatrix_handle (p := p) m (rankOneBaseCp p).ι (fun k => Θb j k) j']
  · rw [hrow, sum_mul_handleWordMatrix_of_ne (p := p) m (rankOneBaseCp p).ι (fun k => Θb j k) i hi]

end

end AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
