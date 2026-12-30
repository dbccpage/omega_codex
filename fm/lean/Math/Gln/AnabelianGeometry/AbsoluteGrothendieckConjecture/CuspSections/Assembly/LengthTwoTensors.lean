import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Gauge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.SpanUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Reduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.DerivativeNaturality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part03
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionDerivative
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isDiagonalisableIntEigen_of_span_eq_top {I : Type} [Fintype I] (Θ : I → I → ℂ_[p])
    (h : Submodule.span ℂ_[p] {u | ∃ k : ℤ, infiniteMatrixMulVec p Θ u = (k : ℂ_[p]) • u} = ⊤) :
    isDiagonalisableIntEigen p Θ := by
  obtain ⟨f, hf, hs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p]
    {u | ∃ k : ℤ, infiniteMatrixMulVec p Θ u = (k : ℂ_[p]) • u}
  choose k hk using hf
  refine ⟨_, f, k, hk, fun v => ?_⟩
  have hv : v ∈ Submodule.span ℂ_[p] (Set.range f) := by rw [hs, h]; trivial
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
  exact ⟨t, ht.symm⟩

theorem sum_nonemptyWordLe_two₂ {R : ℕ} (F : nonemptyWordLe R 2 → ℂ_[p]) :
    ∑ w, F w = ∑ i, F (wordOfLetter i) + ∑ i, ∑ l, F (wordOfPair i l) := by
  rw [← (letterPairEquivWord R).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem nonemptyWordLe_two_ext {R : ℕ} {u v : nonemptyWordLe R 2 → ℂ_[p]} (h1 : ∀ i, u (wordOfLetter i) = v (wordOfLetter i))
    (h2 : ∀ i l, u (wordOfPair i l) = v (wordOfPair i l)) : u = v := by
  funext w
  obtain ⟨x, rfl⟩ := (letterPairEquivWord R).surjective w
  rcases x with i | ⟨i, l⟩
  · exact h1 i
  · exact h2 i l

def lengthTwoTensor {R : ℕ} (y y' : Fin R → ℂ_[p]) : nonemptyWordLe R 2 → ℂ_[p] := fun w =>
  Sum.elim (fun _ => 0) (fun x => y x.1 * y' x.2) (wordToLetterPair w)

theorem lengthTwoTensor_wordOfLetter {R : ℕ} (y y' : Fin R → ℂ_[p]) (i : Fin R) : lengthTwoTensor p y y' (wordOfLetter i) = 0 := rfl
theorem lengthTwoTensor_wordOfPair {R : ℕ} (y y' : Fin R → ℂ_[p]) (i l : Fin R) :
    lengthTwoTensor p y y' (wordOfPair i l) = y i * y' l := rfl

theorem isDiagonalisableIntEigen_of_letter_span {R : ℕ} (Θ : nonemptyWordLe R 2 → nonemptyWordLe R 2 → ℂ_[p])
    (ha : ∀ i j k, Θ (wordOfLetter i) (wordOfPair j k) = 0)
    (hb : ∀ i l j k, Θ (wordOfPair i l) (wordOfPair j k) =
      lengthOneBlock p Θ i j * (if l = k then 1 else 0) + (if i = j then 1 else 0) * lengthOneBlock p Θ l k)
    (hs : Submodule.span ℂ_[p] {y : Fin R → ℂ_[p] | ∃ (u : nonemptyWordLe R 2 → ℂ_[p]) (k : ℤ),
      infiniteMatrixMulVec p Θ u = (k : ℂ_[p]) • u ∧ y = fun i => u (wordOfLetter i)} = ⊤) : isDiagonalisableIntEigen p Θ := by
  classical
  apply isDiagonalisableIntEigen_of_span_eq_top
  set E := Submodule.span ℂ_[p] {u | ∃ k : ℤ, infiniteMatrixMulVec p Θ u = (k : ℂ_[p]) • u} with hE
  set S := {y : Fin R → ℂ_[p] | ∃ (u : nonemptyWordLe R 2 → ℂ_[p]) (k : ℤ),
      infiniteMatrixMulVec p Θ u = (k : ℂ_[p]) • u ∧ y = fun i => u (wordOfLetter i)} with hS
  have hev : ∀ y ∈ S, ∃ k : ℤ, ∀ i, ∑ j, lengthOneBlock p Θ i j * y j = k * y i := by
    rintro y ⟨u, k, hu, rfl⟩
    refine ⟨k, fun i => ?_⟩
    have := congrFun hu (wordOfLetter i)
    rw [app_eq, sum_nonemptyWordLe_two₂] at this
    simpa [ha, lengthOneBlock] using this
  have hT : ∀ y y', lengthTwoTensor p y y' ∈ E := by
    intro y y'
    have hy : y ∈ Submodule.span ℂ_[p] S := by rw [hs]; trivial
    have hy' : y' ∈ Submodule.span ℂ_[p] S := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      induction hy' using Submodule.span_induction with
      | mem y' hy' =>
        obtain ⟨k, hk⟩ := hev y hy
        obtain ⟨k', hk'⟩ := hev y' hy'
        refine Submodule.subset_span ⟨k + k', nonemptyWordLe_two_ext p (fun i => ?_) fun i l => ?_⟩
        · rw [app_eq, sum_nonemptyWordLe_two₂]; simp [ha, lengthTwoTensor_wordOfLetter]
        · rw [app_eq, sum_nonemptyWordLe_two₂]
          simp only [lengthTwoTensor_wordOfLetter, lengthTwoTensor_wordOfPair, hb, mul_zero, Finset.sum_const_zero, zero_add, add_mul,
            Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul, Int.cast_add, mul_ite, ite_mul,
            mul_one, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          rw [Finset.sum_comm (f := fun j k => if i = j then lengthOneBlock p Θ l k * (y j * y' k) else 0)]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
          have e1 : ∑ j, lengthOneBlock p Θ i j * (y j * y' l) = (k * y i) * y' l := by
            rw [← hk, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          have e2 : ∑ j, lengthOneBlock p Θ l j * (y i * y' j) = y i * (k' * y' l) := by
            rw [← hk', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [e1, e2]; ring
      | zero =>
        rw [show lengthTwoTensor p y 0 = 0 from nonemptyWordLe_two_ext p (fun _ => rfl) fun _ _ => by simp [lengthTwoTensor_wordOfPair]]
        exact E.zero_mem
      | add a b _ _ h1 h2 =>
        rw [show lengthTwoTensor p y (a + b) = lengthTwoTensor p y a + lengthTwoTensor p y b from
          nonemptyWordLe_two_ext p (fun _ => by simp [lengthTwoTensor_wordOfLetter]) fun _ _ => by simp [lengthTwoTensor_wordOfPair, mul_add]]
        exact E.add_mem h1 h2
      | smul c a _ h1 =>
        rw [show lengthTwoTensor p y (c • a) = c • lengthTwoTensor p y a from
          nonemptyWordLe_two_ext p (fun _ => by simp [lengthTwoTensor_wordOfLetter]) fun _ _ => by simp [lengthTwoTensor_wordOfPair, mul_left_comm]]
        exact E.smul_mem c h1
    | zero =>
      rw [show lengthTwoTensor p 0 y' = 0 from nonemptyWordLe_two_ext p (fun _ => rfl) fun _ _ => by simp [lengthTwoTensor_wordOfPair]]
      exact E.zero_mem
    | add a b _ _ h1 h2 =>
      rw [show lengthTwoTensor p (a + b) y' = lengthTwoTensor p a y' + lengthTwoTensor p b y' from
        nonemptyWordLe_two_ext p (fun _ => by simp [lengthTwoTensor_wordOfLetter]) fun _ _ => by simp [lengthTwoTensor_wordOfPair, add_mul]]
      exact E.add_mem h1 h2
    | smul c a _ h1 =>
      rw [show lengthTwoTensor p (c • a) y' = c • lengthTwoTensor p a y' from
        nonemptyWordLe_two_ext p (fun _ => by simp [lengthTwoTensor_wordOfLetter]) fun _ _ => by simp [lengthTwoTensor_wordOfPair, mul_assoc]]
      exact E.smul_mem c h1
  have hlift : ∀ y : Fin R → ℂ_[p], ∃ u ∈ E, ∀ i, u (wordOfLetter i) = y i := by
    intro y
    have hy : y ∈ Submodule.span ℂ_[p] S := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, k, hu, rfl⟩ := hy
      exact ⟨u, Submodule.subset_span ⟨k, hu⟩, fun _ => rfl⟩
    | zero => exact ⟨0, E.zero_mem, fun _ => rfl⟩
    | add a b _ _ h1 h2 =>
      obtain ⟨u, hu, h⟩ := h1
      obtain ⟨v, hv, h'⟩ := h2
      exact ⟨u + v, E.add_mem hu hv, fun i => by simp [h, h']⟩
    | smul c a _ h1 =>
      obtain ⟨u, hu, h⟩ := h1
      exact ⟨c • u, E.smul_mem c hu, fun i => by simp [h]⟩
  rw [eq_top_iff]
  intro v _
  obtain ⟨u, hu, h⟩ := hlift fun i => v (wordOfLetter i)
  have : v = u + ∑ i, lengthTwoTensor p (Pi.single i 1) fun l => v (wordOfPair i l) - u (wordOfPair i l) :=
    nonemptyWordLe_two_ext p (fun i => by simp [Finset.sum_apply, lengthTwoTensor_wordOfLetter, h]) fun i l => by
      simp [Finset.sum_apply, lengthTwoTensor_wordOfPair, Pi.single_apply]
  rw [this]
  exact E.add_mem hu (E.sum_mem fun i _ => hT _ _)

def topInc {R : ℕ} (w : nonemptyWordLe R 2) : W0 R 2 := ⟨w.1, w.2.2⟩

theorem top_bridge {H H2 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
    {ρ : H →* MulAut V} {R : ℕ} {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}
    (hμ : IsMagnusSeries₂ p b μ) {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe R 2) (nonemptyWordLe R 2) ℤ_[p]}
    (hA : isMagnusCoordAction p ρ μ 2 A) (ho2 : IsOpen (H2 : Set (padicInertiaSubgroup p)))
    {Θ' : nonemptyWordLe R 2 → nonemptyWordLe R 2 → ℂ_[p]} (hΘ' : isSenDerivMatrix p H2 (repMatrixComplexPadic p A) Θ')
    {Θ : W0 R 2 → W0 R 2 → ℂ_[p]} (hΘ : Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ) :
    ∀ u, infiniteMatrixMulVec p Θ' (fun j => u (topInc j)) = fun j => infiniteMatrixMulVec p Θ u (topInc j) := by
  classical
  obtain ⟨H1, B, ho, hle, hBm, -, hD⟩ := hΘ
  let L : nonemptyWordLe R 2 → W0 R 2 → ℤ_[p] := fun j i => if i = topInc j then 1 else 0
  have hio : ∀ j i, padicIntToComplexPadic p (L j i) = if i = topInc j then 1 else 0 := by
    intro j i; simp only [L, padicIntToComplexPadic]; split_ifs <;> simp
  have hN := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p (W0 R 2) (nonemptyWordLe R 2) (H1 ⊓ H2) H1 H2 (repMatrixComplexPadic p B) (repMatrixComplexPadic p A) Θ Θ' L
    (ho.inter ho2) inf_le_left inf_le_right (fun σ hσ2 j i => by
      have hσ := hσ2.1
      have h3 := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_mat_Z p hμ 2 (fun j i => B σ (topInc j) i)
        (fun j i => ∑ j', A σ j j' * L j' i) (fun v j => by
          have e1 := hBm ⟨σ, hle hσ⟩ hσ v (topInc j)
          have e2 := hA.1 ⟨σ, hle hσ⟩ v j
          rw [inv_one, one_mul, mul_one] at e1
          refine e1.symm.trans (e2.trans ?_)
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp only [L, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          rfl)
      have h4 := congrArg (padicIntToComplexPadic p) (congrFun (congrFun h3 j) i)
      simp only [padicIntToComplexPadic, map_sum, map_mul] at h4
      simp only [hio, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [← hio]
      exact h4) hD hΘ'
  intro u
  funext j
  rw [app_eq, app_eq]
  have : ∀ i, Θ (topInc j) i = ∑ j', Θ' j j' * if i = topInc j' then 1 else 0 := by
    intro i
    have := hN j i
    simp only [hio, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this
  simp only [this, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp

theorem hodgeTate_of_eigenvector_span : HodgeTateOfEigenvectorSpan p := by
  classical
  intro H V _ _ _ _ _ _ ρ R b μ hB hμ Θ hΘ hK
  obtain ⟨A, hA⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusCoordRepAnyBasis_holds p H V ρ R b hB μ hμ 2
  obtain ⟨Θ', hΘ'⟩ := continuousRep_has_derivative (p := p) (nonemptyWordLe R 2) H A hB.1 hB.2.1 hA.2.2
  obtain ⟨h2a, h2b⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.derivTensorSumAnyBasis_holds p H V ρ R b μ A Θ' ⟨hB, hμ, hA, hΘ'⟩
  have happ := top_bridge p hμ hA hB.2.1 hΘ' hΘ
  have hss : isDiagonalisableIntEigen p Θ' := isDiagonalisableIntEigen_of_letter_span p Θ' h2a h2b (by
    rw [eq_top_iff, ← hK]
    refine Submodule.span_mono ?_
    rintro y ⟨u, k, hu, rfl⟩
    exact ⟨fun j => u (topInc j), k, by rw [happ, hu]; rfl, rfl⟩)
  obtain ⟨H', hH'o, hH'1, n, c, k, hc, hspan⟩ :=
    action_eigenvectors_of_operator_eigenvectors p (nonemptyWordLe R 2) H H A Θ' hB.1 hB.2.1 le_rfl hA.2.2 hΘ' hss
  obtain ⟨heig, hsp⟩ := eigenCovectorTransfer_holds (p := p) H V R ρ μ A hA.1 H' n c k hc hspan
  refine ⟨H', hH'o, hH'1, fun f hf => ?_⟩
  obtain ⟨d, rfl⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.exists_eq_magnusCoordCombination_of_isPoly2 p hB.2.2.1 hB.2.2.2.1 μ hμ f hf
  obtain ⟨t, ht⟩ := hsp d
  exact ⟨n, t, fun l => magnusCoordCombination p μ (c l), k,
    fun l => ⟨AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityThree_holds p V R b μ hμ (c l), heig l⟩, ht⟩

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
