import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRowDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TermPairPolynomials
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TermPairConstantTerm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)

theorem isTerm {N M : ℕ} [NeZero N] [NeZero M] {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w'))
    (x : Vec.Pt K) (alg : IsAlg x.χ) (hk : ∀ σ ∈ cmType K s, ∀ i, 1 ≤ integerWeights x.χ σ + Fin.append w w' i)
    (hm : ∀ σ ∈ cmType K (!s), integerWeights x.χ σ + w 0 ≤ 0) (c0 : IsCc (Psi (Fin.append w w') x)) (c1 : IsCc (Psi w x))
    (c2 : IsCc (Psi w' x)) :
    EF.Op.IsTerm F s ((TT F s (Fin.append w w') x).vec s) fun β => (TT F s w x).vec s β.1 * (TT F s w' x).vec s β.2 := by
  have e0 : TT F s (Fin.append w w') x =
      ⟨Psi (Fin.append w w') x, c0, PP F s (Fin.append w w') x.χ, RR F s (Fin.append w w') x.χ⟩ := by
    unfold TT; rw [dif_pos c0]
  have e1 : TT F s w x = ⟨Psi w x, c1, PP F s w x.χ, RR F s w x.χ⟩ := by
    unfold TT; rw [dif_pos c1]
  have e2 : TT F s w' x = ⟨Psi w' x, c2, PP F s w' x.χ, RR F s w' x.χ⟩ := by
    unfold TT; rw [dif_pos c2]
  have hk' : ∀ i : Fin F.a, ∀ j, 1 ≤ integerWeights x.χ (F.emb (s, i)) + Fin.append w w' j := fun i j =>
    hk _ (by simp [cmType, F.side_emb]) j
  have hm' : ∀ i : Fin F.a, integerWeights x.χ (F.emb (!s, i)) + w 0 ≤ 0 := fun i =>
    hm _ (by simp [cmType, F.side_emb])
  refine ⟨TT F s (Fin.append w w') x, Unit, inferInstance, fun _ => TT F s w x, fun _ => TT F s w' x, ?_, rfl, ?_, ?_⟩
  · rw [e0]
    exact ⟨WeightPolyExponents.psi_radInv _ x, fun m u => WeightPolyExponents.evalAt_rigidProduct_unipotent_mul F s _ _ m u, fun m y => WeightPolyExponents.evalAt_movingProduct_unipotent_mul F s _ _ m y⟩
  · intro β
    simp
  · intro l u y
    rw [e0, e1, e2]
    dsimp only
    rw [Fintype.sum_unique, WeightPolyExponents.psi_term, WeightPolyExponents.evalAt_PP_append_blockDiagonal F s anti x.χ hk' u, WeightPolyExponents.evalAt_RR_append_blockDiagonal F s anti x.χ hm' y]

end ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
