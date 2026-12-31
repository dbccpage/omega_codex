import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.Statement
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory
open UnitaryLift (V OddUnitaryIndex)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
abbrev sgM {N : ℕ} (s : Fin N → ℤˣ) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun a => ((s a : ℤ) : ℂ)
structure UnitarySymmetricSpaceAlgebraic {N : ℕ} {I : Type} [Fintype I] [DecidableEq I] (sg : I → Fin N → ℤˣ) {d : I → ℕ}
    (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ) {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A']
    [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
    (S : Sym (∀ i, UnitaryWhittaker.UC (sgM (sg i))) A' ι κ) (w : S.CoefficientSystem δ) : Prop where
  K : ∀ k, k ∈ S.K ↔ ∀ i, (k i).1.valᴴ * (k i).1.val = 1
  θ : ∀ x, S.θ x = x
  s : S.s = 1
  ell : ∀ k ∈ S.K, (∀ i, (k i).1.val.charpoly.Separable) → S.Ell k
  tr : ∀ x, (w.I * w.W x).trace = ∏ i, (ξ i (x i).1).trace
  I1 : w.I = 1
def ExistsUnitarySymmetricSpace (N : ℕ) : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (sg : I → Fin N → ℤˣ) (d : I → ℕ)
  (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ) (a : I → Fin N → ℤ), (∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a i) (ξ i)) →
  ∃ (ι κ δ : Type) (_ : Fintype ι) (_ : LinearOrder ι) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Fintype δ)
    (_ : DecidableEq δ) (S : Sym (∀ i, UnitaryWhittaker.UC (sgM (sg i))) (I → Matrix (Fin N) (Fin N) ℂ) ι κ) (w : S.CoefficientSystem δ),
    UnitarySymmetricSpaceAlgebraic sg ξ S w ∧ ∀ x i, S.r x i = (x i).1.val
def UnitaryAdelicSplitting : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ψ : UnitaryLift.UnramifiedTraceCharacter E), UnitaryLift.Unr E → 1 ≤ n →
  UnitaryWhittaker.PlaceDecomposition ψ n → ∃ e : UnitaryLift.AdelicOddUnitary E n ≃ₜ* (AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) × FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E),
    (∀ x w, (e x).1 w = UnitaryLift.archimedeanProjection w x) ∧
    (∀ x (v : V E), (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (e x).2.1.1).map (UnitaryLift.prf v) = (UnitaryLift.pV v x).1.val) ∧
    ∀ (b : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n E)) (b' : UnitaryLift.GG n E), b'.1.val = b.1.val → (e (UnitaryLift.rationalPointsToAdelic₂ b')).2 = rationalUnitaryInclusion b
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace UnitaryCoefficientWeight
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (n : ℕ)
theorem isComplex_infinitePlace_mk (τ : E →+* ℂ) : (InfinitePlace.mk τ).IsComplex :=
  InfinitePlace.isComplex_mk_iff.2 (IsTotallyComplex.complexEmbedding_not_isReal τ)
def pl (τ : E →+* ℂ) : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, isComplex_infinitePlace_mk τ⟩
def wv (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ) : EmbeddingWeights E n := fun τ i =>
  if τ = (pl τ).1.embedding then -a (pl τ) - n - ((k (pl τ) : ℤ) - 1) * (i : ℕ)
  else a (pl τ) + n + ((k (pl τ) : ℤ) - 1) * ((2 * n : ℕ) - (i : ℕ) : ℤ)
variable {n}
theorem complexPlace_conjugate (τ : E →+* ℂ) : pl (ComplexEmbedding.conjugate τ) = pl τ :=
  Subtype.ext (InfinitePlace.mk_conjugate_eq τ)
theorem place_embedding_eq (w : AutomorphicRepresentationsGL.CP E) : pl w.1.embedding = w := Subtype.ext (InfinitePlace.mk_embedding w.1)
theorem conj_ne (τ : E →+* ℂ) : ComplexEmbedding.conjugate τ ≠ τ := fun h =>
  (InfinitePlace.isComplex_mk_iff.1 (isComplex_infinitePlace_mk τ)) (ComplexEmbedding.isReal_iff.2 h)
theorem anti (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ) (hk : ∀ w, 1 ≤ k w) (τ : E →+* ℂ) : Antitone (wv n a k τ) := by
  intro i j hij
  have h1 : (0 : ℤ) ≤ (k (pl τ) : ℤ) - 1 := by have := hk (pl τ); omega
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  have hj := j.2
  unfold wv
  split_ifs
  · have : ((k (pl τ) : ℤ) - 1) * (i : ℕ) ≤ ((k (pl τ) : ℤ) - 1) * (j : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hij') h1
    linarith
  · have : ((k (pl τ) : ℤ) - 1) * ((2 * n : ℕ) - (j : ℕ) : ℤ) ≤ ((k (pl τ) : ℤ) - 1) * ((2 * n : ℕ) - (i : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by push_cast; omega) h1
    linarith
theorem emb_or (τ : E →+* ℂ) : τ = (pl τ).1.embedding ∨ ComplexEmbedding.conjugate τ = (pl τ).1.embedding := by
  have h : InfinitePlace.mk (pl τ).1.embedding = InfinitePlace.mk τ := InfinitePlace.mk_embedding _
  rcases InfinitePlace.mk_eq_iff.1 h with h | h
  · exact Or.inl h.symm
  · right
    calc ComplexEmbedding.conjugate τ = ComplexEmbedding.conjugate (ComplexEmbedding.conjugate (pl τ).1.embedding) := by
          rw [h]
      _ = _ := star_star ((pl τ).1.embedding : E →+* ℂ)
theorem cj (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ) (τ : E →+* ℂ) (i : Fin (2 * n + 1)) :
    wv n a k (ComplexEmbedding.conjugate τ) i = -wv n a k τ i.rev := by
  have hi := i.2
  have hr : ((i.rev : ℕ) : ℤ) = (2 * n : ℕ) - (i : ℕ) := by rw [Fin.val_rev]; push_cast; omega
  unfold wv
  rw [complexPlace_conjugate]
  rcases emb_or τ with h | h
  · have h' : ComplexEmbedding.conjugate τ ≠ (pl τ).1.embedding := fun e => conj_ne τ (e.trans h.symm)
    rw [if_neg h', if_pos h, hr]; ring
  · have h' : τ ≠ (pl τ).1.embedding := fun e => conj_ne τ (h.trans e.symm)
    rw [if_pos h, if_neg h', hr]; push_cast; ring
def unitaryWeightPackage {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅]
    [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ)
    (hk : ∀ w, 1 ≤ k w) : AlgebraicWeight A where
  a := wv n a k
  anti := anti a k hk
  cj := cj a k
  d i := (DefiniteUnitaryGroup.tHW (2 * n + 1) (wv n a k (A.φ i)) (anti a k hk _)).choose
  ξ i := (DefiniteUnitaryGroup.tHW (2 * n + 1) (wv n a k (A.φ i)) (anti a k hk _)).choose_spec.choose
  hw i := (DefiniteUnitaryGroup.tHW (2 * n + 1) (wv n a k (A.φ i)) (anti a k hk _)).choose_spec.choose_spec
theorem neg_wv_embedding_add_rho_eq_apL (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ) (w : AutomorphicRepresentationsGL.CP E) :
    (fun i : Fin (2 * n + 1) => -((wv n a k w.1.embedding i : ℂ) + AutomorphicRepresentationsGL.rhoB _ i)) = UnitaryLift.apL n (a w) (k w) := by
  funext i
  unfold wv
  rw [place_embedding_eq, if_pos rfl]
  simp only [UnitaryLift.apL, AutomorphicRepresentationsGL.rhoB]
  push_cast
  ring
end UnitaryCoefficientWeight
end UnitaryBaseChange
end
end
