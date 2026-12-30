import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.Statements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.SplitPlaceIsomorphism
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open SimpleTraceFormula
namespace HarmonicDataCorrespondence
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅}
theorem rho_rev (t : Fin (2 * n + 1)) : AutomorphicRepresentationsGL.rhoB (2 * n + 1) t.rev = -AutomorphicRepresentationsGL.rhoB (2 * n + 1) t := by
  have : ((t.rev : ℕ) : ℂ) + (t : ℕ) = 2 * n := by
    have h := Fin.val_rev t
    have h2 : (t.rev : ℕ) + t = 2 * n := by have := t.2; omega
    exact_mod_cast h2
  simp only [AutomorphicRepresentationsGL.rhoB]
  push_cast
  linear_combination -this
theorem wt_of (l : AlgebraicWeight A) (Pi : Cusp E (Fin (2 * n + 1)))
    (key : ∀ j, Pi.inf (A.φ j) = entryMultiset (fun t => -((l.a (A.φ j) t : ℂ) + AutomorphicRepresentationsGL.rhoB _ t)) ∧
      Pi.inf (ComplexEmbedding.conjugate (A.φ j)) = entryMultiset (fun t => (l.a (A.φ j) t : ℂ) + AutomorphicRepresentationsGL.rhoB _ t)) : Pi.Wt l.a := by
  intro τ
  refine ⟨l.anti τ, ?_⟩
  obtain ⟨j, hj⟩ := A.bij.2 (InfinitePlace.mk τ)
  rcases InfinitePlace.mk_eq_iff.1 hj with e | e
  · rw [← e]
    exact (key j).1
  · rw [← e, (key j).2]
    have : (fun t : Fin (2 * n + 1) => -((l.a (ComplexEmbedding.conjugate (A.φ j)) t : ℂ) + AutomorphicRepresentationsGL.rhoB _ t)) =
        (fun t => (l.a (A.φ j) t : ℂ) + AutomorphicRepresentationsGL.rhoB _ t) ∘ (Fin.revPerm : Equiv.Perm (Fin (2 * n + 1))) := by
      funext t
      simp only [Function.comp, Fin.revPerm_apply, l.cj, rho_rev]
      push_cast
      ring
    rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    rfl
end HarmonicDataCorrespondence
end UnitaryBaseChange
end
end
section
open scoped NumberField Matrix Topology Classical ENNReal NNReal
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjSelfDualComponents
open SimpleTraceFormula
section gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} (Z : Fr E n 𝔅)
def thF : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 →* UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 := MonoidHom.mk' (fun x => (star x)⁻¹) fun a b => by rw [star_mul, mul_inv_rev]
def thW (w u : Pl E) : (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ →* (UnitaryBaseChange.LocalisedAlgebra 𝔅 u)ˣ := (prW u).comp (thF.comp (Z.inc w))
abbrev thR (w : Pl E) {u : Pl E} (ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 u)ˣ) : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ := ⟨ρ.Y, ρ.π.comp (thW Z w u)⟩
def HasJacquetLanglandsSupercuspidalType (M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (N : Submodule ℂ M.Y) : Prop :=
  Z.SB = ∅ ∨ ∃ w ∈ Z.SB, ∃ ρ σ, IsUnitsLocalComponent M N w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ
def IsL2LocalComponent (g : Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (Y : Submodule ℂ g.π.E) (w : Pl E) (ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ) : Prop :=
  SymplecticTransfer.Smooth ρ.π ∧ SymplecticTransfer.Irred ρ.π ∧ ∃ j : ρ.Y →ₗ[ℂ] g.π.E, j ≠ 0 ∧ (∀ y, j y ∈ Y) ∧
    ∀ x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅, (∀ u, u ≠ w → prW u x = 1) → ∀ y, j (ρ.π (prW w x) y) = g.π.ρ (g.j2 x) (j y)
variable {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
structure HarmonicCuspCorrespondence (g : Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (M : Rp (UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅)) (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E))
    (cor : Submodule ℂ g.π.E → Cusp E (Fin (2 * n + 1)) → Prop) : Prop where
  ex : ∀ Zs, g.π.IrrSub Zs → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → HasJacquetLanglandsSupercuspidalType Z M N → ∃ Pi, cor Zs Pi
  irr : ∀ Zs Pi, cor Zs Pi → g.π.IrrSub Zs ∧ Pi.Unitary
  loc : ∀ Zs Pi, cor Zs Pi → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → HasCuspFormFiniteComponents Z M N Pi
  conjSelfDual₂ : ∀ Zs Pi, cor Zs Pi → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → (∃ k, ThSt M N k ∧ ∃ y ∈ N, k y ≠ 0) → IsConjugateSelfDual₂ Pi
  surj : ∀ Pi : Cusp E (Fin (2 * n + 1)), Pi.Unitary → IsConjugateSelfDual₂ Pi → (∀ w ∈ Z.SB, AutomorphicRepresentationsGL.SC (Pi.loc w)) → ∃ Zs, cor Zs Pi ∧
    (∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Zs → ∀ w ∈ Z.SB, ∃ ρ, IsUnitsLocalComponent M N w ρ ∧ IsJacquetLanglandsSupercuspidal ρ (Pi.loc w)) ∧
    (∀ I₀, IsCompositionOperator g.𝒩 g.hD g.θ I₀ → ∀ z ∈ Zs, I₀ z ∈ Zs) ∧ (∀ Z', g.π.IrrSub Z' → Z' ≠ Zs → Z' ⟂ Zs) ∧
    ∀ Z' N, g.π.IrrSub Z' → IsIrreducibleSubrepresentation M N → EmbedsInCochains₃ g M i N Z' → HasCuspFormFiniteComponents Z M N Pi → HasJacquetLanglandsSupercuspidalType Z M N → Z' = Zs
  inf : ∀ Zs Pi, cor Zs Pi → IsConjugateSelfDual₂ Pi → ∀ X : SymplecticTransfer.URep A.ArchimedeanGLProduct, IsArchComponent g X Zs → ∀ j Y, OccursAlongFactor₂ X j Y → ∀ u₀ ≠ 0, ∀ φ,
    AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → Pi.inf (A.φ j) = AutomorphicRepresentationsGL.pz φ ∧
      Pi.inf (ComplexEmbedding.conjugate (A.φ j)) = AutomorphicRepresentationsGL.antiholomorphicExponents φ ∧ ∀ p ∈ φ, |p.2.re| < 1 / 2
  same : ∀ Zs Zs' Pi Pi' (a : EmbeddingWeights E n), cor Zs Pi → cor Zs' Pi' → IsConjugateSelfDual₂ Pi → IsConjugateSelfDual₂ Pi' → Pi.Wt a → Pi'.Wt a →
    ∀ X, IsArchComponent g X Zs → IsArchComponent g X Zs'
  occ : ∀ Zs Pi, cor Zs Pi → IsConjugateSelfDual₂ Pi → ∀ X : SymplecticTransfer.URep A.ArchimedeanGLProduct, IsArchComponent g X Zs → ∀ j, ∃ Y, OccursAlongFactor₂ X j Y ∧ ∃ u₀, u₀ ≠ 0 ∧
    ∃ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ
end gen
def HarmonicDataAnyAlgebra : Prop := Soft → FiniteLevelHarmonicStatement →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (l : AlgebraicWeight A),
    UnitaryLift.Unr E → 1 ≤ n → [LG A.ArchimedeanGLProduct] →
    ∀ (A' ι κ δ : Type) [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
      [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) g s₀,
      GeneralLinearSymmetricSpaceData l.ξ S w → ArchimedeanWeightProperties (fun i => l.a (A.φ i)) S w → (TwistedSetting A g S w s₀ fun i x => (l.ξ i x).trace) →
      ∀ M i I, IsHarm g w s₀ M i I →
      I * I = 1 → (∀ x, I * M.π x = M.π (star x)⁻¹ * I) → ∀ cor, HarmonicCuspCorrespondence Z g M i cor →
      ∃ m s, UnitsSideCuspidalDecomposition Z l.a M I m s ∧ (l.a = 0 → m ≤ 2 ^ ((2 * n + 1) * Fintype.card A.I))
def ConjSelfDualSplitComponents : Prop := AllF fun E _ _ _ n 𝔅 _ _ _ _ _ A Z => ∀ Pi : Cusp E (Fin (2 * n + 1)), Pi.Unitary →
  ∃ Pi' : Cusp E (Fin (2 * n + 1)), Pi'.Unitary ∧ (Pi' = Pi ↔ IsConjugateSelfDual₂ Pi) ∧ ∀ (w u : Pl E) (hw : w ∉ Z.SB) (hu : u ∉ Z.SB),
    cP w = u → AutomorphicRepresentationsGL.IsIsomorphicRep (Z.pull hw (Pi'.loc w)) (thR Z w (Z.pull hu (Pi.loc u)))
def TwistPreservesJacquetLanglands : Prop := AllF fun E _ _ _ n 𝔅 _ _ _ _ _ A Z => ∀ (w u : Pl E), cP w = u → w ∈ Z.SB →
  ∀ (ρ : Rp (UnitaryBaseChange.LocalisedAlgebra 𝔅 u)ˣ) σ, IsJacquetLanglandsSupercuspidal (n := n) ρ σ → ∃ σ', IsJacquetLanglandsSupercuspidal (n := n) (thR Z w ρ) σ'
def ConjSelfDualArchComponent : Prop := RankinSelbergTheory.ArchimedeanComponentProperty → RankinSelbergTheory.H2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (B : Type) [DivisionRing B]
  [Algebra E B] [StarRing B] [StarModule E B] (A : UnitaryTraceComparison.Arch N (E := E) B) (Pi : Cusp E (Fin N)) (X : SymplecticTransfer.URep (A.I → GL (Fin N) ℂ)),
  0 < N → Pi.Unitary → IsConjugateSelfDual₂ Pi → UnitaryTraceComparison.ArchGL A Pi X →
  (∀ j, ∃ Y, OccursAlongFactor₂ X j Y ∧ ∃ u₀, u₀ ≠ 0 ∧ ∃ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ) ∧
  (∀ j Y, OccursAlongFactor₂ X j Y → ∀ u₀ ≠ 0, ∀ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → Pi.inf (A.φ j) = AutomorphicRepresentationsGL.pz φ ∧
      Pi.inf (ComplexEmbedding.conjugate (A.φ j)) = AutomorphicRepresentationsGL.antiholomorphicExponents φ ∧ ∀ p ∈ φ, |p.2.re| < 1 / 2) ∧
  ∀ (Pi' : Cusp E (Fin N)) X', Pi'.Unitary → IsConjugateSelfDual₂ Pi' → UnitaryTraceComparison.ArchGL A Pi' X' → (∀ τ, Pi.inf τ = Pi'.inf τ) → LocalHarmonicAnalysis.UEq X X'
section div
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
  [StarModule E B] [FiniteDimensional E B] {A : Arc (E := E) B (2 * n + 1)} (Z : Fr E n B) (hs : ∀ i p, A.sg i p = 1)
def tA : UnitaryTraceComparison.Arch (2 * n + 1) (E := E) B :=
  { I := A.I, φ := A.φ, bij := A.bij, ψ := A.ψ, scal := A.scal, adj := fun i b => by simp [A.adj, hs] }
variable (g : Glob A.ArchimedeanGLProduct (UnitaryBaseChange.FiniteAdelicUnits₃ E B))
def HasSameLocalComponents (Y : Submodule ℂ g.π.E) (Pi : Cusp E (Fin (2 * n + 1))) : Prop :=
  (∀ w hw, IsL2LocalComponent g Y w (Z.pull hw (Pi.loc w))) ∧ (∀ w ∈ Z.SB, ∀ ρ σ, IsL2LocalComponent g Y w ρ → IsJacquetLanglandsSupercuspidal (n := n) ρ σ → Pi.IsLoc w σ) ∧
    ∃ X, IsArchComponent g X Y ∧ UnitaryTraceComparison.ArchGL (tA hs) Pi X
structure Dic : Prop where
  ex : ∀ Y, g.π.IrrSub Y → (∃ w ∈ Z.SB, ∃ ρ σ, IsL2LocalComponent g Y w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ) → ∃ Pi, Pi.Unitary ∧ HasSameLocalComponents Z hs g Y Pi
  surj : ∀ Pi : Cusp E (Fin (2 * n + 1)), AutomorphicRepresentationsGL.Cen Pi.1 0 → (∀ w ∈ Z.SB, AutomorphicRepresentationsGL.SC (Pi.loc w)) →
    ∃ Y, g.π.IrrSub Y ∧ HasSameLocalComponents Z hs g Y Pi ∧ ∀ w ∈ Z.SB, ∃ ρ, IsL2LocalComponent g Y w ρ ∧ IsJacquetLanglandsSupercuspidal ρ (Pi.loc w)
  uniq : ∀ Y Y', g.π.IrrSub Y → g.π.IrrSub Y' → (∀ w ∈ Z.SB, ∃ ρ σ, IsL2LocalComponent g Y w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ) →
    (∃ w ∈ Z.SB, ∃ ρ σ, IsL2LocalComponent g Y' w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ) →
    (∀ w (hw : w ∉ Z.SB), ∃ ρ, IsL2LocalComponent g Y w (Z.pull hw ρ) ∧ IsL2LocalComponent g Y' w (Z.pull hw ρ)) → Y = Y'
end div
def ForAllDivisionAlgebraData₂ (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (B : Type) [DivisionRing B] [Algebra E B]
    [StarRing B] [StarModule E B] [FiniteDimensional E B] (A : Arc (E := E) B (2 * n + 1)), Fr E n B →
    (∀ i p, A.sg i p = 1) → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (B : Type) [DivisionRing B] [Algebra E B]
    [StarRing B] [StarModule E B] [FiniteDimensional E B] (A : Arc (E := E) B (2 * n + 1)) (Z : Fr E n B)
    (hs : ∀ i p, A.sg i p = 1), Z.SB.Nonempty → UnitaryLift.Unr E → 1 ≤ n → P E n B A Z hs
def CorrespondenceFromDictionary : Prop := Soft → LocalComponentProperty → FiniteLevelHarmonicStatement → AutomorphicRepresentationsGL.StrongMultiplicityOne₃ → ConjSelfDualSplitComponents → TwistPreservesJacquetLanglands → ConjSelfDualArchComponent → RankinSelbergTheory.ArchimedeanComponentProperty → RankinSelbergTheory.H2 →
  ForAllDivisionAlgebraData₂ fun E _ _ _ n B _ _ _ _ _ A Z hs => [LG A.ArchimedeanGLProduct] →
    ∀ (A' ι κ δ : Type) [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
      [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) g s₀,
      w.I * w.I = 1 → g.Th S s₀ (fun y => (star y)⁻¹) → Dic Z hs g → ∀ M i I, IsHarm g w s₀ M i I → ∃ cor, HarmonicCuspCorrespondence Z g M i cor
end UnitaryBaseChange.ConjSelfDualComponents
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP V Ov SemilocalCompletion OddUnitaryIndex OddFormMatrix evO ixE cO cL orb)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ConjDualLocalComponent
open UnitaryBaseChange.ConjSelfDualComponents
section abs
variable {G H : Type} [Group G] [Group H]
theorem rep_iso_comp_hom {ρ ρ' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (f : G →* H) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (⟨ρ.Y, ρ.π.comp f⟩ : Rp G) ⟨ρ'.Y, ρ'.π.comp f⟩ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g y => he (f g) y⟩
theorem repIso_symm₅ {ρ ρ' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g y => e.injective (by simp [he])⟩
theorem repIso_trans₄ {ρ ρ' ρ'' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (h' : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ'') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun g y => by simp [he, he']⟩
theorem rep_iso_comp_of_conj (ρ : Rp H) (f f' : G →* H) (t : H) (h : ∀ g, f g = t * f' g * t⁻¹) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (⟨ρ.Y, ρ.π.comp f⟩ : Rp G) ⟨ρ.Y, ρ.π.comp f'⟩ := by
  refine ⟨LinearEquiv.ofLinearMap (ρ.π t⁻¹) (ρ.π t) ?_ ?_, fun g y => ?_⟩
  · rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  · rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  · change ρ.π t⁻¹ (ρ.π (f g) y) = ρ.π (f' g) (ρ.π t⁻¹ y)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, h]
    congr 2
    group
end abs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
theorem evalPlaceAbove_star {v : V E} (a b : Ov v) (h : cP a.1 = b.1) (x : SemilocalCompletion v) : evO b (star x) = cL h (evO a x) := by
  have : ∀ (t : Ov v) (e : t = a) (h1 : cP t.1 = b.1), cL h1 (evO t x) = cL h (evO a x) := by
    rintro t rfl h1; rfl
  exact this (cO b) (Subtype.ext (DefiniteUnitaryGroup.cPl_symm h)) (AutomorphyLiftingStatement.cPl_cPl b.1)
def LocalFormMatrix (n : ℕ) (u : Pl E) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E u) :=
  Matrix.reindex (ixE n) (ixE n) (OddFormMatrix n (Fv E u))
theorem Sx_mul_self (n : ℕ) (u : Pl E) : LocalFormMatrix n u * LocalFormMatrix n u = 1 := by
  rw [LocalFormMatrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, UnitaryLift.S0.SG_mul_self, Matrix.submatrix_one_equiv]
theorem gl_th {w u : Pl E} (hw : w ∉ Z.SB) (hu : u ∉ Z.SB) (h : cP w = u) (b : (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ) :
    (Z.gl hu (thW Z w u b)).val = LocalFormMatrix n u * (((Z.gl hw b)⁻¹).val.map (cL h))ᵀ * LocalFormMatrix n u := by
  have hv : ∀ t ∈ (orb w).1, t ∉ Z.SB := fun t ht => by
    simp only [orb, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [hw, h ▸ hu]
  let a : Ov (orb w) := ⟨w, by simp [orb]⟩
  let c : Ov (orb w) := ⟨u, by simp [orb, h]⟩
  let x := Z.inc w b
  have e1 : thW Z w u b = prW u (star x⁻¹) := by
    change prW u (star x)⁻¹ = _
    rw [star_inv]
  have e2 := Z.pr_eq (orb w) hv c (star x⁻¹)
  rw [Z.projectionStar] at e2
  have e3 := Z.pr_eq (orb w) hv a x⁻¹
  have e4 : prW w x⁻¹ = b⁻¹ := by rw [map_inv, Z.inc_self]
  rw [e4] at e3
  set Q := Z.pr (orb w) hv x⁻¹
  have e5 : ((Z.gl hw b)⁻¹).val = Z.ψ w hw (b⁻¹).val := by rw [← map_inv]; rfl
  have e6 : (Z.gl hu (thW Z w u b)).val = Z.ψ u hu (prW u (star x⁻¹)).val := by rw [e1]; rfl
  rw [e6, e5]
  refine e2.symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun M => LocalFormMatrix n u * (M.map (cL h))ᵀ * LocalFormMatrix n u) e3)
  change Matrix.reindex (ixE n) (ixE n) ((OddFormMatrix n (SemilocalCompletion (orb w)) * Q.val.mᴴ * OddFormMatrix n (SemilocalCompletion (orb w))).map (evO c)) = _
  have e7 : (Q.val.mᴴ).map (evO c) = ((Q.val.m.map (evO a)).map (cL h))ᵀ := by
    exact Matrix.ext fun i j => evalPlaceAbove_star a c h _
  have e8 : ∀ S T : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E u), Matrix.reindex (ixE n) (ixE n) (S * T * S) =
      Matrix.reindex (ixE n) (ixE n) S * Matrix.reindex (ixE n) (ixE n) T * Matrix.reindex (ixE n) (ixE n) S := fun S T => by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [Matrix.map_mul, Matrix.map_mul, UnitaryLift.S0.oddUnitaryForm_map_ringHom, e7]
  exact (e8 _ _).trans rfl
theorem map_starGL {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {m : ℕ} (g : GL (Fin m) A) :
    GeneralLinearGroup.map f (SymplecticTransfer.starGL g) = SymplecticTransfer.starGL (GeneralLinearGroup.map f g) := Units.ext (Matrix.ext fun i j => by
  rw [SymplecticTransfer.starGL_val, ← map_inv]
  exact congrArg f (SymplecticTransfer.starGL_val g i j))
theorem over_complexConj_conjPlace (w : Pl E) : AutomorphicRepresentationsGL.Over (IsCMField.complexConj E).toRingEquiv w (cP w) := fun a => by
  have e : IsCMField.ringOfIntegersComplexConj E (RingOfIntegers.mapRingHom (IsCMField.complexConj E).toRingEquiv.toRingHom a) = a :=
    RingOfIntegers.ext (by simp)
  exact iff_of_eq (congrArg (· ∈ w.asIdeal) e.symm)
theorem cL_eq {w u : Pl E} (h : cP w = u) (c : Fv E w ≃+* Fv E u) (ic : Isometry c)
    (hc : ∀ a, c (AdelicSymplecticBasics.toV w a) = AdelicSymplecticBasics.toV u (IsCMField.complexConj E a)) (x) : c x = cL h x := by
  have i2 : Isometry (cL h) := AddMonoidHomClass.isometry_of_norm (cL h) (UnitaryLift.norm_cL h)
  exact (SymplecticTransfer.denseRange_toCompletion₃ w).induction_on x (isClosed_eq ic.continuous i2.continuous) fun e => by
    rw [hc, UnitaryLift.completionConj_embedding]; rfl
theorem inner_eq {w u : Pl E} (hw : w ∉ Z.SB) (hu : u ∉ Z.SB) (h : cP w = u) (c : Fv E w ≃+* Fv E u)
    (hc : ∀ x, c x = cL h x) : ∃ t : GLv (Fin (2 * n + 1)) u, ∀ b : (UnitaryBaseChange.LocalisedAlgebra 𝔅 w)ˣ,
      GeneralLinearGroup.map c.toRingHom (SymplecticTransfer.starGL (Z.gl hw b)) = t * Z.gl hu (thW Z w u b) * t⁻¹ := by
  let S : GLv (Fin (2 * n + 1)) u := ⟨LocalFormMatrix n u, LocalFormMatrix n u, Sx_mul_self n u, Sx_mul_self n u⟩
  have hS : S * S = 1 := Units.ext (Sx_mul_self n u)
  have hS' : S⁻¹ = S := inv_eq_of_mul_eq_one_left hS
  refine ⟨SymplecticTransfer.Jn _ _ * S, fun b => ?_⟩
  have e : Z.gl hu (thW Z w u b) = S * SymplecticTransfer.invTranspose (GeneralLinearGroup.map c.toRingHom (Z.gl hw b)) * S := Units.ext (by
    rw [gl_th Z hw hu h b]
    have : c.toRingHom = (cL h : Fv E w →+* Fv E u) := RingHom.ext hc
    change _ = LocalFormMatrix n u * _ * LocalFormMatrix n u
    congr 2
    rw [this, SymplecticTransfer.invTranspose, ← map_inv]
    rfl)
  have hSS : ∀ X, S * (S * X) = X := fun X => by rw [← mul_assoc, hS, one_mul]
  rw [map_starGL, SymplecticTransfer.starGL_eq, e, _root_.mul_inv_rev, hS', SymplecticTransfer.Jn_inv_eq_self]
  simp only [mul_assoc, hSS]
theorem repIso_conjDual_loc_starInvTwist (Pi : Cusp E (Fin (2 * n + 1))) {w u : Pl E} (hw : w ∉ Z.SB) (hu : u ∉ Z.SB) (h : cP w = u) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (Z.pull hw ((Pi.cj (IsCMField.complexConj E).toRingEquiv).dual.loc w)) (thR Z w (Z.pull hu (Pi.loc u))) := by
  set Pi1 := Pi.cj (IsCMField.complexConj E).toRingEquiv
  obtain ⟨c, ic, hc, hL⟩ := LocalHarmonicAnalysis.locAll.2.2.2 E E (IsCMField.complexConj E).toRingEquiv (2 * n + 1) Pi1 Pi w u
    (AutomorphicRepresentationsGL.Cusp.isConj_cusp_conj Pi _) (h ▸ over_complexConj_conjPlace w)
  obtain ⟨t, ht⟩ := inner_eq Z hw hu h c (cL_eq h c ic hc)
  have F := LocalHarmonicAnalysis.locAll.1
  have i1 := (F E _ Pi1 w).2.2.1 _ hL
  let ρ2 : Rp (GLv (Fin (2 * n + 1)) w) := ⟨(Pi1.loc w).Y, (Pi1.loc w).π.comp SymplecticTransfer.starGLHom⟩
  have il : Pi1.dual.IsLoc w ρ2 := (F E _ Pi1 w).2.2.2.2.2.2.1 ρ2 ⟨LinearEquiv.refl ℂ _, fun g y => rfl⟩
  have i2 := (F E _ Pi1.dual w).2.2.1 _ il
  have i3 := rep_iso_comp_hom i2 (Z.gl hw)
  have i4 := rep_iso_comp_hom i1 (SymplecticTransfer.starGLHom.comp (Z.gl hw))
  have i5 := rep_iso_comp_of_conj (Pi.loc u) ((GeneralLinearGroup.map c.toRingHom).comp (SymplecticTransfer.starGLHom.comp (Z.gl hw)))
    ((Z.gl hu).comp (thW Z w u)) t ht
  exact repIso_trans₄ (repIso_symm₅ (repIso_trans₄ i4 i3)) i5
end UnitaryBaseChange.ConjDualLocalComponent
namespace UnitaryBaseChange.ConjSelfDualComponents
theorem localComponents_statement_holds : ConjSelfDualSplitComponents := by
  intro E _ _ _ n 𝔅 _ _ _ _ _ A Z hU hn Pi hPi
  have hc : (Pi.cj (IsCMField.complexConj E).toRingEquiv).Unitary := by
    obtain ⟨s, hs0, hs⟩ := hPi
    refine ⟨s, hs0, fun φ hφ t g => ?_⟩
    rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, AutomorphicRepresentationsGL.adelicTransport_mul, AutomorphicRepresentationsGL.adelicTransport_adelicScalar, AutomorphicRepresentationsGL.ideleTransport_archIdele, hs ψ hψ]
  refine ⟨_, hc.dual, ⟨fun e => ?_, fun e => ?_⟩, fun w u hw hu h => ConjDualLocalComponent.repIso_conjDual_loc_starInvTwist Z Pi hw hu h⟩
  · exact (AutomorphicRepresentationsGL.Cusp.dual_dual _).symm.trans (congrArg AutomorphicRepresentationsGL.Cusp.dual e)
  · have e' : Pi.cj (IsCMField.complexConj E).toRingEquiv = Pi.dual := e
    rw [e', AutomorphicRepresentationsGL.Cusp.dual_dual]
end UnitaryBaseChange.ConjSelfDualComponents
end
end
