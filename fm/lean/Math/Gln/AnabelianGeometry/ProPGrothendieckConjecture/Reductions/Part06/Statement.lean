import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part07.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part04.Statements.Part02

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension ProPGrothendieck.FourPuncturedLine.Z ProPGrothendieck.GrothendieckReductions.Z
section
variable {p : ℕ} [Fact p.Prime] {K P E : Type} [Field K] [CharZero K] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group E] [TopologicalSpace E] {n : ℕ} (M : Mx (cy p ℚ K) 0 n P E) (ι : K →+* ℂ_[p])
def LiesOverAtPlace (e : E) (σ : ℂ_[p] ≃+* ℂ_[p]) : Prop := Isometry σ ∧ ∀ z, ι (M.π e z) = σ (ι z)
def AllLayersHaveWeightsZeroOne : Prop := ∀ (O : OpenSubgroup P) (f : O → ℂ_[p]), Continuous f → (∀ u v, f (u * v) = f u + f v) → f ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m ≤ 1, ∃ U : OpenSubgroup E,
  ∀ e ∈ U, ∀ σ, LiesOverAtPlace M ι e σ → ∀ u v : O, M.j v = e * M.j u * e⁻¹ → ψ v = algebraMap ℚ_[p] ℂ_[p] (cy p ℚ K (M.π e) : ℤ_[p]) ^ m * σ (ψ u)}
def NoNoncuspidalCyclicFiniteOrbit : Prop := ∀ y, (∀ i t, ¬ IsConj (M.S.c i t) y) → ∀ U : OpenSubgroup E, ∃ e ∈ U, (∃ σ, LiesOverAtPlace M ι e σ) ∧ ∀ q, e * M.j y * e⁻¹ ∉ (Subgroup.zpowers (q * y * q⁻¹)).topologicalClosure.map M.j.toMonoidHom
def IsStableTripodSplitting (M : Mx (cy p ℚ K) 0 4 P E) (T : CuspidalExtension.ProPSurfaceGroup p 0 4 P) (A : Set E) : Prop := (∃ (τ : Equiv.Perm (Fin 4)) (u : ℤ_[p]ˣ), ∀ i, IsConj (M.S.c (τ i) (ofAdd u.1)) (T.c i (ofAdd 1))) ∧ ∀ e ∈ A, ∃ q, ∀ s ∈ ({{0, 1}, {2, 3}} : Set (Set (Fin 4))),
  e * M.j q ∈ Subgroup.normalizer ((Subgroup.closure ((T.c · (ofAdd 1)) '' s)).topologicalClosure.map M.j.toMonoidHom : Set E)
end
variable (p : ℕ) [Fact p.Prime]
def ForAllPuncturedLineExtensions (n : ℕ) (T : ∀ (K P E : Type) [Field K] [CharZero K] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group E] [TopologicalSpace E], Mx (cy p ℚ K) 0 n P E → (K →+* ℂ_[p]) → Prop) : Prop :=
  ∀ (K P E : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] M ι, p ≠ 2 → PreservesCusps M → T K P E M ι
def LL : Prop := ∀ n, ForAllPuncturedLineExtensions p (n + 3) fun _ _ _ _ _ _ _ _ _ _ M ι => AllLayersHaveWeightsZeroOne M ι ∧ NoNoncuspidalCyclicFiniteOrbit M ι ↔ ∃ ε, ∃ x : _ → ℚ_[p], IsCompatiblePrimitiveRootSystem₅ p ε ∧ Z.IsPuncturedLineGroup M ε _ x
def TT : Prop := ForAllPuncturedLineExtensions p 3 fun _ _ _ _ _ _ _ _ _ _ M ι => AllLayersHaveWeightsZeroOne M ι ↔ ∃ ε, IsCompatiblePrimitiveRootSystem₅ p ε ∧ Z.IsPuncturedLineGroup (n := 0) M ε ℚ ![0, 1]
def L4 : Prop := ForAllPuncturedLineExtensions p 4 fun _ _ _ _ _ _ _ _ _ _ M ι => AllLayersHaveWeightsZeroOne M ι → Xor' (∃ ε, ∃ x : ℚ_[p], IsCompatiblePrimitiveRootSystem₅ p ε ∧ IsFourPuncturedLineGroup M ε _ x) (∃ T, IsStableTripodSplitting M T {e | ∃ σ, LiesOverAtPlace M ι e σ})
def SplittingAtPIsGlobal : Prop := ForAllPuncturedLineExtensions p 4 fun _ _ _ _ _ _ _ _ _ _ M ι => p = 3 ∨ (∃ N, IsUnramifiedAwayFrom M N) → AllLayersHaveWeightsZeroOne M ι → ∀ T, IsStableTripodSplitting M T {e | ∃ σ, LiesOverAtPlace M ι e σ} → IsStableTripodSplitting M T Set.univ
def H4 : Prop := ForAllPuncturedLineExtensions p 4 fun _ _ _ _ _ _ _ _ _ _ M ι => p = 3 ∨ (∃ N, IsUnramifiedAwayFrom M N) → AllLayersHaveWeightsZeroOne M ι → Xor' (∃ ε, ∃ x : ℚ_[p], IsCompatiblePrimitiveRootSystem₅ p ε ∧ IsFourPuncturedLineGroup M ε _ x) (∃ T, IsStableTripodSplitting M T Set.univ)
def FirstKindExamples : Prop := p ≠ 2 → ¬ ForAllPuncturedLineExtensions p 4 fun _ _ _ _ _ _ _ _ _ _ M ι => (∃ N, IsUnramifiedAwayFrom M N) → ¬ AllLayersHaveWeightsZeroOne M ι
def Head : Prop := LL p ∧ TT p ∧ L4 p ∧ FirstKindExamples p ∧ (ProPGrothendieck.FourPuncturedLine.C.SectionCuspidalAtPIsCusp p → (p = 3 → R.U5 p) → SplittingAtPIsGlobal p ∧ H4 p)
end ProPGrothendieck.GrothendieckReductions.T
