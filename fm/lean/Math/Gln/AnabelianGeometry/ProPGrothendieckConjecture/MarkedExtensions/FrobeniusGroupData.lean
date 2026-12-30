import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.HyperbolicMarkedExtension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
structure FrobeniusGroupData₂ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] where
  (G Z : Subgroup E)
  Ph : Set (E × ℝ)
  ι : PadicAlgCl p →+* ℂ
  χ : E →* ℤ_[p]ˣ
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] (W : FrobeniusGroupData₂ p E) {U : Subgroup E} {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V]
  (ρ : U →* Module.End (PadicAlgCl p) V)
def FrobeniusGroupData₂.IsContinuousVanishingOnOpenFibre (c : U → V) : Prop := (∀ l : Module.Dual (PadicAlgCl p) V, Continuous fun x => l (c x)) ∧ ∀ᶠ x : U in nhds 1, x.1 ∈ W.Z → c x = 0
def FrobeniusGroupData₂.IsSheafRepresentation : Prop := IsOpen (U : Set E) ∧ Module.Finite (PadicAlgCl p) V ∧ ∀ v, W.IsContinuousVanishingOnOpenFibre fun x => ρ x v - v
def FrobeniusGroupData₂.WeightsSatisfy (T : ℝ → Prop) : Prop := ∀ (x : U) q α, (x.1, q) ∈ W.Ph → (ρ x⁻¹).HasEigenvalue α → ∃ w, T w ∧ ‖W.ι α‖ ^ 2 = q ^ w
def HasNoProperStableSubspace {M K V : Type} [Field K] [AddCommGroup V] [Module K V] (ρ : M → Module.End K V) : Prop := ∀ A : Submodule K V, (∀ x, ∀ v ∈ A, ρ x v ∈ A) → A = ⊥ ∨ A = ⊤
def FrobeniusGroupData₂.Ax : Prop := W.G.Normal ∧ W.Z.Normal ∧ IsClosed (W.G : Set E) ∧ IsClosed (W.Z : Set E) ∧ W.Z ≤ W.G ∧ W.G ≤ W.χ.ker ∧ (∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ W.G) ∧ W.Ph.Nonempty ∧
  (∀ x q, (x, q) ∈ W.Ph → 1 < q ∧ ‖W.ι (algebraMap ℚ_[p] _ (W.χ x : ℤ_[p]))‖ = q ∧ (∀ y, (y * x * y⁻¹, q) ∈ W.Ph) ∧ ∀ k, 0 < k → (x ^ k, q ^ k) ∈ W.Ph) ∧
  ∀ (U : Subgroup E) (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : U →* Module.End (PadicAlgCl p) V), W.IsSheafRepresentation ρ →
    (Module.finrank (PadicAlgCl p) V = 1 → ∀ x : U, x.1 ∈ W.G → IsOfFinOrder (ρ x)) ∧ (HasNoProperStableSubspace ρ → ∃ w, W.WeightsSatisfy ρ (· = w)) ∧
    ∀ w > -1, W.WeightsSatisfy ρ (· = w) → ∀ c, W.IsContinuousVanishingOnOpenFibre c → (∀ x y, c (x * y) = c x + ρ x (c y)) → ∃ v, ∀ x : U, x.1 ∈ W.G → c x = ρ x v - v
end
def HyperbolicMarkedExtension.IsPureOfWeightOne {p : ℕ} [Fact p.Prime] {g n : ℕ} (X : HyperbolicMarkedExtension p g n) (ι : PadicAlgCl p →+* ℂ) (x : X.B) (q : ℝ) : Prop :=
  ∀ (O : OpenSubgroup X.F) (e : X.E) (l : O →ₜ* Multiplicative (PadicAlgCl p)) (α : PadicAlgCl p), X.M.π e = x → l ≠ 1 →
    (∀ y : O, ∃ z : O, X.M.j z = e * X.M.j y * e⁻¹ ∧ (l z).toAdd = α * (l y).toAdd) → ‖ι α‖ ^ 2 = q
def B0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0) (W : FrobeniusGroupData₂ p X.B), p ≠ 2 → W.Ax → W.Z = ⊥ → W.χ = X.χ → X.IsZariskiDenseInSymplectic (W.G.comap X.M.π.toMonoidHom) →
  ∀ x q, (x, q) ∈ W.Ph → X.IsPureOfWeightOne W.ι x q
section
variable (k : Type) {K Ω : Type} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] (S : Set (ValuationSubring K))
def IsFrobeniusOffSet (s : Ω ≃ₐ[K] Ω) (q : ℕ) : Prop := ∃ A : ValuationSubring Ω, A ≠ ⊤ ∧ A.comap (algebraMap K Ω) ∉ S ∧ ∀ y ∈ A, A.valuation (s y - y ^ q) < 1
end
def ForAllFunctionFieldQuotients (T : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B] [Pf B], FrobeniusGroupData₂ p B → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K Ω : Type) [Field k] [Finite k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (S : Set (ValuationSubring K))
    (B : Type) [Group B] [TopologicalSpace B] [Pf B] (r : (Ω ≃ₐ[K] Ω) →ₜ* B) (W : FrobeniusGroupData₂ p B), (p : k) ≠ 0 → (⊤ : IntermediateField k K).FG → Algebra.trdeg k K = 1 → S.Finite →
    Function.Surjective r → (∀ s, IsFrobeniusOffSet S s 1 → r s = 1) → W.G = (fixingSubgroup _ {y : Ω | IsOfFinOrder y}).map r.toMonoidHom → W.Z = ⊥ →
    W.Ph = {z | ∃ s q, 1 < q ∧ IsFrobeniusOffSet S s q ∧ z = (r s, (q : ℝ))} → (∀ s, W.χ (r s) = cy p K Ω s) → T p B W
def WK : Prop := ForAllFunctionFieldQuotients fun _ _ _ _ _ _ W => W.Ax
def DenseActionsArePure : Prop := ForAllFunctionFieldQuotients fun p _ B _ _ _ W => ∀ (g : ℕ) (F E : Type) [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E] (M : Mx W.χ g 0 F E) hy ct,
  p ≠ 2 → (HyperbolicMarkedExtension.mk B F E W.χ M hy ct).IsZariskiDenseInSymplectic (W.G.comap M.π.toMonoidHom) → ∀ x q, (x, q) ∈ W.Ph → (HyperbolicMarkedExtension.mk B F E W.χ M hy ct).IsPureOfWeightOne W.ι x q
theorem BC_of_B0_of_WK (h : B0) (h' : WK) : DenseActionsArePure := fun p _ k K Ω _ _ _ _ _ _ _ S B _ _ _ r W a b c d e f g i j l _ F E _ _ _ _ _ _ M hy ct hp =>
  h p _ (HyperbolicMarkedExtension.mk B F E W.χ M hy ct) W hp (h' p k K Ω S B r W a b c d e f g i j l) i rfl
end ProPGrothendieck.MarkedExtensions₂
