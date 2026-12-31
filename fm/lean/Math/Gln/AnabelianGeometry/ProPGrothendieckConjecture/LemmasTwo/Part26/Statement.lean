import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.CurveTowers Module
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] {K κ Ω P E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E]
def IsMotivicExtension (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop := ∀ (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), IsLocallyConstant ψ → (∃ n, ψ ^ p ^ n = 1) →
  (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹ ∧ ψ y = ψ x) → (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) →
  (∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ → AbsoluteGenusZero.IsCutOutOfCurves (fun e : Γ => π e) η (Subfield.closure (Set.range ψ))
variable {p}
def HasGoodReductionAt₂ (M : IntermediateField (Qb p) Ω) (v : AbsoluteValue Ω ℝ) : Prop := IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ ∃ (D : Derivation (Qb p) Ω Ω) (x : Ω), D x = 1 ∧ G.Gd v D M x
end
def ForallGroupOfCompleteCurve (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (Ω P : Type) [Field Ω] [Algebra (Qb p) Ω] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (M : IntermediateField (Qb p) Ω), (Ge M →* P) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Ω P : Type) [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P] (M : IntermediateField (Qb p) Ω) h,
    p ≠ 2 → IsFunctionFieldOfGenus (Qb p) M g → SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h → R p g Ω P M h
def ForallGaloisExtensionData (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (K κ Ω P E : Type) [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group E] [TopologicalSpace E]
    (M : IntermediateField (Qb p) Ω), (κ →+* Qb p) → (Ge M →* P) → (P →* E) → (E →* (κ ≃ₐ[K] κ)) → Prop) : Prop :=
  ForallGroupOfCompleteCurve fun p _ g Ω P _ _ _ _ _ M h => ∀ (K κ E : Type) [Field K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] ι (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)),
    Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → Lo ι h j π → R p g K κ Ω P E M ι h j π
def ForallProPQuotientExtension (R : ℕ → ℕ → (_ _ _ _ _ : Prop) → Prop) : Prop := ForallGaloisExtensionData fun p _ g K κ _ _ E _ _ _ _ _ _ _ _ _ _ M _ h j π => ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] (φ : E →* E') (π' : E' →* (κ ≃ₐ[K] κ)),
  Continuous φ → Function.Surjective φ → φ.ker = (MaxProPUnramifiedKernel M ∅ p).map (j.comp h) → π'.comp φ = π → R p g (NumberField K) (∃ v, HasGoodReductionAt₂ M v) (IsMotivicExtension p j π) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π') (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π)
def TA : Prop := ForallProPQuotientExtension fun _ _ _ f m c _ => f → m → c
def T0 : Prop := ForallProPQuotientExtension fun p g _ f m c _ => ¬ p ∣ g - 1 → f → m → c
def CurveGroupIsMotivic : Prop := ForallProPQuotientExtension fun _ _ _ _ m _ a => a → m
def TM : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ ForallProPQuotientExtension fun p g n f _ _ a => p = q → g = r → n → f → ¬ a
end ProPGrothendieck.MotivicMarkedExtensions.T1
