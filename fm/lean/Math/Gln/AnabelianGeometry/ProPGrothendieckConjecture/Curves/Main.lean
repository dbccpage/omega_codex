import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter IntermediateField
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
section
variable (p : ℕ) [Fact p.Prime]
def ContainsCharacterBall {V : Type} [Group V] [TopologicalSpace V] (A : (V →* ℂ_[p]) → Prop) : Prop := ∃ (l₀ : V →* Multiplicative ℤ_[p]) (k : ℕ), Continuous l₀ ∧ ∀ l : V →* Multiplicative ℤ_[p], Continuous l →
  (∀ y, (p : ℤ_[p]) ^ k ∣ (l y).toAdd - (l₀ y).toAdd) → ∀ᶠ m in atTop, ∃ θ ψ, IsPrimitiveRoot θ (p ^ m) ∧ (∀ y, ψ y = θ ^ (l y).toAdd.appr m) ∧ A ψ
variable {p} {K κ Ω Q E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {M : IntermediateField (PadicAlgCl p) Ω}
  (ι : κ →+* PadicAlgCl p) (h : Ge M →* Q) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ))
def ExtendsImageOnConstants (γ : RingAut Ω) (e : E) : Prop := ∃ g : RingAut (PadicAlgCl p), (∀ c, γ (algebraMap _ Ω c) = algebraMap _ Ω (g c)) ∧ ∀ y, ι (π e y) = g (ι y)
def ActsByRelation (γ : RingAut Ω) (c : Q → Q → Prop) : Prop := ∀ u : Ge M, ∃ v : Ge M, (∀ z, v.1 (γ z) = γ (u.1 z)) ∧ c (h u) (h v)
def Lo : Prop := ∃ S : Finset Ω, ∀ γ : RingAut Ω, (∀ z ∈ S, γ z = z) → (∀ c : ℚ_[p], γ (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) →
  ∃ e, ExtendsImageOnConstants ι π γ e ∧ ActsByRelation h γ fun y z => j z = e * j y * e⁻¹
def ActAlikeOnCohomology (O : Subgroup Q) (ψ : O →* ℂ_[p]) : Prop := ∃ (S : Finset Ω) (U : OpenSubgroup E), ∀ γ : RingAut Ω, ∀ e ∈ U, (∀ z ∈ S, γ z = z) → ExtendsImageOnConstants ι π γ e →
  ActsByRelation h γ fun a b => ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y z z' : O, a = y → b = z → j z' = e * j y * e⁻¹ → ψ y = 1 → c z = c z'
def IsRetractionOfRank (g : ℕ) (t : Q →* Q) : Prop := Continuous t ∧ (∀ y, t (t y) = t y) ∧ ∃ z : Fin g → Q, (t.range : Set Q) = closure (Subgroup.closure (Set.range z) : Set Q)
def HasRigidBallsUnderRetraction (t : Q →* Q) : Prop := ∀ S : OpenSubgroup Q, S.toSubgroup.map t = t.range → ∃ O ≤ S, ContainsCharacterBall p (ActAlikeOnCohomology ι h j π O.toSubgroup)
end
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (K κ Ω Q E : Type) [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
    (M : IntermediateField (PadicAlgCl p) Ω), (κ →+* PadicAlgCl p) → (Ge M →* Q) → (Q →* E) → (E →* (κ ≃ₐ[K] κ)) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (K κ Ω Q E : Type) [Field K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] M ι h (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ)) (a b : Fin g → Q), p ≠ 2 → IsProPSurfaceGroup p a b → HyperbolicCurves.IsProPCurveGroup p ∅ h →
    Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → Lo ι h j π → T p g K κ Ω Q E M ι h j π
def CurveOfCurveAtOnePlace : Prop := AV fun p _ g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι h j π => ∀ t, IsRetractionOfRank g t → HasRigidBallsUnderRetraction ι h j π t → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π
def RetractionRigidBallConclusion : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ AV fun p _ g K _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι h j π => p = q → g = r → NumberField K → ∀ t, IsRetractionOfRank g t → ¬ HasRigidBallsUnderRetraction ι h j π t
end ProPGrothendieck.CurveTowers
