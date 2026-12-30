import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.LeadingForm
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FibreClassPart02
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix FrattiniFrame
section
variable {l : ℕ} [Fact l.Prime] {g : ℕ} {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀]
def trW (D : FoxMatrixLiftData l g G G₀) (γ : G) (t : Tor l (T0 l g)) : Kb l := (D.a γ t).trace - D.v γ t - 1
def tau (D : FoxMatrixLiftData l g G G₀) (γ : G) (t : Tor l (T0 l g)) : Kb l := trW D γ t * trW D γ⁻¹ t
def HasNonScalarCornerOnLine (D : FoxMatrixLiftData l g G G₀) : Prop := ∃ γ ∈ D.FoxRepresentationKernel, ∃ (e : T0 l g →+ ℤ_[l]) (j : J g) (q : J g → Kb l) (N : Matrix (I0 j.1) (I0 j.1) (Kb l)),
  (∀ b, q b = algebraMap ℤ_[l] (Kb l) (e (Pi.single b 1))) ∧ q j ≠ 0 ∧ N = dn2 j q * (of fun a b => PowerSeries.coeff 1 (cf (fun s => D.a γ s a b) 1 e)) * up2 j q ∧
  (∀ c : Kb l, N ≠ c • 1) ∧ ∀ w : I0 j.1 → Kb l, cI w ⬝ᵥ N *ᵥ w = 0
def Sim (D : FoxMatrixLiftData l g G G₀) (H : Subgroup G) (t : Tor l (T0 l g)) : Prop := t ≠ 1 ∧ ∀ Φ : Module.End (Kb l) (DotProductKernelQuotient t →ₗ[Kb l] DotProductKernelQuotient t), Φ 1 = 0 → (∀ Z, LinearMap.trace (Kb l) (DotProductKernelQuotient t) (Φ Z) = 0) →
  Φ ∈ Submodule.span (Kb l) ((D.W t).linHom (D.W t) '' {γ : D.FoxRepresentationKernel | (γ : G) ∈ H})
def Imm (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) : Prop := ∀ ξ : J g → Kb l,
  (∀ γ ∈ D.FoxRepresentationKernel, ∑ i, ξ i * PowerSeries.coeff 1 (cf (tau D γ) t (Pi.evalAddMonoidHom (fun _ : J g => ℤ_[l]) i)) = 0) → ξ = 0
def IsGenericTorsionCharacter (D : FoxMatrixLiftData l g G G₀) (t : Tor l (T0 l g)) : Prop := Imm D t ∧ ∀ t' : Tor l (T0 l g), Subgroup.zpowers t' = Subgroup.zpowers t → Sim D ⊤ t' ∧
  ∀ t'' : Tor l (T0 l g), Subgroup.zpowers t'' = Subgroup.zpowers t → (∀ γ ∈ D.FoxRepresentationKernel, tau D γ t' = tau D γ t'') → t'' = t' ∨ t'' = t'⁻¹
def Flat (D : FoxMatrixLiftData l g G G₀) : Prop := ∀ t : Tor l (T0 l g), t ≠ 1 → ∀ γ ∈ D.FoxRepresentationKernel, VanishesToOrderAt (fun s => tau D γ s - tau D γ t) t 2
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def HasNonInnerAbelianTrivialElement {H : Type} [Group H] (α : H →* MulAut F) (ab : F → T0 l g) : Prop :=
  ∃ γ : H, (∀ f, ab (α γ f) = ab f) ∧ ∀ n : ℕ, 1 ≤ n → ∀ τ : F, ∃ f : F, (τ * f * τ⁻¹)⁻¹ * α (γ ^ n) f ∉ ga F 2
def HasNonInnerOpenSubaction (l : ℕ) [Fact l.Prime] (α : G →* MulAut F) : Prop := ∃ (U : Subgroup F) (H : Subgroup G) (β : H →* MulAut U) (g : ℕ) (x : J g → U) (ab : U → T0 l g),
  IsOpen (U : Set F) ∧ IsOpen (H : Set G) ∧ (∀ (h : H) (u : U), (β h u : F) = α h u) ∧ IsSurfacePresentation₂ l x ab ∧ HasNonInnerAbelianTrivialElement β ab
end
def NonScalarCornerFirst : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → HasNonInnerAbelianTrivialElement α ab → ∀ (U : Subgroup F) (H : Subgroup G) (β : H →* MulAut U), IsOpen (U : Set F) → IsOpen (H : Set G) →
  (∀ (h : H) (u : U), (β h u : F) = α h u) → ∀ (g' : ℕ) (x' : J g' → U) (ab' : U → T0 l g'), IsSurfacePresentation₂ l x' ab' → HasNonInnerAbelianTrivialElement β ab'
def NonScalarCornerSecond : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ¬ HasNonInnerOpenSubaction l α → Flat D
def NonScalarCornerThird : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), D.X → Flat D → ∀ γ : D.FoxRepresentationKernel, ∃ y : T0 l g, ∀ t : Tor l (T0 l g), D.W t γ = t.1 y • (1 : DotProductKernelQuotient t →ₗ[Kb l] DotProductKernelQuotient t)
def NonScalarCornerFourth : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → (∀ q : F, ∃ γ, α γ = MulAut.conj q) → ¬ HasNonInnerOpenSubaction l α → ∀ γ, (∀ f, ab (α γ f) = ab f) → ∃ q : F, α γ = MulAut.conj q
def NonScalarCornerFifth : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → ∃ γ, (∀ f, ab (α γ f) = ab f) ∧ ∀ q : F, α γ ≠ MulAut.conj q
def ProEllAutomorphismProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (Q : ℕ), Gd l φ Q → Q.Prime → ∀ (η : MulAut F) (q : F), Continuous η → η * φ = MulAut.conj q * φ * η →
  (∀ f, f⁻¹ * φ f ∈ frattiniSeries₂ F l 3 ∧ f⁻¹ * η f ∈ frattiniSeries₂ F l 3) → ∃ d : F, ∀ j : ℕ, ∃ m : ℕ, ∀ f, (η f)⁻¹ * (d * (φ ^ m) f * d⁻¹) ∈ frattiniSeries₂ F l j
def NonScalarCornerSixth : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → HasNonInnerAbelianTrivialElement α ab → HasNonScalarCornerOnLine D
end OuterAction₂
end G
end PadicSections
