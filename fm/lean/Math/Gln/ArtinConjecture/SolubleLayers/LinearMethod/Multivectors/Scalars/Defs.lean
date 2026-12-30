import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Twists
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {N : ℕ} {R : Type} [CommRing R]

section One
variable {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (𝒱 : Weight N)

abbrev EndValuedBanachSpace : Type := (Emb p K → 𝒱.d) → (Emb p K → 𝒱.d) → M p (F.Idx N)

variable {F 𝒱} (δ : Kˣ →ₜ* ℂ_[p]ˣ)

def tr (g h : GL (Fin N) K) (α : EndValuedBanachSpace F 𝒱) : EndValuedBanachSpace F 𝒱 :=
  fun u v => ∑ u', ∑ v', (𝒱.loc δ h u u' * 𝒱.loc δ g v' v) • F.pull g h (α u' v')

def move : Bool → GL (Fin N) K → EndValuedBanachSpace F 𝒱 → EndValuedBanachSpace F 𝒱
  | true, g => tr δ g⁻¹ 1
  | false, g => tr δ 1 g⁻¹

def Level (c : ℕ) (α : EndValuedBanachSpace F 𝒱) : Prop := ∀ s, ∀ g ∈ cong K N c, move δ s g α = α

def Line.Has (Λ : Line K N) (α : EndValuedBanachSpace F 𝒱) : Prop := ∀ s (k : Λ.J), move δ s k.1 α = (Λ.ϰ k : ℂ_[p]) • α

def Line.proj (Λ : Line K N) (α : EndValuedBanachSpace F 𝒱) : EndValuedBanachSpace F 𝒱 := Λ.mean fun k => move δ true k (Λ.mean fun k => move δ false k α)

def Line.IsForm {A : Type} [AddCommGroup A] [Module R A] (Λ : Line K N) (ω : GL (Fin N) K → R) (ℓ : EndValuedBanachSpace F 𝒱 → A) : Prop :=
  ∀ c α, Level δ c α → ∀ s, Follows s ω fun g => ℓ (Λ.proj δ (move δ s g α))

variable (F 𝒱) in
abbrev Line.t (Λ : Line K N) (t : Bool) (δ : Kˣ →ₜ* ℂ_[p]ˣ) : EndValuedBanachSpace F 𝒱 := F.tM t 𝒱 δ (nebentypusIndicator Λ.J Λ.ϰ)

end One

variable {V : Type} [Fintype V] [DecidableEq V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]
  (F : ∀ v, Model 𝔈 (K v)) (𝒱 : Weight N)

abbrev Scalar (G A : Type) [TopologicalSpace G] [NormedAddCommGroup A] [NormedSpace ℂ_[p] A] : Type :=
  ContinuousMultilinearMap ℂ_[p] (fun v => EndValuedBanachSpace (F v) 𝒱) (Meas p G A)

abbrev FinScalar : Type := MultilinearMap ℂ_[p] (fun v => EndValuedBanachSpace (F v) 𝒱) (FinMeas p)

variable {F 𝒱} (Λ : ∀ v, Line (K v) N)

def IsHecke {A : Type} [AddCommGroup A] [Module R A] (ω : ∀ v, GL (Fin N) (K v) → R) (δ : ∀ v, (K v)ˣ →ₜ* ℂ_[p]ˣ)
    (ℓ : (∀ v, EndValuedBanachSpace (F v) 𝒱) → A) : Prop :=
  ∀ t : ∀ v, EndValuedBanachSpace (F v) 𝒱, (∀ v, (Λ v).Has (δ v) (t v)) → ∀ v, (Λ v).IsForm (δ v) (ω v) fun α => ℓ (Function.update t v α)

def Equivariant {G A : Type} [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup A] [NormedSpace ℂ_[p] A] [Module R A]
    (ω : ∀ v, GL (Fin N) (K v) → R) (ν : ∀ v, (K v)ˣ →ₜ* ℂ_[p]ˣ) (loc : ∀ v, (K v)ˣ →ₜ* G) (σ : Scalar F 𝒱 G A) : Prop :=
  ∀ χ : Chars G ℂ_[p], IsHecke Λ ω (fun v => ν v * χ.comp (loc v)) fun t => σ t (fn χ)

variable (p) in
def CharacterLocallyConstantSpan (G : Subgroup GQ) (S : Set QPlace) : Submodule ℂ_[p] (GQ → ℂ_[p]) :=
  .span _ {f | Z.IsChar G S f ∨ Z.IsFn G S f ∧ IsLocallyConstant fun g : G => f g}

def Bounded (C : ℝ) (G : Subgroup GQ) (S : Set QPlace) (μ : FinScalar F 𝒱) : Prop :=
  ∀ t, ∀ f ∈ CharacterLocallyConstantSpan p G S, ∀ r : ℝ, (∀ g ∈ G, ‖f g‖ ≤ r) → ‖μ t f‖ ≤ C * (∏ v, ‖t v‖) * r

def Nearly (B : Base p) (ω : ∀ v, GL (Fin N) (K v) → ℂ_[p]) (G : Subgroup GQ) (S : Set QPlace) (e : V → GQ) (n : ℕ) (ρ : ℝ)
    (μ : FinScalar F 𝒱) : Prop :=
  ∀ δ, ∀ f ∈ CharacterLocallyConstantSpan p G S, Almost (K := K) B G S e δ ρ f → ∀ t : ∀ v, EndValuedBanachSpace (F v) 𝒱, (∀ v, (Λ v).Has (onUnits (δ v)) (t v) ∧ ‖t v‖ ≤ n) →
    ∀ v (α : EndValuedBanachSpace (F v) 𝒱), Level (onUnits (δ v)) n α → ‖α‖ ≤ n → ∀ s x, Rel s (ω v) x →
      (∀ g ∈ x.support, ‖x g‖ ≤ n ∧ ∀ i j, ‖g i j‖ ≤ n ∧ ‖g⁻¹ i j‖ ≤ n) →
      ‖comb x fun g => μ (Function.update t v ((Λ v).proj (onUnits (δ v)) (move (onUnits (δ v)) s g α))) f‖ ≤ 1 / (n + 1)

variable (p) in
structure Limit (X A : Type) [NormedCommRing A] [NormedAlgebra ℂ_[p] A] where
  Has : (X → ℕ → ℂ_[p]) → A → Prop
  const : ∀ c, Has (fun _ _ => c) (algebraMap _ A c)
  add : ∀ {s t a b}, Has s a → Has t b → Has (fun x m => s x m + t x m) (a + b)
  mul : ∀ {s t a b}, Has s a → Has t b → Has (fun x m => s x m * t x m) (a * b)
  bdd : ∀ {s a}, Has s a → ∀ x, ∃ C : ℝ, ∀ᶠ m in NatHyperfilter, ‖s x m‖ ≤ C
  bound : ∃ C : ℝ, ∀ {s a} {r : ℝ}, Has s a → (∀ x, ∀ᶠ m in NatHyperfilter, ‖s x m‖ ≤ r) → ‖a‖ ≤ C * r
  closed : ∀ {s}, (∀ ε : ℝ, 0 < ε → ∃ t b, Has t b ∧ ∀ x, ∀ᶠ m in NatHyperfilter, ‖s x m - t x m‖ ≤ ε) → ∃ a, Has s a

variable (p) in
def Limit.one : Limit p Unit (Ultra ℂ_[p]) where
  Has s a := Ultra.HasLim (s ()) a
  const := .const
  add := .add
  mul := .mul
  bdd h _ := h.1
  bound := ⟨1, fun h k => (h.norm_le (k ())).trans (one_mul _).ge⟩
  closed h := by
    obtain ⟨t, b, ⟨⟨C, hC⟩, -⟩, k⟩ := h 1 one_pos
    exact Ultra.exists_hasLim (C := C + 1) ((hC.and (k ())).mono fun m h => (norm_le_insert' _ _).trans (add_le_add h.1 h.2))

end ArtinSoluble.L.Multivectors
