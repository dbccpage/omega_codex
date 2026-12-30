import Gln.ZilberPink.SiegelEffective.Statement

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory
open SiegelZilberPink SiegelEffective Matrix MvPolynomial
variable {g h : ℕ}

abbrev Pair (g h : ℕ) := Submodule ℚ (Mat g ℚ × Mat h ℚ)
def IsLie (𝔥 : Pair g h) : Prop := ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ 𝔥
def rspan (𝔥 : Pair g h) : Submodule ℝ (Mat g ℝ × Mat h ℝ) :=
  Submodule.span ℝ ((fun A : Mat g ℚ × Mat h ℚ => (toR A.1, toR A.2)) '' 𝔥)
def fibre (𝔥 : Pair g h) (s : Pt h) : Set (Pt g) := {τ ∈ siegel g | (cx τ, cx s) ∈ rspan 𝔥}

def orbit (g : ℕ) (s : Pt h) : Set (Pt g) := {τ | ∃ 𝔥 : Pair g h, IsLie 𝔥 ∧ fibre 𝔥 s = {τ}}
def hecke (g : ℕ) (s : Pt h) : Set (Pt g) :=
  {τ | ∃ 𝔥 : Pair g h, IsLie 𝔥 ∧ τ ∈ fibre 𝔥 s ∧ ∀ A, (A, 0) ∈ 𝔥 → A = 0}
def IsHom (s : Pt h) (τ : Pt g) (α : Matrix (SymplecticIndex g) (SymplecticIndex h) ℤ) : Prop :=
  cx τ * α.map (Int.cast : ℤ → ℝ) = α.map (Int.cast : ℤ → ℝ) * cx s
def quotients (g : ℕ) (s : Pt h) : Set (Pt g) :=
  {τ ∈ siegel g | ∀ v : SymplecticIndex g → ℤ, (∀ α, IsHom s τ α → v ᵥ* α = 0) → v = 0}
def Isog (n : ℕ) (s τ : Pt g) : Prop := ∃ α, IsHom s τ α ∧ α.det ≠ 0 ∧ α.det.natAbs ≤ n

section
variable (Γ : Subgroup (Sp g)) (s : Pt h) (M ω : ℕ) (V : Set (Pt g))
def Weak (S : Set (Pt g)) : Prop := ∃ 𝔩 τ, Nor 𝔩 τ ∧ S = orb Γ (ws 𝔩 τ)
def SpecialAt (S : Set (Pt g)) : Prop := ∃ 𝔥 : Pair g h, IsLie 𝔥 ∧ (fibre 𝔥 s).Nonempty ∧ S = orb Γ (fibre 𝔥 s)
def defectAt (W : Set (Pt g)) : ℤ :=
  (sInf {n | ∃ S, SpecialAt Γ s S ∧ W ⊆ S ∧ dim (forms Γ) S = n} : ℕ) - (dim (forms Γ) W : ℤ)
def OptimalAt (W : Set (Pt g)) : Prop := Subvariety (forms Γ) W ∧ W ⊆ V ∧
  ∀ W', Subvariety (forms Γ) W' → W ⊂ W' → W' ⊆ V → defectAt Γ s W < defectAt Γ s W'
def Isolated (τ : Pt g) : Prop := τ ∈ V ∧ ∀ S, Weak Γ S → τ ∈ S → S ⊆ V → S = orb Γ {τ}

def FewAt : Prop := {W | OptimalAt Γ s V W}.Finite ∧ {W | OptimalAt Γ s V W}.ncard ≤ ω ∧
  ∀ W, OptimalAt Γ s V W → CutBy Set.univ M ω W
def Closure : Prop := ∃ 𝒬 : Finset (Set (Pt g)), 𝒬.card ≤ ω ∧
  (∀ Q ∈ 𝒬, SpecialAt Γ s Q ∧ Q ⊆ V ∧ CutBy Set.univ M ω Q) ∧
  IsLeast {Z | Closed (forms Γ) Z ∧ V ∩ orbit g s ⊆ Z} (⋃₀ 𝒬) ∧ ∀ S, SpecialAt Γ s S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q
def Points : Prop := ∃ F : Finset (Pt g), F.card ≤ ω ∧ ↑F ⊆ V ∧ (∀ τ ∈ orbit g s, Isolated Γ V τ → τ ∈ orb Γ F) ∧
  (Subvariety (forms Γ) V → dim (forms Γ) V = 1 → ¬ SpecialAt Γ s V → ∀ τ ∈ V ∩ orbit g s, Isolated Γ V τ)
def PinkAt : Prop := Subvariety (forms Γ) V → ∀ S, IsLeast {S | SpecialAt Γ s S ∧ V ⊆ S} S →
  ∃ P : MvPolynomial (LevelCharacteristic g M) ℂ, Form Set.univ ω P ∧ (∃ τ ∈ V, eval (thetaNull₂ M τ) P ≠ 0) ∧ ∀ T, SpecialAt Γ s T →
    dim (forms Γ) V + dim (forms Γ) T < dim (forms Γ) S → ∀ τ ∈ V ∩ T, eval (thetaNull₂ M τ) P = 0
def SoundAt : Prop := (∀ S, Weak Γ S → Subvariety (forms Γ) S) ∧
  (∀ S, SpecialAt Γ s S ↔ Weak Γ S ∧ (S ∩ orbit g s).Nonempty) ∧
  (∀ W, Subvariety (forms Γ) W → ∃ S, IsLeast {S | SpecialAt Γ s S ∧ W ⊆ S} S) ∧
  (∀ S, Special Γ S → SpecialAt Γ s S) ∧ ((∃ 𝔱, domain 𝔱 = {s}) → ∀ S, SpecialAt Γ s S → Special Γ S)
end

def Words : Prop := (∀ g n, ∀ τ ∈ siegel g, ∀ s, Isog n s τ → τ ∈ quotients g s) ∧ ∀ g h, ∀ s ∈ siegel h,
  quotients g s ⊆ hecke g s ∧ hecke g s ⊆ orbit g s ∧ (∀ 𝔱 τ, domain 𝔱 = {τ} → τ ∈ orbit g s) ∧
    ∀ Γ : Subgroup (Sp g), Congruence Γ → SoundAt Γ s

def AndrePinkZannier : Prop := ∀ g h, ∀ s ∈ siegel h, ∀ Γ : Subgroup (Sp g), Congruence Γ → ∀ V, Subvariety (forms Γ) V →
  ((∀ Z, Closed (forms Γ) Z → V ∩ orbit g s ⊆ Z → V ⊆ Z) ↔ Weak Γ V ∧ (V ∩ orbit g s).Nonempty)

def Uniform : Prop := ∀ g h M, 0 < M → lev g ∣ M → ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) →
  ∀ V, Closed (forms Γ) V → ∀ δ, CutBy Set.univ M δ V → ∀ s ∈ siegel h, ∀ ω, ω = ack 9 (δ + M + h) →
    FewAt Γ s M ω V ∧ Closure Γ s M ω V ∧ Points Γ s ω V ∧ PinkAt Γ s M ω V

def Degree : Prop := ∀ g h M, 0 < M → lev (g + h) ∣ M → ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) →
  ∀ V, Closed (forms Γ) V → ∀ δ (K : Subfield ℂ), CutBy K M δ V → ∀ s ∈ siegel h, DegLe K M 1 s → ∀ τ ∈ V,
    OptimalAt Γ s V (orb Γ {τ}) ∨ τ ∈ orbit g s ∧ Isolated Γ V τ → DegLe K M (ack 9 (δ + M)) τ

def size (M D : ℕ) : ℕ := (ack 7 M * D) ^ ack 7 M
def Complexity : Prop := ∀ g h M, 0 < M → lev (g + h) ∣ M → ∀ D d K, IsFiniteOverPurelyTranscendental D K → ∀ τ ∈ siegel g, ∀ s ∈ siegel h,
  DegLe K.toSubfield M d τ → DegLe K.toSubfield M d s → ∃ (γ : Sp g) (γ' : Sp h) (𝔥 : Pair g h),
    IsLeast {𝔥 | IsLie 𝔥 ∧ act γ.1 τ ∈ fibre 𝔥 (act γ'.1 s)} 𝔥 ∧ 𝔥 ≤ Submodule.span ℚ {A | A ∈ 𝔥 ∧ ∃ Z Z',
      A = (toQ Z, toQ Z') ∧ (∀ i j, (Z i j).natAbs ≤ size M (D * d)) ∧ ∀ i j, (Z' i j).natAbs ≤ size M (D * d)}
def Isogeny : Prop := ∀ g M, 0 < M → lev (g + g) ∣ M → ∀ D d K, IsFiniteOverPurelyTranscendental D K → ∀ τ ∈ siegel g, ∀ s ∈ siegel g,
  DegLe K.toSubfield M d τ → DegLe K.toSubfield M d s → ∀ n, Isog n s τ → Isog (size M (D * d)) s τ

end AndrePinkZannierTheory
