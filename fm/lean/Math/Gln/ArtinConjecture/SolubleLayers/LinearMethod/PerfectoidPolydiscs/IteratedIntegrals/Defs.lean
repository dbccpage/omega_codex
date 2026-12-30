import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SectionsAndCoordinates
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} (Λ : Legs F)
  {J V : Type} [LinearOrder J] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

structure IsContour (s : ℝ) (Ψ : Option J → K → ℂ_[p]) : Prop where
  smooth : ∀ i, IsLocallyConstant (Ψ i)
  small : ∀ i u, ‖u‖ ≤ s → Ψ i u = Ψ none 0
  large : ∀ i u, s⁻¹ ≤ ‖u‖ → Ψ i u = 0
  root : ∀ u u', ‖u‖ = ‖u'‖ → Ψ none u = Ψ none u'

variable (J) in
@[ext] structure Node where
  par : J → Option J
  u : J → K
  y : J → Λ.B1.X
  ne : ∀ j σ, Λ.l σ (y j) ≠ 0
  lt : ∀ j i, par j = some i → i < j
  eq : ∀ j i, par j = some i → u j ≠ 0 → y j = u j • y i

instance : SMul (J → Kˣ) (Node Λ J) where
  smul γ ω := ⟨ω.par, fun j => (γ j / (ω.par j).elim 1 γ : Kˣ) * ω.u j, fun j => (γ j : K) • ω.y j,
    fun j σ => by rw [Legs.l, Cover.q_smul]; exact mul_ne_zero ((map_ne_zero _).2 (γ j).ne_zero) (ω.ne j σ), ω.lt,
    fun j i h n => by
      rw [ω.eq j i h (right_ne_zero_of_mul n), h, smul_smul, smul_smul, mul_right_comm, ← Units.val_mul, Option.elim, div_mul_cancel]⟩
section
variable {Λ} (γ : J → Kˣ) (ω : Node Λ J) (j : J)
@[simp] theorem smul_par : (γ • ω).par = ω.par := rfl
@[simp] theorem smul_u : (γ • ω).u j = (γ j / (ω.par j).elim 1 γ : Kˣ) * ω.u j := rfl
@[simp] theorem smul_y : (γ • ω).y j = (γ j : K) • ω.y j := rfl
end
instance : MulAction (J → Kˣ) (Node Λ J) where
  one_smul ω := Node.ext rfl (funext fun j => by rw [smul_u]; cases ω.par j <;> simp) (funext fun j => by simp)
  mul_smul a b ω := Node.ext rfl (funext fun j => by
    simp only [smul_u, smul_par, ← mul_assoc, ← Units.val_mul, div_mul_div_comm]; cases ω.par j <;> simp) (funext fun j => mul_smul _ _ _)

def uniformiserPowers (k : J → ℤ) (j : J) : Kˣ := Units.mk0 Λ.U.π Λ.U.ne ^ k j

def box (r : ℝ) : Set (Node Λ J) := {ω | ∀ j, Λ.B1.D.rad (ω.y j) ∈ Set.Icc r (1 - r) ∧ ∀ σ, r ≤ ‖Λ.l σ (ω.y j)‖}

def near (par : J → Option J) (σ : J → Emb p K) (γ : J → Kˣ) : Filter (Node Λ J) := 𝓟 {ω | ω.par = par} ⊓
  ⨅ j, comap (·.u j) (𝓝 ((γ j / (par j).elim 1 γ : Kˣ) : K)) ⊓ comap (fun ω => Λ.B1.D.rad (ω.y j - (γ j : K) • Λ.t (σ j))) (𝓝 0)

variable [Fintype J] {Λ}
def term (Ψ : J → Option J → K → ℂ_[p]) (f : J → Λ.B1.D.hol) (n : J → ℕ) (ω : Node Λ J) : ℂ_[p] :=
  ∏ j, Ψ j (ω.par j) (ω.u j) * ((f j).1 (ω.y j) / Λ.B1.D.T (ω.y j) 0 1 ^ n j)

variable (Λ J) in
def terms (s : ℝ) : Set (Node Λ J → ℂ_[p]) := {Φ | ∃ Ψ f n, (∀ j, IsContour s (Ψ j)) ∧ term Ψ f n = Φ}

def IsInt (s : ℝ) (Φ : Node Λ J → ℂ_[p]) : Prop :=
  ∀ r > 0, ∃ Φ' ∈ Submodule.span ℂ_[p] (terms Λ J s), ∀ ω ∈ box Λ r, ‖Φ ω - Φ' ω‖ ≤ r

def move (w : Emb p K → ℕ) (k : J → ℤ) (Φ : Node Λ J → ℂ_[p]) (ω : Node Λ J) : ℂ_[p] :=
  Φ (uniformiserPowers Λ (-k) • ω) / ∏ j, ∏ τ, Λ.l τ ((uniformiserPowers Λ (-k) • ω).y j) ^ w τ

structure IsIntegral (ε : J → Kˣ →ₜ* ℂ_[p]ˣ) (v : (Kˣ →ₜ* ℂ_[p]ˣ) → (J → Emb p K) → (J → Kˣ) → V) (I : (Node Λ J → ℂ_[p]) →ₗ[ℂ_[p]] V) : Prop where
  bound : ∃ L ≥ (1 : ℝ), ∀ w, ∀ s > 0, ∃ r > 0, ∃ c > 0, ∀ k Φ, ∀ B > 0, IsInt s Φ → (∀ ω ∈ box Λ r, ‖Φ ω‖ ≤ B) →
    ‖I (move w k Φ)‖ ≤ c * L ^ (∑ j, (k j).natAbs) * B
  regular : ∀ s > 0, ∀ Ψ f n k, (∀ j, IsContour s (Ψ j)) → (∃ j, ∀ i, Ψ j (some i) = 0) → I (move 0 k (term Ψ f n)) = 0
  residue : ∀ χ (w : Emb p K → ℕ), IsAlg χ → (∀ τ, integerWeights χ τ = w τ ∧ 1 ≤ w τ) → ∃ N : ℕ, ∀ s > 0,
    ∀ Φ (a : (J → Option J) → (J → Emb p K) → ℂ_[p]), IsInt s Φ → (∀ ω j, ‖ω.u j‖ ≠ 1 → Φ ω = 0) →
    (∀ par σ (γ : J → Kˣ), (∀ j, ‖(γ j : K)‖ = 1) →
      (fun ω => Φ ω - a par σ * ∏ j, ((ε j * sm χ) (γ j) : ℂ_[p])⁻¹) =O[near Λ par σ γ] fun ω => ‖fun j => Λ.l (σ j) (ω.y j)‖ ^ N) →
    ∀ k, I (move w k Φ) = ∑ σ, (a (fun _ => none) σ * ∏ j, ∏ τ, Λ.per (σ j) τ ^ w τ) • v χ σ (uniformiserPowers Λ k)
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
