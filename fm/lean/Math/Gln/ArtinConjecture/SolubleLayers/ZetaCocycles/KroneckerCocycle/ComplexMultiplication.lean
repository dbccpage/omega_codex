import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctionsDefs
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology
open NumberField.ComplexEmbedding (conjugate)
open scoped Real
namespace ArtinSoluble.Z.K
variable (k : Type) [Field k] [NumberField k]

scoped instance (priority := low) decEmb : DecidableEq (k →+* ℂ) := Classical.decEq _

abbrev Pl : Type := HeightOneSpectrum (𝓞 k)
abbrev Af : Type := FiniteAdeleRing (𝓞 k) k

def psi : AddChar (Af k) ℂ := Classical.epsilon fun ψ => IsLocallyConstant ψ ∧
  ∀ x : k, ψ (algebraMap k _ x) = Complex.exp (-(2 * π * Complex.I * (Algebra.trace ℚ k x : ℚ)))

variable {k}

open Classical in
def idem (P : Set (Pl k)) : Af k :=
  ⟨fun w => if w ∈ P then 1 else 0, .of_forall fun w => by
    dsimp only; split_ifs; exacts [one_mem _, zero_mem _]⟩

variable {p : ℕ} [Fact p.Prime]

def Induces (ι : ℂ →+* ℂ_[p]) (σ : k →+* ℂ) (w : Pl k) : Prop := ∀ x : 𝓞 k, x ∈ w.asIdeal ↔ ‖ι (σ x)‖ < 1

def padicEmb (ι : ℂ →+* ℂ_[p]) (σ : k →+* ℂ) (x : Af k) : ℂ_[p] :=
  limUnder ((𝓝 x).comap (algebraMap k (Af k))) fun y => ι (σ y)

variable {n : Type} [Fintype n]

def box (S : Set (Pl k)) (x : n → Af k) (m : k) : Set (n → Af k) :=
  {y | ∀ i, ∀ w ∈ S, Valued.v (y i w - x i w) ≤ w.valuation k m}

variable (k n) in
def dim : ℕ := Fintype.card n * (Module.finrank ℚ k / 2)

def coset (P : Set (Pl k)) (x : n → Af k) (m : ℕ) : Set (n → Af k) := 
  {l | l ∈ box Pᶜ x m ∧ ∀ u ∈ box .univ 0 (m : k), psi k (idem P * (u ⬝ᵥ l)) = 1}

def schwartz (P : Set (Pl k)) (x : n → Af k) (m : ℕ) : (n → Af k) → ℂ :=
  (coset P x m).indicator fun l =>
    ((∏ᶠ w ∈ P, FinitePlace.mk w (m : k) : ℝ) : ℂ) ^ Fintype.card n * psi k (-(idem P * (x ⬝ᵥ l)))

variable (p k) in
structure CMTypeData where
  odd : p ≠ 2
  isCM : IsCMField k
  unr : ¬ (p : ℤ) ∣ discr k
  j : ℂ ≃+* PadicAlgCl p
  Φ : Finset (k →+* ℂ)
  type : ∀ σ, conjugate σ ∈ Φ ↔ σ ∉ Φ
  b : (Af k)ˣ

namespace CMTypeData
variable (X : CMTypeData k p)

def ι : ℂ →+* ℂ_[p] := (algebraMap (PadicAlgCl p) ℂ_[p]).comp X.j.toRingHom

def Ω : X.Φ → ℂ_[p] := period X.ι X.Φ

def conn : Set (Pl k) := {w | ∃ σ ∈ X.Φ, Induces X.ι σ w}

def mixed : Set (Pl k) := {w | w ∈ X.conn ∧ ∃ σ ∉ X.Φ, Induces X.ι σ w}

def mult : Set (Pl k) := {w | ∀ σ ∉ X.Φ, ¬ Induces X.ι σ w}

def flip (τ : k →+* ℂ) (b : (Af k)ˣ) : CMTypeData k p where
  __ := X
  Φ := {σ | σ ∈ X.Φ ↔ σ ≠ τ ∧ conjugate σ ≠ τ}
  type σ := by
    have : conjugate (conjugate σ) = σ := star_star σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, X.type, this]; tauto
  b := b

theorem card_Φ : X.Φ.card = Module.finrank ℚ k / 2 := by
  have : X.Φᶜ.card = X.Φ.card :=
    Finset.card_bijective conjugate star_involutive.bijective fun σ => by simp [X.type]
  have h := Finset.card_add_card_compl X.Φ
  rw [Embeddings.card] at h; omega

variable (n) in
def ord : Fin (dim k n) ≃ n × X.Φ := (Fintype.equivFinOfCardEq (by simp [dim, X.card_Φ])).symm

def gl [DecidableEq n] : GL n k →* GL (n × X.Φ) ℂ :=
  Units.map ((blockDiagonalRingHom n X.Φ ℂ).comp (RingHom.pi fun σ : X.Φ => σ.1.mapMatrix)).toMonoidHom

def co : (n → k) →+ (n → Af k) where
  toFun x i := X.b⁻¹.val * algebraMap k _ (x i)
  map_zero' := by funext i; simp
  map_add' _ _ := by funext i; simp [mul_add]

def frac (φ : (n → Af k) → ℂ) (e : n → (k →+* ℂ) → ℕ) : Frac (n × X.Φ) := fun l u =>
  Function.extend (emb X.Φ) (φ ∘ X.co) 0 l * ∏ a, u a ^ e a.1 a.2 * star (l a) ^ e a.1 (conjugate a.2.1)

def per (e : n → (k →+* ℂ) → ℕ) : ℂ_[p] :=
  ∏ a : n × X.Φ, (padicEmb X.ι a.2.1 X.b.val / X.Ω a.2) ^ (e a.1 a.2 + 1) *
    (X.ι (2 * π * Complex.I) / (padicEmb X.ι (conjugate a.2.1) X.b.val * X.Ω a.2)) ^ e a.1 (conjugate a.2.1)

open Classical in
def test (x : n → Af k) (m : ℕ) (e : n → (k →+* ℂ) → ℕ) : (n → Af k) → ℂ_[p] :=
  (box X.mixedᶜ x m ∩ box X.mixed 0 1).indicator fun y =>
    ∏ i, ∏ σ with ∀ w ∈ X.mixed, ¬ Induces X.ι σ w, padicEmb X.ι σ (y i) ^ e i σ

end CMTypeData

variable (p) in
def Witt : Subring ℂ_[p] := (Subring.closure {z | ∃ n : ℕ, ¬ p ∣ n ∧ z ^ n = 1}).topologicalClosure

variable (k n) in
structure Config [DecidableEq n] where
  Γ : Type
  [group : Group Γ]
  ρ : Γ →* GL n k
  bounded : ∃ D : ℕ, D ≠ 0 ∧ ∀ γ i j, IsIntegral ℤ (D * (ρ γ).val i j)
  w₁ : Pl k
  Z : TopologicalSpace.CompactOpens (n → w₁.adicCompletion k)
  Z_smul : ∀ γ, ∀ x ∈ Z, (ρ γ).val.map (algebraMap k _) *ᵥ x ∈ Z
  Z_zero : 0 ∉ Z
  w₂ : Pl k
  Y : TopologicalSpace.CompactOpens (n → w₂.adicCompletion k)
  Y_smul : ∀ γ, ∀ y ∈ Y, y ᵥ* (ρ γ).val.map (algebraMap k _) ∈ Y
  Y_zero : 0 ∉ Y
  V : Type
  [act : MulAction Γ V]
  free : ∀ (γ : Γ) (v : V), γ • v = v → γ = 1
  E : V → Submodule k (n → k)
  E_smul : ∀ γ v, ∀ x ∈ E v, (ρ γ).val *ᵥ x ∈ E (γ • v)
  E_miss : ∀ v, ∀ x ∈ Z, ∃ y : n → k, (∀ a ∈ E v, y ⬝ᵥ a = 0) ∧ (fun i => algebraMap k _ (y i)) ⬝ᵥ x ≠ 0

namespace Config
attribute [instance] group act
variable [DecidableEq n] (G : Config k n)

def Bdry (s : List G.V) : Prop :=
  ∀ y ∈ G.Y, ∃ a : n → k, (∀ v ∈ s, a ∈ G.E v) ∧ y ⬝ᵥ (fun i => algebraMap k _ (a i)) ≠ 0

def Fits (X : CMTypeData k p) : Prop := G.w₁ ∉ X.conn ∧ G.w₂ ∈ X.mult ∧ G.w₁ ≠ G.w₂

def supp : Set (n → Af k) := {x | (fun i => x i G.w₁) ∈ G.Z ∧ (fun i => x i G.w₂) ∈ G.Y}

end Config
end ArtinSoluble.Z.K
