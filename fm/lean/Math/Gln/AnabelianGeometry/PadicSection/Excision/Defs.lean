import Gln.AnabelianGeometry.PadicSection.IntermediateStatements
import Gln.AnabelianGeometry.PadicSection.Basic.Padic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p}

variable (X) in
@[ext] structure BerkovichPoint where
  toFun : X.Ω → ℝ≥0∞
  map_padic (a : ℚ_[p]) : toFun (algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k a)) = ‖a‖ₑ
  map_inv {f : X.Ω} : f ≠ 0 → toFun f⁻¹ = (toFun f)⁻¹
  map_add_le (f g : X.Ω) : toFun (f + g) ≤ max (toFun f) (toFun g)
  map_mul {f g : X.Ω} : toFun f ≠ ∞ → toFun g ≠ ∞ → toFun (f * g) = toFun f * toFun g

namespace BerkovichPoint

instance instCoeFunForallΩENNReal : CoeFun (BerkovichPoint X) fun _ => X.Ω → ℝ≥0∞ := ⟨toFun⟩

instance instTopologicalSpace : TopologicalSpace (BerkovichPoint X) := .induced toFun inferInstance

instance instMulActionGalois : MulAction X.Galois (BerkovichPoint X) where
  smul σ x :=
    { toFun f := x (σ⁻¹ f)
      map_padic a := by rw [apply_algebraMap, x.map_padic]
      map_inv h := by rw [map_inv₀, x.map_inv (by simpa using h)]
      map_add_le f g := by rw [map_add]; exact x.map_add_le _ _
      map_mul hf hg := by rw [_root_.map_mul, x.map_mul hf hg] }
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable (x : BerkovichPoint X)

theorem smul_apply (σ : X.Galois) (f : X.Ω) : (σ • x) f = x (σ⁻¹ f) := rfl

@[simp] protected theorem map_zero : x 0 = 0 := by simpa using x.map_padic 0

@[simp] protected theorem map_one : x 1 = 1 := by simpa using x.map_padic 1

@[simp] protected theorem map_neg (f : X.Ω) : x (-f) = x f := by
  have h : x (-1) = 1 := by simpa using x.map_padic (-1)
  have key (g : X.Ω) : x (-g) ≤ x g := by
    by_cases hg : x g = ∞
    · simp [hg]
    · rw [← neg_one_mul, x.map_mul (by simp [h]) hg, h, one_mul]
  exact (key f).antisymm (by simpa using key (-f))

def ring : ValuationSubring X.Ω where
  carrier := {f | x f ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' hf hg := (x.map_add_le _ _).trans (max_le hf hg)
  mul_mem' hf hg := (x.map_mul (ne_top_of_le_ne_top ENNReal.one_ne_top hf)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hg)).trans_le (mul_le_one' hf hg)
  mem_or_inv_mem' f := by
    by_cases hf : f = 0
    · simp [hf]
    · simpa [x.map_inv hf] using le_total (x f) 1

@[simp] theorem mem_ring {f : X.Ω} : f ∈ x.ring ↔ x f ≤ 1 := .rfl

end BerkovichPoint

def pointsOver (W : X.Cover) (v : ValuationSubring X.Ω) : Set (BerkovichPoint X) :=
  {x | ∀ f ∈ W, f ∈ v → x f ≤ 1}

def decomposition (W : X.Cover) (v : ValuationSubring X.Ω) : Subgroup X.Galois :=
  W.fixingSubgroup ⊓ MulAction.stabilizer X.Galois v

theorem conj_mem_decomposition {Z : X.Cover} {v : ValuationSubring X.Ω} {γ σ : X.Galois}
    (hγ : γ ∈ decomposition Z v) (hσ : σ ∈ decomposition (Z ⊔ X.geometric) v) :
    γ⁻¹ * σ * γ ∈ decomposition (Z ⊔ X.geometric) v := by
  obtain ⟨h₁, h₂⟩ := mem_fixingSubgroup_sup.1 hσ.1
  have h : γ⁻¹ * σ * γ ∈ decomposition Z v := mul_mem (mul_mem (inv_mem hγ) ⟨h₁, hσ.2⟩) hγ
  exact ⟨mem_fixingSubgroup_sup.2 ⟨h.1, (normal_fixingSubgroup X.geometric).conj_mem' σ h₂ γ⟩, h.2⟩

theorem mem_fixingSubgroup_sup_simple {Z : X.Cover} {σ : X.Galois} {s : X.Ω} :
    σ ∈ (Z ⊔ X.F⟮s⟯).fixingSubgroup ↔ σ ∈ Z.fixingSubgroup ∧ σ s = s := by
  rw [mem_fixingSubgroup_sup, mem_fixingSubgroup_adjoin]
  simp only [Set.mem_singleton_iff, forall_eq]

theorem mem_decomposition {W : X.Cover} {v : ValuationSubring X.Ω} {σ : X.Galois} :
    σ ∈ decomposition W v ↔ σ ∈ W.fixingSubgroup ∧ σ • v = v := .rfl

structure IsUnramifiedAt (W : X.Cover) (v : ValuationSubring X.Ω) (n : ℕ) (s : X.Ω) : Prop where
  ne_zero : s ≠ 0
  pow_mem : s ^ n ∈ W
  valuation : ∀ w ≤ v, ∃ h ∈ W, w.valuation s = w.valuation h

def unramifiedCharacters (W : X.Cover) (v : ValuationSubring X.Ω) (n : ℕ) :
    Set (decomposition W v → X.Ω) :=
  {χ | ∃ s, IsUnramifiedAt W v n s ∧ ∀ σ, χ σ = σ.1 s / s}

def HasRootOff (W : X.Cover) (v : ValuationSubring X.Ω) (n : ℕ) (u : X.Ω) : Prop :=
  ∃ r : BerkovichPoint X → X.Ω, ∀ x ∉ pointsOver W v,
    r x ^ n = u ∧ (∀ᶠ y in 𝓝 x, r y = r x) ∧ ∀ σ ∈ W.fixingSubgroup, r (σ • x) = σ (r x)

structure IsDoubleCoverAt (Z Z' : X.Cover) (v : ValuationSubring X.Ω) : Prop where
  le : Z ≤ Z'
  isEtale : X.IsEtale Z'
  inert : ∃ σ ∈ decomposition (Z ⊔ X.geometric) v, σ ∉ Z'.fixingSubgroup
  split : ∃ ε : BerkovichPoint X → ZMod 2, ContinuousOn ε (pointsOver (Z ⊔ X.geometric) v)ᶜ ∧
    ∀ σ ∈ (Z ⊔ X.geometric).fixingSubgroup, ∀ x ∉ pointsOver (Z ⊔ X.geometric) v,
      ε (σ • x) = ε x ↔ σ ∈ Z'.fixingSubgroup

def HasPatching (Y A : Type) [TopologicalSpace Y] [TopologicalSpace A] [Add A] : Prop :=
  ∀ (S T : Set Y) (f : Y → A), IsClosed S → IsClosed T → S ∪ T = .univ → ContinuousOn f (S ∩ T) →
    ∃ g h : Y → A, ContinuousOn g S ∧ ContinuousOn h T ∧ ∀ y ∈ S ∩ T, f y = g y + h y

variable (p) in
def IsIrrationalRadius (r : ℝ≥0) : Prop := r ≠ 0 ∧ ∀ (n : ℕ) (m : ℤ), n ≠ 0 → r ^ n ≠ (p : ℝ≥0) ^ m

variable {l : ℕ} [Fact l.Prime]

structure IsCharacterOn (D : Subgroup X.Galois) (c : X.Galois → ℚ_[l]) : Prop where
  continuousOn : ContinuousOn c D
  map_mul : ∀ σ ∈ D, ∀ τ ∈ D, c (σ * τ) = c σ + c τ

def Annihilates (D : Subgroup X.Galois) (γ : X.Galois) (d : ℕ) (Q : Polynomial ℚ_[l]) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℚ_[l] M] [FiniteDimensional ℚ_[l] M] (T : Module.End ℚ_[l] M)
    (φ : M →ₗ[ℚ_[l]] X.Galois → ℚ_[l]), Module.finrank ℚ_[l] M ≤ d → (∀ m, IsCharacterOn D (φ m)) →
    (∀ m, ∀ σ ∈ D, φ (T m) σ = φ m (γ⁻¹ * σ * γ)) → ∀ m, ∀ σ ∈ D, φ (Polynomial.aeval T Q m) σ = 0

variable (l) in
def relativeCohomology (W : X.Cover) (V : Set (BerkovichPoint X)) (x₀ : BerkovichPoint X) :
    Submodule ℚ_[l] (BerkovichPoint X → ℚ_[l]) where
  carrier := {τ | ContinuousOn τ V ∧ (∀ x ∉ V, τ x = 0) ∧ τ x₀ = 0 ∧
    ∃ c ∈ X.cohomology l W, ∀ σ ∈ W.fixingSubgroup, ∀ x ∈ V, τ (σ • x) = c σ + τ x}
  zero_mem' := ⟨continuousOn_const, by simp, rfl, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro τ τ' ⟨h₁, h₂, h₃, c, hc, h₄⟩ ⟨k₁, k₂, k₃, c', hc', k₄⟩
    refine ⟨h₁.add k₁, fun x h => by simp [h₂ x h, k₂ x h], by simp [h₃, k₃], c + c',
      add_mem hc hc', fun σ hσ x hx => ?_⟩
    simp only [Pi.add_apply, h₄ σ hσ x hx, k₄ σ hσ x hx]
    ring
  smul_mem' := by
    rintro a τ ⟨h₁, h₂, h₃, c, hc, h₄⟩
    exact ⟨h₁.const_smul a, fun x h => by simp [h₂ x h], by simp [h₃], a • c,
      Submodule.smul_mem _ a hc, fun σ hσ x hx => by simp [h₄ σ hσ x hx, mul_add]⟩

def HasRelativeCharpoly (W : X.Cover) (V : Set (BerkovichPoint X)) (x₀ : BerkovichPoint X) (γ : X.Galois)
    (R : Polynomial ℚ_[l]) : Prop :=
  ∃ (_ : FiniteDimensional ℚ_[l] (relativeCohomology l W V x₀))
    (T : Module.End ℚ_[l] (relativeCohomology l W V x₀)),
    (∀ τ x, (T τ).1 x = τ.1 (γ⁻¹ • x)) ∧ T.charpoly = R

structure IsSplitKummer (W : X.Cover) (v : ValuationSubring X.Ω) (γ : X.Galois) (y : X.Ω) : Prop where
  ne_zero : y ≠ 0
  pow_mem : y ^ p ∈ W
  stable : γ y / y ∈ W
  split : ∀ σ ∈ decomposition W v, σ y = y

end MainClauses.AnabelianReciprocity.PadicSection.Excision
