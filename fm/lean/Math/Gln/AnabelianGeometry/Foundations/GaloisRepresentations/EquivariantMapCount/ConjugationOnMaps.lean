import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Data
noncomputable section
namespace PadicSections.G.LocalCurveModels

def HomConjugationUnit {l : ℕ} [Fact l.Prime] {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ_[l] V] [Module ℚ_[l] W]
    (w : (Module.End ℚ_[l] W)ˣ) (u : (Module.End ℚ_[l] V)ˣ) : (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W))ˣ where
  val := { toFun := fun j => w.1 ∘ₗ j ∘ₗ u.1, map_add' := fun x y => by ext; simp, map_smul' := fun c x => by ext; simp }
  inv := { toFun := fun j => (w⁻¹).1 ∘ₗ j ∘ₗ (u⁻¹).1, map_add' := fun x y => by ext; simp, map_smul' := fun c x => by ext; simp }
  val_inv := by
    ext j v
    change w.1 ((w⁻¹).1 (j ((u⁻¹).1 (u.1 v)))) = j v
    rw [← Module.End.mul_apply (u⁻¹).1, ← Module.End.mul_apply w.1, Units.inv_mul, Units.mul_inv]; rfl
  inv_val := by
    ext j v
    change (w⁻¹).1 (w.1 (j (u.1 ((u⁻¹).1 v)))) = j v
    rw [← Module.End.mul_apply u.1, ← Module.End.mul_apply (w⁻¹).1, Units.inv_mul, Units.mul_inv]; rfl
theorem homConjugationUnit_mul {l : ℕ} [Fact l.Prime] {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ_[l] V] [Module ℚ_[l] W]
    (w w' : (Module.End ℚ_[l] W)ˣ) (u u' : (Module.End ℚ_[l] V)ˣ) : HomConjugationUnit w u * HomConjugationUnit w' u' = HomConjugationUnit (w * w') (u' * u) := by
  ext j v; rfl
theorem homConjugationUnit_inv {l : ℕ} [Fact l.Prime] {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ_[l] V] [Module ℚ_[l] W]
    (w : (Module.End ℚ_[l] W)ˣ) (u : (Module.End ℚ_[l] V)ˣ) : (HomConjugationUnit w u)⁻¹ = HomConjugationUnit w⁻¹ u⁻¹ := by
  ext j v; rfl

section DaAlg
variable {l : ℕ} [Fact l.Prime] {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ_[l] V] [Module ℚ_[l] W]
def FourConjugations (I₀ I₁ w₂ w₃ : (Module.End ℚ_[l] W)ˣ) (u₂ u₃ : (Module.End ℚ_[l] V)ˣ) (i : Fin 4) : (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W))ˣ :=
  HomConjugationUnit (![I₀, I₁, w₂⁻¹, w₃⁻¹] i) (![1, 1, u₂, u₃] i)
theorem fourConjugations_alg (I₀ I₁ w₂ w₃ : (Module.End ℚ_[l] W)ˣ) (u₂ u₃ : (Module.End ℚ_[l] V)ˣ) (m n : ℤ)
    (hanti : I₀.1 * I₁.1 = -(I₁.1 * I₀.1)) (hm : I₀.1 ^ 2 = (m : Module.End ℚ_[l] W)) (hn : I₁.1 ^ 2 = (n : Module.End ℚ_[l] W))
    (hc : Commute w₂.1 I₀.1 ∧ Commute w₃.1 I₀.1 ∧ Commute w₂.1 I₁.1 ∧ Commute w₃.1 I₁.1) :
    FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 0 * FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 1 = -(FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 1 * FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 0) ∧
    (FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 0 ^ 2).1 = (m : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W)) ∧ (FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 1 ^ 2).1 = (n : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W)) ∧
    ∀ i < 2, ∀ j ≥ 2, Commute (FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ i) (FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Units.ext
    ext j v
    change (I₀.1 * I₁.1) (j v) = -((I₁.1 * I₀.1) (j v))
    rw [hanti]; rfl
  · rw [Units.val_pow_eq_pow_val, pow_two]
    ext j v
    change (I₀.1 ^ 2) (j v) = _
    rw [hm]
    simp [Module.End.intCast_apply]
  · rw [Units.val_pow_eq_pow_val, pow_two]
    ext j v
    change (I₁.1 ^ 2) (j v) = _
    rw [hn]
    simp [Module.End.intCast_apply]
  · have k1 : ∀ (x : (Module.End ℚ_[l] W)ˣ) (y : (Module.End ℚ_[l] V)ˣ) (w : (Module.End ℚ_[l] W)ˣ), Commute w.1 x.1 →
        Commute (HomConjugationUnit x 1) (HomConjugationUnit w⁻¹ y) := by
      intro x y w h
      unfold Commute SemiconjBy
      rw [homConjugationUnit_mul, homConjugationUnit_mul, mul_one, one_mul]
      congr 1
      exact Units.ext (h.units_inv_left).symm.eq
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp at hi hj
    · exact k1 _ _ _ hc.1
    · exact k1 _ _ _ hc.2.1
    · exact k1 _ _ _ hc.2.2.1
    · exact k1 _ _ _ hc.2.2.2
theorem fourConjugations_comm (I₀ I₁ w₂ w₃ : (Module.End ℚ_[l] W)ˣ) (u₂ u₃ : (Module.End ℚ_[l] V)ˣ) (j : V →ₗ[ℚ_[l]] W) :
    (((FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 2 * FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 3 * (FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 2)⁻¹ * (FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 3)⁻¹).1 - 1) ^ 2 :
      Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W)) j =
    (w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1
      - 2 • ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) + j := by
  have e : FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 2 * FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 3 * (FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 2)⁻¹ * (FourConjugations I₀ I₁ w₂ w₃ u₂ u₃ 3)⁻¹
      = HomConjugationUnit (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂) := by
    apply Units.ext; ext j v; rfl
  rw [e, sq, Module.End.mul_apply]
  simp only [LinearMap.sub_apply, map_sub, Module.End.one_apply, two_smul]
  change (HomConjugationUnit (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂)).1 ((HomConjugationUnit (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂)).1 j)
      - (HomConjugationUnit (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂)).1 j - ((HomConjugationUnit (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂)).1 j - j)
    = (HomConjugationUnit (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂)).1 ((HomConjugationUnit (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂)).1 j)
      - ((HomConjugationUnit (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂)).1 j + (HomConjugationUnit (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂)).1 j) + j
  abel
end DaAlg

set_option linter.unusedVariables false in
theorem conjugation_on_maps_not_unipotent {l : ℕ} [Fact l.Prime] {V W A : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ_[l] V] [Module ℚ_[l] W]
    (G : A → Prop) (g0 : Option A → Module.End ℚ_[l] V) (L : AddSubgroup (V →ₗ[ℚ_[l]] W))
    (Q : (Module.End ℚ_[l] W)ˣ → Prop) (Rr : (Module.End ℚ_[l] W)ˣ → A → Prop) (p : Polynomial ℤ) (d : ℕ) (m n : ℤ)
    (I₀ I₁ w₂ w₃ : (Module.End ℚ_[l] W)ˣ) (u₂ u₃ : (Module.End ℚ_[l] V)ˣ) (σ₂ σ₃ : A)
    (hdeg : p.natDegree = d) (hrk : Module.rank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] W))) ≤ 4 * d)
    (hanti : I₀.1 * I₁.1 = -(I₁.1 * I₀.1)) (hm : I₀.1 ^ 2 = (m : Module.End ℚ_[l] W)) (hn : I₁.1 ^ 2 = (n : Module.End ℚ_[l] W))
    (hc : Commute w₂.1 I₀.1 ∧ Commute w₃.1 I₀.1 ∧ Commute w₂.1 I₁.1 ∧ Commute w₃.1 I₁.1)
    (hu₂ : u₂.1 = g0 (some σ₂)) (hu₃ : u₃.1 = g0 (some σ₃)) (hc₂ : Commute u₂.1 (g0 none)) (hc₃ : Commute u₃.1 (g0 none)) (hG₂ : G σ₂) (hG₃ : G σ₃)
    (hne : ∃ j ∈ L, (w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1
      - 2 • ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) + j ≠ 0)
    (hSa : ∀ j ∈ L, IsInSaturation L (j ∘ₗ g0 none) ∧ IsInSaturation L (I₀.1 ∘ₗ j) ∧ IsInSaturation L (I₁.1 ∘ₗ j))
    (h₂ : ∀ j ∈ L, IsInSaturation L ((w₂⁻¹).1 ∘ₗ j ∘ₗ g0 (some σ₂))) (h₃ : ∀ j ∈ L, IsInSaturation L ((w₃⁻¹).1 ∘ₗ j ∘ₗ g0 (some σ₃)))
    (hQ₀ : Q I₀) (hQ₁ : Q I₁) (hR₂ : Rr w₂⁻¹ σ₂) (hR₃ : Rr w₃⁻¹ σ₃) :
    ∃ (gE : Fin 4 → (Module.End ℚ_[l] W)ˣ) (s : Fin 4 → (Module.End ℚ_[l] V)ˣ) (Tu : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W))ˣ),
      (∀ i j, (Tu i).1 j = (gE i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 (g0 none) ∧ (j ∈ L → IsInSaturation L ((Tu i).1 j) ∧ IsInSaturation L (j ∘ₗ g0 none))) ∧
      Module.rank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] W))) ≤ 4 * p.natDegree ∧ Tu 0 * Tu 1 = -(Tu 1 * Tu 0) ∧ (Tu 0 ^ 2).1 = m ∧ (Tu 1 ^ 2).1 = n ∧
      (∀ i < 2, ∀ j ≥ 2, Commute (Tu i) (Tu j)) ∧ (∃ j ∈ L, (((Tu 2 * Tu 3 * (Tu 2)⁻¹ * (Tu 3)⁻¹).1 - 1) ^ 2 : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W)) j ≠ 0) ∧
      ∀ i, ((s i).1 = 1 ∧ Q (gE i)) ∨ ∃ σ, G σ ∧ (s i).1 = g0 (some σ) ∧ Rr (gE i) σ := by
  obtain ⟨hA, hsq0, hsq1, hcm⟩ := fourConjugations_alg (V := V) I₀ I₁ w₂ w₃ u₂ u₃ m n hanti hm hn hc
  obtain ⟨j₀, hj₀, hne⟩ := hne
  refine ⟨![I₀, I₁, w₂⁻¹, w₃⁻¹], ![1, 1, u₂, u₃], FourConjugations I₀ I₁ w₂ w₃ u₂ u₃, ?_, by rw [hdeg]; exact hrk, hA, hsq0, hsq1, hcm,
    ⟨j₀, hj₀, by rw [fourConjugations_comm]; exact hne⟩, ?_⟩
  · intro i j
    refine ⟨rfl, ?_, fun hj => ⟨?_, (hSa j hj).1⟩⟩
    · fin_cases i
      · exact Commute.one_left _
      · exact Commute.one_left _
      · exact hc₂
      · exact hc₃
    · fin_cases i
      · exact (hSa j hj).2.1
      · exact (hSa j hj).2.2
      · have e := h₂ j hj
        rw [← hu₂] at e
        exact e
      · have e := h₃ j hj
        rw [← hu₃] at e
        exact e
  · intro i
    fin_cases i
    · exact Or.inl ⟨rfl, hQ₀⟩
    · exact Or.inl ⟨rfl, hQ₁⟩
    · exact Or.inr ⟨σ₂, hG₂, hu₂, hR₂⟩
    · exact Or.inr ⟨σ₃, hG₃, hu₃, hR₃⟩
end PadicSections.G.LocalCurveModels
