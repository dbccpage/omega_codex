import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Logarithm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Dense
open Filter Matrix Family

variable {l r g : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ]

lemma isCongruence_of_linearMap {K A : Type} [NormedField K] [Algebra ℤ_[l] K] [NormSMulClass ℤ_[l] K]
    [Ring A] [Algebra ℤ_[l] A] [Module.Finite ℤ_[l] A] (hl : l ≠ 2) {ρ : Γ →* Mat r K}
    (β : A →ₗ[ℤ_[l]] Mat r K) (h1 : β 1 = 1)
    (h : ∀ γ, ∃ S : A, ∀ b, β ((1 + (l : ℤ_[l]) • S) * b) = ρ γ * β b) : IsCongruence l ρ := by
  let O : Subalgebra ℤ_[l] (Mat r K) :=
    { carrier := {X | ∃ a, ∀ b, β (a * b) = X * β b}
      add_mem' := fun ⟨a, h⟩ ⟨a', h'⟩ => ⟨a + a', by simp [add_mul, h, h']⟩
      mul_mem' := fun ⟨a, h⟩ ⟨a', h'⟩ => ⟨a * a', by simp [mul_assoc, h, h']⟩
      algebraMap_mem' := fun c => ⟨algebraMap _ _ c, by simp [← Algebra.smul_def]⟩ }
  have hO : O.toSubmodule ≤ LinearMap.range β := fun X ⟨a, h⟩ => ⟨a, by simpa [h1] using h 1⟩
  refine ⟨hl, O, .of_fg ((Submodule.fg_range β).of_le hO), fun γ => ?_⟩
  obtain ⟨S, hS⟩ := h γ
  have e : ρ γ = 1 + (l : ℤ_[l]) • β S := by simpa [h1] using (hS 1).symm
  refine ⟨⟨β S, S, fun b => smul_right_injective _ (prime_ne_zero (l := l) (K := K)) ?_⟩, e⟩
  have : (l : ℤ_[l]) • β (S * b) = (l : ℤ_[l]) • (β S * β b) := by simpa [e, add_mul] using hS b
  simpa only [Nat.cast_smul_eq_nsmul] using this

variable {Ω : Mat g ℂ} (R : Summand Ω r) (κ : ℂ ≃+* ℂ_[l])

def congruent : Submonoid (Mat (g + g) ℤ_[l]) where
  carrier := {γ | (∃ S, γ = 1 + (l : ℤ_[l]) • S) ∧ ∀ γ', R.block κ (γ * γ') = R.block κ γ * R.block κ γ'}
  one_mem' := ⟨⟨0, by simp⟩, by simp⟩
  mul_mem' {γ γ'} := fun ⟨⟨S, e⟩, h⟩ ⟨⟨S', e'⟩, h'⟩ =>
    ⟨⟨S' + S * γ', by rw [e, add_mul, one_mul, smul_add, ← add_assoc, ← e', smul_mul_assoc]⟩,
      fun _ => by simp only [mul_assoc, h, h']⟩

def blockHom : congruent R κ →* Mat r ℂ_[l] where
  toFun γ := R.block κ γ
  map_one' := R.block_one κ
  map_mul' γ _ := γ.2.2 _

lemma exists_eq_one_add {γ : Mat g ℤ_[l]} (h : ∀ a b, ‖(γ - 1) a b‖ < 1) : ∃ S, γ = 1 + (l : ℤ_[l]) • S := by
  choose S hS using fun a b => (PadicInt.norm_lt_one_iff_dvd _).1 (h a b)
  exact ⟨of S, eq_add_of_sub_eq' (Matrix.ext hS)⟩

lemma eventually_mem_congruent {n : ℕ} (M : Monodromy l Ω n) (i : Fin (n + 1)) :
    ∀ᶠ j in M.filter, ∀ γ ∈ M.group j, (γ i).val ∈ congruent R κ := by
  filter_upwards [M.norm_sub_one, R.eventually_block_mul κ
    (s := fun j => {X | ∃ γ ∈ M.group j, (γ i).val = X})
    fun φ hφ => (M.commute φ hφ).mono fun j h _ ⟨γ, hγ, e⟩ => e ▸ h γ hγ i] with j h1 h2 γ hγ
  exact ⟨exists_eq_one_add (h1 γ hγ i), h2 _ ⟨γ, hγ, rfl⟩⟩

lemma exists_hom_congruent (hT : TateFacts) (hl : l ≠ 2) (hΩ : IsVarietyOver ∅ Ω) (τ : ℂ ≃+* ℂ) (i : ℕ) :
    ∃ U ∈ numberGalois, ∀ H : Subgroup (ℂ ≃+* ℂ), (∀ σ ∈ H, σ ∈ U) →
      ∃ t : H →* congruent R κ, ∀ σ : H, shift τ i (tate l Ω) σ = t σ := by
  obtain ⟨⟨U, hU, hmul⟩, hone, hnat⟩ := hT l g Ω ∅ hl hΩ
  have h1 : tate l Ω 1 = 1 :=
    tendsto_nhds_unique (tendsto_pure_nhds _ _) (hone.mono_left (pure_one_le_fixing _))
  have hnear : ∀ᶠ γ : Mat (g + g) ℤ_[l] in nhds 1, ∀ a b, ‖(γ - 1) a b‖ < 1 :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      (((continuous_sub_right 1).matrix_elem a b).norm.tendsto 1).eventually_lt_const (by simp)
  have : ∀ᶠ σ in numberGalois, σ ∈ U ∧ tate l Ω σ ∈ congruent R κ := by
    rw [← fixing_algebraicOver_empty]
    filter_upwards [hU, hone.eventually hnear, R.eventually_block_mul κ (s := fun σ => {tate l Ω σ})
      fun φ hφ => (hnat g Ω φ hΩ hφ).mono fun σ h => by rintro _ rfl; exact h] with σ hσ h h'
    exact ⟨hσ, exists_eq_one_add h, h' _ rfl⟩
  refine ⟨_, mem_map.1 (Eq.le (normalises_numberGalois (τ ^ i)) this), fun H hH =>
    ⟨⟨⟨fun σ => ⟨shift τ i (tate l Ω) σ, (hH _ σ.2).2⟩, by simp [shift, h1]⟩, fun σ σ' => ?_⟩, fun _ => rfl⟩⟩
  refine Subtype.ext ((congrArg (tate l Ω) ?_).trans ((hmul _ (hH _ σ.2).1).2 _ (hH _ σ'.2).1))
  simp [mul_assoc]

variable (l) in
lemma uniformContinuousConstSMul : UniformContinuousConstSMul ℤ_[l] (PadicAlgCl l) :=
  ⟨fun c => by
    simpa only [algebraMap_smul] using
      uniformContinuous_const_smul (X := PadicAlgCl l) (algebraMap ℤ_[l] ℚ_[l] c)⟩

variable [UniformContinuousConstSMul ℤ_[l] (PadicAlgCl l)]

lemma algebraMap_padicInt (c : ℤ_[l]) : algebraMap ℤ_[l] ℂ_[l] c = algebraMap ℚ_[l] ℂ_[l] c := rfl

variable (l) in
lemma normSMulClass : NormSMulClass ℤ_[l] ℂ_[l] :=
  ⟨fun c x => by rw [Algebra.smul_def, norm_mul, algebraMap_padicInt, norm_algebraMap']; rfl⟩

theorem isCongruence_blockHom (hl : l ≠ 2) (t : Γ →* congruent R κ) :
    IsCongruence l ((blockHom R κ).comp t) := by
  have := normSMulClass l
  refine isCongruence_of_linearMap hl (A := Mat (g + g) ℤ_[l])
    (mulRightLinearMap _ ℤ_[l] (R.incl.map κ) ∘ₗ mulLeftLinearMap _ ℤ_[l] (R.proj.map κ) ∘ₗ
      (Algebra.linearMap ℤ_[l] ℂ_[l]).mapMatrix) (R.block_one κ) fun γ => ?_
  obtain ⟨⟨S, e⟩, h⟩ := (t γ).2
  exact ⟨S, by rw [← e]; exact h⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Dense
