import Mathlib
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped ContDiff Classical
noncomputable section
namespace GT
section matrices
variable {A B : Type} [CommRing A] [CommRing B]
def n (x : A) : GL (Fin 2) A :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
def diag (a d : Aˣ) : GL (Fin 2) A :=
  ⟨!![a, 0; 0, d], !![↑a⁻¹, 0; 0, ↑d⁻¹], by simp [one_fin_two], by simp [one_fin_two]⟩
def emb (ι : A →ₙ+* B) : GL (Fin 2) A →* GL (Fin 2) B := Units.map
  { toFun := fun g : Matrix (Fin 2) (Fin 2) A => (1 + (g - 1).map ι : Matrix (Fin 2) (Fin 2) B)
    map_one' := by simp
    map_mul' := fun g h => by
      have : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
      rw [this, Matrix.map_add _ (map_add ι), Matrix.map_add _ (map_add ι), Matrix.map_mul]; noncomm_ring }
end matrices

variable (F : Type) [Field F] [NumberField F]
abbrev Ad := AdeleRing (𝓞 F) F
abbrev G := GL (Fin 2) (Ad F)
instance : MeasurableSpace (Ad F) := borel _
variable {F}

structure IsCusp (φ : G F → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ (γ : GL (Fin 2) F) g, φ (GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = φ g
  cen : ∀ z : (Ad F)ˣ, ∃ c : ℂ, ∀ g, φ (diag z z * g) = c * φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : ∀ (μ : Measure (Ad F)) [μ.IsAddHaarMeasure] (D : Set (Ad F)),
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D μ → ∀ g, ∫ x in D, φ (n x * g) ∂μ = 0
  ne : φ ≠ 0

section finite
variable (v : HeightOneSpectrum (𝓞 F))
def jFin : GL (Fin 2) (v.adicCompletion F) →* G F := emb
  { toFun := fun x => (0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v x)
    map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
    map_add' := fun x y => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
    map_mul' := fun x y => Prod.ext (mul_zero _).symm (by
      refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]) }
def heckeU (ϖ : (v.adicCompletion F)ˣ) (φ : G F → ℂ) (g : G F) : ℂ :=
  ∑ᶠ b : 𝓞 F ⧸ v.asIdeal, φ (g * jFin v (n (algebraMap (𝓞 F) _ b.out) * diag ϖ 1))
def heckeT (ϖ : (v.adicCompletion F)ˣ) (φ : G F → ℂ) (g : G F) : ℂ :=
  heckeU v ϖ φ g + φ (g * jFin v (diag 1 ϖ))
end finite

section infinite
variable {𝕜 : Type} [RCLike 𝕜]
def jInf (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) : GL (Fin 2) 𝕜 →* G F := emb
  { toFun := fun x => (Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm x), 0)
    map_zero' := Prod.ext (by simp; rfl) rfl
    map_add' := fun x y => Prod.ext (by rw [map_add]; exact Pi.single_add ..) (add_zero _).symm
    map_mul' := fun x y => Prod.ext (by rw [map_mul]; exact Pi.single_mul ..) (mul_zero _).symm }
def ex (X : Matrix (Fin 2) (Fin 2) 𝕜) (t : ℝ) : GL (Fin 2) 𝕜 := (Matrix.isUnit_exp ((t : 𝕜) • X)).unit
variable {H : Type} [Group H] (j : GL (Fin 2) 𝕜 →* H)
def SmoothAt (φ : H → ℂ) : Prop := ∀ g, ∃ Φ : (Fin 2 → Fin 2 → 𝕜) → ℂ,
  ContDiffOn ℝ ∞ Φ {x | (Matrix.of x).det ≠ 0} ∧ ∀ h, φ (g * j h) = Φ h.val
def lie (X : Matrix (Fin 2) (Fin 2) 𝕜) (φ : H → ℂ) (g : H) : ℂ :=
  deriv (fun t : ℝ => φ (g * j (ex X t))) 0
def casimir {H : Type} (d : Matrix (Fin 2) (Fin 2) 𝕜 → (H → ℂ) → H → ℂ) (φ : H → ℂ) (g : H) : ℂ :=
  -(d !![1, 0; 0, -1] (d !![1, 0; 0, -1] φ) g / 4 +
    (d !![0, 1; 0, 0] (d !![0, 0; 1, 0] φ) g + d !![0, 0; 1, 0] (d !![0, 1; 0, 0] φ) g) / 2)
end infinite
def lieHol {H : Type} [Group H] (j : GL (Fin 2) ℂ →* H) (X : Matrix (Fin 2) (Fin 2) ℂ) (φ : H → ℂ) (g : H) : ℂ :=
  (lie j X φ g - I * lie j (I • X) φ g) / 2

variable (F)
def Ramanujan : Prop := ∀ (φ : G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (a : ℂ),
  IsCusp φ → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
  (∀ (k : GL (Fin 2) (v.adicCompletionIntegers F)) g,
    φ (g * jFin v (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g) →
  (∀ g, heckeT v ϖ φ g = a * φ g) → ‖a‖ ≤ 2 * √(Ideal.absNorm v.asIdeal)
def RamanujanAll : Prop := ∀ (φ : G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (a : ℂ),
  IsCusp φ → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → IsOpen {k | ∀ g, φ (g * jFin v k) = φ g} →
  (∀ (x : v.adicCompletionIntegers F) g, φ (g * jFin v (n x.val)) = φ g) →
  (∀ g, heckeU v ϖ φ g = a * φ g) → ‖a‖ ≤ √(Ideal.absNorm v.asIdeal)
def SelbergReal : Prop := ∀ (φ : G F → ℂ) (w : InfinitePlace F) (hw : w.IsReal) (m : ℤ) (lam : ℂ),
  let j := jInf w (ringEquivRealOfIsReal hw)
  IsCusp φ → SmoothAt j φ → (∀ (θ : ℝ) g, φ (g * j (ex !![0, 1; -1, 0] θ)) = exp (m * θ * I) * φ g) →
  (∀ g, casimir (lie j) φ g = lam * φ g) →
  (∃ x : ℝ, 1 / 4 ≤ x ∧ lam = x) ∨ ∃ k : ℤ, 2 ≤ k ∧ k ≤ |m| ∧ Even (m - k) ∧ lam = k / 2 * (1 - k / 2)
def SelbergComplex : Prop := ∀ (φ : G F → ℂ) (w : InfinitePlace F) (hw : w.IsComplex) (lam : ℂ),
  let j := jInf w (ringEquivComplexOfIsComplex hw)
  IsCusp φ → SmoothAt j φ → (∀ g, casimir (lieHol j) φ g = lam * φ g) →
  ∃ (k : ℤ) (t : ℝ), lam = 1 / 4 - ((k / 2 + t * I) / 2) ^ 2 ∧ (∀ g, φ (g * j (-1)) = (-1) ^ k * φ g) ∧
    ((∀ κ : GL (Fin 2) ℂ, κ.val ∈ specialUnitaryGroup (Fin 2) ℂ → ∀ g, φ (g * j κ) = φ g) → k = 0)

def Main : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F →
  Ramanujan F ∧ RamanujanAll F ∧ SelbergReal F ∧ SelbergComplex F
end GT
