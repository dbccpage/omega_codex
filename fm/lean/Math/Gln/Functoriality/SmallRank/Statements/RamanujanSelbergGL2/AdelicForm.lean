import Mathlib
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped NumberField.AdeleRing Laplacian Classical

namespace RamanujanSelbergGL2

def unip {R : Type} [CommRing R] (x : R) : GL (Fin 2) R :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

def diag {R : Type} [CommRing R] (a d : Rˣ) : GL (Fin 2) R :=
  ⟨!![a, 0; 0, d], !![(a⁻¹ : Rˣ), 0; 0, (d⁻¹ : Rˣ)], by simp [one_fin_two], by simp [one_fin_two]⟩

def incl {R A : Type} [CommRing R] [CommRing A] (s : R →ₙ+* A) : GL (Fin 2) R →* GL (Fin 2) A :=
  Units.map
    { toFun := fun m => 1 + (m - 1).map s
      map_one' := by ext i j; simp
      map_mul' := fun m n => by
        have h : m * n - 1 = (m - 1) + (n - 1) + (m - 1) * (n - 1) := by noncomm_ring
        rw [h, Matrix.map_add _ (map_add s), Matrix.map_add _ (map_add s), Matrix.map_mul]
        noncomm_ring }

variable {F : Type} [Field F] [NumberField F]

def sFinite (F : Type) [Field F] [NumberField F] : 𝔸ᶠ[F] →ₙ+* 𝔸[F] :=
  NonUnitalRingHom.prod (0 : 𝔸ᶠ[F] →ₙ+* InfiniteAdeleRing F) (NonUnitalRingHom.id _)

def sFin (v : HeightOneSpectrum (𝓞 F)) : v.adicCompletion F →ₙ+* 𝔸[F] :=
  (sFinite F).comp
    { toFun := fun x => RestrictedProduct.single
        (fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletionIntegers F) v x
      map_zero' := RestrictedProduct.single_zero _ _
      map_add' := RestrictedProduct.single_add _ _
      map_mul' := fun x y => Subtype.ext
        (Pi.single_mul (α := fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletion F) v x y) }

def sInf (w : InfinitePlace F) : w.Completion →ₙ+* 𝔸[F] :=
  NonUnitalRingHom.prod (S := InfiniteAdeleRing F)
    { toFun := fun x => Pi.single (M := fun u : InfinitePlace F => u.Completion) w x
      map_zero' := Pi.single_zero w
      map_add' := Pi.single_add (f := fun u : InfinitePlace F => u.Completion) w
      map_mul' := Pi.single_mul (α := fun u : InfinitePlace F => u.Completion) w }
    (0 : w.Completion →ₙ+* 𝔸ᶠ[F])

def atFin (v : HeightOneSpectrum (𝓞 F)) := incl (sFin v)

def atReal {w : InfinitePlace F} (hw : w.IsReal) : GL (Fin 2) ℝ →* GL (Fin 2) 𝔸[F] :=
  incl ((sInf w).comp (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toNonUnitalRingHom)

def atComplex {w : InfinitePlace F} (hw : w.IsComplex) : GL (Fin 2) ℂ →* GL (Fin 2) 𝔸[F] :=
  incl ((sInf w).comp
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm.toNonUnitalRingHom)

theorem sFin_spec (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (sFin v x).1 = 0 ∧ (sFin v x).2 v = x ∧ ∀ u ≠ v, (sFin v x).2 u = 0 :=
  ⟨rfl, Pi.single_eq_same (M := fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletion F) v x,
    fun _ h => Pi.single_eq_of_ne (M := fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletion F) h x⟩

theorem sInf_spec (w : InfinitePlace F) (x : w.Completion) :
    (sInf w x).2 = 0 ∧ (sInf w x).1 w = x ∧ ∀ u ≠ w, (sInf w x).1 u = 0 :=
  ⟨rfl, Pi.single_eq_same (M := fun u : InfinitePlace F => u.Completion) w x,
    fun _ h => Pi.single_eq_of_ne (M := fun u : InfinitePlace F => u.Completion) h x⟩

structure IsCuspForm (φ : GL (Fin 2) 𝔸[F] → ℂ) : Prop where
  continuous : Continuous φ
  bounded : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C
  automorphic : ∀ (γ : GL (Fin 2) F) g, φ (GeneralLinearGroup.map (algebraMap F 𝔸[F]) γ * g) = φ g
  central : ∃ ω : 𝔸[F]ˣ →* Circle, ∀ z g, φ (diag z z * g) = ω z * φ g
  level : ∃ U : OpenSubgroup (GL (Fin 2) 𝔸ᶠ[F]), ∀ u ∈ U, ∀ g, φ (g * incl (sFinite F) u) = φ g
  cuspidal : ∀ (g : GL (Fin 2) 𝔸[F]) (f : 𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F → ℂ),
    (∀ x : 𝔸[F], f x = φ (unip x * g)) →
    letI := borel (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F)
    ∀ μ : Measure (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F),
      IsProbabilityMeasure μ → μ.IsAddLeftInvariant → ∫ x, f x ∂μ = 0

structure IsLocalDatum (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ)
    (B : Finset (v.adicCompletion F)) : Prop where
  unif : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1 : ℤ)
  mem : ∀ b ∈ B, b ∈ v.adicCompletionIntegers F
  rep : ∀ x ∈ v.adicCompletionIntegers F, ∃! b, b ∈ B ∧ Valued.v (x - b) < 1

def heckeU (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ)
    (B : Finset (v.adicCompletion F)) (φ : GL (Fin 2) 𝔸[F] → ℂ) (g : GL (Fin 2) 𝔸[F]) : ℂ :=
  ∑ b ∈ B, φ (g * atFin v (unip b * diag ϖ 1))

def heckeT (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ)
    (B : Finset (v.adicCompletion F)) (φ : GL (Fin 2) 𝔸[F] → ℂ) (g : GL (Fin 2) 𝔸[F]) : ℂ :=
  heckeU v ϖ B φ g + φ (g * atFin v (diag 1 ϖ))

def RamanujanFor (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ φ : GL (Fin 2) 𝔸[F] → ℂ, IsCuspForm φ → φ ≠ 0 →
  ∀ v ϖ B, IsLocalDatum v ϖ B →
    (∀ x ∈ v.adicCompletionIntegers F, ∀ g, φ (g * atFin v (unip x)) = φ g) →
    ∀ c : ℂ, (∀ g, heckeU v ϖ B φ g = c * φ g) → ‖c‖ ≤ √(Ideal.absNorm v.asIdeal)

def RamanujanUnramifiedFor (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ φ : GL (Fin 2) 𝔸[F] → ℂ, IsCuspForm φ → φ ≠ 0 →
  ∀ v ϖ B, IsLocalDatum v ϖ B →
    (∀ k : GL (Fin 2) (v.adicCompletionIntegers F), ∀ g,
      φ (g * atFin v (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g) →
    ∀ c : ℂ, (∀ g, heckeT v ϖ B φ g = c * φ g) → ‖c‖ ≤ 2 * √(Ideal.absNorm v.asIdeal)

def point {𝕜 : Type} [RCLike 𝕜] (x : 𝕜) (y : ℝ) : GL (Fin 2) 𝕜 :=
  let a : 𝕜ˣ := Units.mk0 ((Real.exp (Real.log y / 2) : ℝ) : 𝕜)
    (by exact_mod_cast (Real.exp_pos _).ne')
  unip x * diag a a⁻¹

theorem point_val {𝕜 : Type} [RCLike 𝕜] (x : 𝕜) {y : ℝ} (hy : 0 < y) :
    (point x y).val = !![((√y : ℝ) : 𝕜), x / (√y : ℝ); 0, 1 / (√y : ℝ)] := by
  have h : Real.exp (Real.log y / 2) = √y := by rw [Real.exp_half, Real.exp_log hy]
  rw [div_eq_mul_inv] at h
  simp [point, unip, diag, h, div_eq_mul_inv]

def IsEigenH2 (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ContDiffOn ℝ 2 f {z | 0 < z.im} ∧ ∀ z, 0 < z.im → -(z.im : ℂ) ^ 2 * (Δ f) z = c * f z

def IsEigenH3 (f : EuclideanSpace ℝ (Fin 3) → ℂ) (c : ℂ) : Prop :=
  ContDiffOn ℝ 2 f {p | 0 < p 2} ∧ ∀ p, 0 < p 2 →
    -(p 2 : ℂ) ^ 2 * (Δ f) p + p 2 * fderiv ℝ f p (EuclideanSpace.single 2 1) = c * f p

def SelbergRealFor (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ φ : GL (Fin 2) 𝔸[F] → ℂ, IsCuspForm φ → φ ≠ 0 →
  ∀ (w : InfinitePlace F) (hw : w.IsReal),
    (∀ k : GL (Fin 2) ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ →
      ∀ g, φ (g * atReal hw k) = φ g) →
    ∀ c : ℂ, (∀ g, IsEigenH2 (fun z => φ (g * atReal hw (point z.re z.im))) c) →
      c.im = 0 ∧ 1 / 4 ≤ c.re

def SelbergComplexFor (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ φ : GL (Fin 2) 𝔸[F] → ℂ, IsCuspForm φ → φ ≠ 0 →
  ∀ (w : InfinitePlace F) (hw : w.IsComplex),
    (∀ k : GL (Fin 2) ℂ, k.val ∈ specialUnitaryGroup (Fin 2) ℂ →
      ∀ g, φ (g * atComplex hw k) = φ g) →
    ∀ c : ℂ, (∀ g, IsEigenH3 (fun p => φ (g * atComplex hw (point ⟨p 0, p 1⟩ (p 2)))) c) →
      c.im = 0 ∧ 1 ≤ c.re

def Ramanujan : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F → RamanujanFor F

def RamanujanUnramified : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F → RamanujanUnramifiedFor F

def Selberg : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F →
    SelbergRealFor F ∧ SelbergComplexFor F

end RamanujanSelbergGL2
