import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ProductsAndHeckeTranslates
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Products.ThetaJets
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.TaylorSums
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.ConjugatesAndProducts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Matrix ProP.Family ProP.Family.Varieties ProP.Count

namespace Products
variable {a b : ℕ}

section matrices
variable {R : Type} [CommRing R] (γ : Mat (a + a) R) (δ : Mat (b + b) R)

theorem transpose_prodMatrix : (prodMatrix γ δ)ᵀ = prodMatrix γᵀ δᵀ := by
  simp [prodMatrix, fromBlocks_transpose]

theorem smul_prodMatrix (c : R) : c • prodMatrix γ δ = prodMatrix (c • γ) (c • δ) := by
  change reindex _ _ (c • fromBlocks γ 0 0 δ) = _
  simp [prodMatrix, fromBlocks_smul]

variable {γ δ}

theorem inv_prodMatrix (hγ : IsUnit γ) (hδ : IsUnit δ) : (prodMatrix γ δ)⁻¹ = prodMatrix γ⁻¹ δ⁻¹ := by
  rw [isUnit_iff_isUnit_det] at hγ hδ
  exact inv_eq_left_inv (by rw [prodMatrix_mul, nonsing_inv_mul _ hγ, nonsing_inv_mul _ hδ, prodMatrix_one])

theorem hasMultiplier_prodMatrix {χ : R} (hγ : HasMultiplier γ χ) (hδ : HasMultiplier δ χ) :
    HasMultiplier (prodMatrix γ δ) χ := by
  rw [HasMultiplier, riemannForm_prod, transpose_prodMatrix, prodMatrix_mul, prodMatrix_mul, hγ, hδ,
    smul_prodMatrix]

end matrices

variable {ι : ℂ ≃+* ℂ_[2]} {ε : ℝ} {A A' : Mat a ℂ} {B B' : Mat b ℂ}

theorem prod_add_smul (t : ℂ) : prod A B + t • prod A' B' = prod (A + t • A') (B + t • B') := by
  change reindex _ _ (fromBlocks A 0 0 B + t • fromBlocks A' 0 0 B') = _
  simp [prod, fromBlocks_smul, fromBlocks_add]

theorem hasMultiplier_deRham (x : Transport ι ε A A') : HasMultiplier x.deRham 1 :=
  x.symplectic.trans (one_smul _ _).symm

theorem sumsTo_thetaJet (hA : IsPeriodMatrix A) (x : Transport ι ε A A') {N : ℕ} (hN : Odd N) (m β d) :
    Hecke.SumsTo ι (fun t => (thetaJet (A + t • x.step) 1 N m β).coeff d)
      (x.scalar * (thetaJet A' x.deRham N (x.label N *ᵥ m) β).coeff d) :=
  ⟨(Comparison.hasFPowerSeriesAt_thetaJet hA _ N m β d).analyticAt, x.jets N hN m β d⟩

def prodTransport (hε : 0 ≤ ε) (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (x : Transport ι ε A A')
    (y : Transport ι ε B B') : Transport ι ε (prod A B) (prod A' B') where
  step := prod x.step y.step
  deRham := prodMatrix x.deRham y.deRham
  label N := prodMatrix (x.label N) (y.label N)
  scalar := x.scalar * y.scalar
  isPeriodMatrix := isPeriodMatrix_prod x.isPeriodMatrix y.isPeriodMatrix
  isSymm := (x.isSymm.fromBlocks (by simp) y.isSymm).submatrix _
  small i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [prod, hε, x.small, y.small]
  symplectic := Eq.trans (hasMultiplier_prodMatrix (hasMultiplier_deRham x) (hasMultiplier_deRham y)) (one_smul _ _)
  jets N hN m β d := by
    obtain ⟨d₁, d₂, H⟩ := exists_coeff_thetaJet_prod d
    rw [H _ _ _ _ _ _ _ (Comparison.hasTaylor_thetaGerm x.isPeriodMatrix _ _ _).1
      (Comparison.hasTaylor_thetaGerm y.isPeriodMatrix _ _ _).1, prodMatrix_mulVec_inl, prodMatrix_mulVec_inr,
      mul_mul_mul_comm]
    refine HasSum.congr_fun ((sumsTo_thetaJet hA x hN _ _ d₁).mul (sumsTo_thetaJet hB y hN _ _ d₂)).2 fun j =>
      congrArg (fun c : ℂ => ι (c / _)) (Filter.EventuallyEq.iteratedDeriv_eq j ?_)
    refine (eventually_analyticAt_thetaGerm hA x.step N (m ∘ prodIndex a b ∘ .inl) (β ∘ prodIndex a b ∘ .inl)).mp
      ((eventually_analyticAt_thetaGerm hB y.step N (m ∘ prodIndex a b ∘ .inr) (β ∘ prodIndex a b ∘ .inr)).mono
        fun t kB kA => ?_)
    simpa only [prod_add_smul, prodMatrix_one] using H _ _ 1 1 N m β kA kB

variable {F : Mat (a + a) ℂ} {F' : Mat (b + b) ℂ}

theorem isUnit_frame (h : IsDeRhamFrame A F) : IsUnit F :=
  HasMultiplier.isUnit h.legendre (inv_ne_zero Complex.two_pi_I_ne_zero).isUnit

theorem firstKind_prodMatrix (i s) : firstKind (prodMatrix F F') (finSumFinEquiv i) (prodIndex a b s) =
    fromBlocks (firstKind F) 0 0 (firstKind F') i s := by
  cases i <;> cases s <;>
    simp [firstKind, ← prodIndex_inl_castAdd, ← prodIndex_inr_castAdd, prodMatrix_apply]

theorem isDeRhamFrame_prod (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (h : IsDeRhamFrame A F)
    (h' : IsDeRhamFrame B F') : IsDeRhamFrame (prod A B) (prodMatrix F F') where
  legendre := hasMultiplier_prodMatrix h.legendre h'.legendre
  filtration := by
    obtain ⟨M, unit, e⟩ := h.filtration
    obtain ⟨M', unit', e'⟩ := h'.filtration
    refine ⟨prod M M', (isUnit_submatrix_equiv _ _).2 (isUnit_fromBlocks_zero₁₂.2 ⟨unit, unit'⟩), ?_⟩
    ext i s
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨s, rfl⟩ := (prodIndex a b).surjective s
    rw [firstKind_prodMatrix, e, e', mul_apply, ← finSumFinEquiv.sum_comp]
    simp only [periods_prod]
    cases i <;> cases s <;> simp [prod, mul_apply]
  algebraic S hS β β' d := by
    obtain ⟨kA, kB⟩ := (isVarietyOver_prod_iff hA hB).1 hS
    obtain ⟨d₁, d₂, H⟩ := exists_coeff_thetaJet_prod d
    have unit {n} {M : Mat n ℂ} (k : IsUnit M) : IsUnit ((2 * Real.pi * Complex.I : ℂ) • M) :=
      k.smul (Units.mk0 _ Complex.two_pi_I_ne_zero)
    rw [smul_prodMatrix, inv_prodMatrix (unit (isUnit_frame h)) (unit (isUnit_frame h')),
      H _ _ _ _ _ _ _ (Comparison.hasTaylor_thetaGerm hA _ _ _).1 (Comparison.hasTaylor_thetaGerm hB _ _ _).1,
      null_prod hA hB, mul_div_mul_comm]
    exact IsAlgebraic.mul (h.algebraic S kA _ _ d₁) (h'.algebraic S kB _ _ d₂)

end Products

theorem productFacts (ι : ℂ ≃+* ℂ_[2]) : ProductFacts ι where
  transport hε hA hB x y := ⟨Products.prodTransport hε.le hA hB x y, rfl, fun _ => rfl⟩
  frame := Products.isDeRhamFrame_prod
  good hA hB kA kB := kA.prod kB hA hB

end MainClauses.AnabelianReciprocity.ProP.Two.Count
