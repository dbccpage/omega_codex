import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Defs

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial
noncomputable section

variable (CC : Type) [NontriviallyNormedField CC] (μ0 : ℝ) (r : ℕ)

def GradedOrGrowthStatement : Prop := ∀ y : Point CC μ0 r, 0 ≤ μ0 ∧
  (∀ x lam, μ0 ≤ lam → ∃ W : Submodule y.Ψ (Fin r → y.Ψ), (W : Set (Fin r → y.Ψ)) = y.GrowthSpace₂ x lam) ∧
  (∀ x x' lam lam', 0 ≤ lam → lam ≤ lam' → ‖x - x'‖ ≤ lam' → y.GrowthSpace₂ x lam ⊆ y.GrowthSpace₂ x' lam') ∧
  (∀ x lam, ∀ w ∈ y.GrowthSpace₂ x lam, y.na w ∈ y.GrowthSpace₂ x lam) ∧
  ∀ x x' lam, 0 ≤ lam → lam < ‖x - x'‖ → ∀ w ∈ y.GrowthSpace₂ x lam, w ∈ y.GrowthSpace₂ x' lam → w = 0

def ActionOnCurveDatum : Prop := ∀ y : Point CC μ0 r,
  (∀ (Γ Γ' : Finset CC) μ μ', 0 < μ → μ ≤ μ' → (∀ x ∈ Γ, ∃ x' ∈ Γ', ‖x - x'‖ ≤ μ') → y.Acts Γ μ → y.Acts Γ' μ') ∧
  ∀ (Γ : Finset CC) lam lam', μ0 ≤ lam → lam < lam' →
    (∀ w, w ∈ Submodule.span y.Ψ (⋃ x ∈ Γ, y.GrowthSpace₂ x lam)) → y.Acts Γ lam'

def LinkStatement : Prop := ∀ (y y' : Point CC μ0 r) (R : Type) [CommRing R] (ι : R →+* y.Ψ) (φ : R →+* y'.Ψ)
    (al : CC →+* R) (D : R → R) (A : Matrix (Fin r) (Fin r) R) (B : Matrix (Fin r) (Fin r) y.Ψ)
    (B' : Matrix (Fin r) (Fin r) y'.Ψ), (∀ f, ‖φ f‖ ≤ ‖ι f‖) → (∀ c, ι (al c) = algebraMap CC y.Ψ c) →
    (∀ c, φ (al c) = algebraMap CC y'.Ψ c) → (∀ f, ι (D f) = y.D (ι f)) → (∀ f, φ (D f) = y'.D (φ f)) →
    y.Gauge B (A.map ι) → y'.Gauge B' (A.map φ) →
    (∀ Γ μ, 0 < μ → μ0 ≤ μ → y.Acts Γ μ → y'.Acts Γ μ) ∧
    ∀ x lam (w : Fin r → R), B.mulVec (fun i => ι (w i)) ∈ y.GrowthSpace₂ x lam → B'.mulVec (fun i => φ (w i)) ∈ y'.GrowthSpace₂ x lam

def WeightZeroOneDecomposition : Prop := ∀ (y : Point CC μ0 r) (Γ : Finset CC) (μ : ℝ), 0 < μ → μ0 ≤ μ → IsSeparatedPointSet Γ μ → y.Acts Γ μ →
    ∃ e : CC → Module.End y.Ψ (Fin r → y.Ψ), (∀ w, ∑ x ∈ Γ, e x w = w) ∧ ∀ x ∈ Γ,
      (∀ w, e x w ∈ y.GrowthSpace₂ x μ) ∧ (∀ w ∈ y.GrowthSpace₂ x μ, e x w = w) ∧ (∀ w, e x (y.na w) = y.na (e x w)) ∧
      (∀ x' lam, μ ≤ lam → lam < ‖x - x'‖ → ∀ w ∈ y.GrowthSpace₂ x' lam, e x w = 0) ∧
      ∀ Y : Submodule CC (Fin r → y.Ψ), IsClosed (Y : Set (Fin r → y.Ψ)) → (∀ w ∈ Y, y.na w ∈ Y) →
        ∀ w ∈ Y, e x w ∈ Y

def PolynomialExistsApproxUnique : Prop := ∀ (y : Point CC μ0 r) (x l : CC) (lam : ℝ), μ0 ≤ lam → lam < ‖l‖ →
    (∃ P, y.IsGrowthSpaceCharPoly x lam l P) ∧
    (∀ P, y.IsGrowthSpaceCharPoly x lam l P → P.Monic ∧ P.natDegree ≤ r ∧ (∀ k, ‖P.coeff k‖ ≤ 1) ∧
      (P.natDegree = 0 ↔ y.GrowthSpace₂ x lam = {0})) ∧
    ∀ P P', y.IsGrowthSpaceCharPoly x lam l P → y.IsGrowthSpaceCharPoly x lam l P' →
      P.natDegree = P'.natDegree ∧ ∀ k, ‖P.coeff k - P'.coeff k‖ ≤ μ0 / ‖l‖

def EdgePolynomialExists : Prop := ∀ (y : Point CC μ0 r) (E : Edge y) (Γ : Finset CC) (x l : CC) (lam : ℝ), 0 < lam → μ0 ≤ lam →
    lam < ‖l‖ → IsSeparatedPointSet Γ lam → x ∈ Γ → y.Acts Γ lam →
    ∃ P : Polynomial (T1 E.K), P.Monic ∧ (∀ k, ‖E.ι (P.coeff k)‖ ≤ 1) ∧ y.IsGrowthSpaceCharPoly x lam l (P.map E.ι) ∧
      ∀ (y' : Point CC μ0 r) (t : Tgt E y'), y'.IsGrowthSpaceCharPoly x lam l (P.map t.φ)

def ExtensionStatement : Prop := ∀ (y y' : Point CC μ0 r) (t : Ext y y') (Γ : Finset CC) (lam : ℝ), 0 < lam → μ0 ≤ lam →
    (y.Acts Γ lam ↔ y'.Acts Γ lam) ∧
    ∀ x l : CC, IsSeparatedPointSet Γ lam → x ∈ Γ → y.Acts Γ lam → ∀ P, y.IsGrowthSpaceCharPoly x lam l P → y'.IsGrowthSpaceCharPoly x lam l (P.map t.j)

def SymAuxiliaryStatement : Prop := ∀ (y : Point CC μ0 r) (σ : CC ≃+* CC) (v : CC) (g : Sym y σ v), (∀ c, ‖σ c‖ = ‖c‖) →
    ‖v - 1‖ < 1 →
    (∀ x lam, (∀ w ∈ y.GrowthSpace₂ x lam, g.J.mulVec (fun i => g.τ (w i)) ∈ y.GrowthSpace₂ (σ x / v) lam) ∧
      (y.GrowthSpace₂ (σ x / v) lam = {0} → y.GrowthSpace₂ x lam = {0})) ∧
    ∀ (x l : CC) (lam e : ℝ) (P : Polynomial y.Ψ), μ0 ≤ lam → lam < ‖l‖ → μ0 / ‖l‖ ≤ e → ‖v - 1‖ ≤ e →
      ‖σ x / v - x‖ ≤ lam → y.IsGrowthSpaceCharPoly x lam l P → ∀ k, k ≤ P.natDegree →
      ‖σ l ^ k • g.τ (P.coeff (P.natDegree - k)) - ∑ j ∈ Finset.range (k + 1),
        ((((P.natDegree - j).choose (k - j) : ℕ) : CC) * (σ x / v - x) ^ (k - j) * l ^ j) •
          P.coeff (P.natDegree - j)‖ ≤ e * ‖l‖ ^ k

def SplittingProperty : Prop := ∀ (y : Point CC μ0 r) (x l : CC) (lam ε q : ℝ) (P : Polynomial y.Ψ) (P0 : Polynomial CC),
    μ0 ≤ lam → lam < ‖l‖ → μ0 / ‖l‖ ≤ ε → 0 < q → q < 1 → ε < q ^ r → y.IsGrowthSpaceCharPoly x lam l P → P0.Monic →
    (∀ k, ‖P0.coeff k‖ ≤ 1) → P.natDegree = P0.natDegree →
    (∀ k, ‖P.coeff k - algebraMap CC y.Ψ (P0.coeff k)‖ ≤ ε) →
    ∀ w ∈ y.GrowthSpace₂ x lam, w ∈ Submodule.span y.Ψ (⋃ α ∈ {α | P0.IsRoot α}, y.GrowthSpace₂ (x + l * α) (q * ‖l‖))

variable {CC μ0 r}
def Fam.Stage {m : ℕ} (S : Fam CC μ0 r m) (Γ : Finset CC) (lam : ℝ) (a : Fin m → ℕ) (n' : ℕ) : Prop :=
  ∀ z : Ix m, (∀ i, (a i : ℕ∞) ≤ z.a i) → n' ≤ z.n → (S.pt z).Acts Γ lam
variable (CC μ0 r)

def TransferStatement : Prop := ∀ (m : ℕ) (S : Fam CC μ0 r m) (Γ : Finset CC) (lam : ℝ), 0 < lam → μ0 ≤ lam →
    (∀ z z' : Ix m, z'.n = z.n → (∀ i, z.a i ≤ z'.a i) → (S.pt z).Acts Γ lam → (S.pt z').Acts Γ lam) ∧
    ∀ a n', IsSeparatedPointSet Γ lam → S.Stage Γ lam a n' → ∀ x ∈ Γ, ∀ z z' : Ix m, (∀ i, (a i : ℕ∞) ≤ z.a i) → n' ≤ z.n →
      (∀ i, (a i : ℕ∞) ≤ z'.a i) → n' ≤ z'.n → ((S.pt z).GrowthSpace₂ x lam = {0} ↔ (S.pt z').GrowthSpace₂ x lam = {0})

def PolynomialAlmostConstant : Prop := ∀ (m : ℕ) (S : Fam CC μ0 r m), S.AlmostInvariantAlmostConstant₂ → ∀ H, S.Op H → ∀ e : ℝ, 0 < e → e < 1 →
    (∀ σ ∈ H, ‖S.v σ - 1‖ ≤ e) → ∃ ε : ℝ, ε < 1 ∧
    ∀ (Γ : Finset CC) (x l : CC) (lam : ℝ) (a : Fin m → ℕ) (n' : ℕ), 0 < lam → μ0 ≤ lam → lam < ‖l‖ →
      μ0 / ‖l‖ ≤ e → IsSeparatedPointSet Γ lam → x ∈ Γ → (∀ σ ∈ H, ‖S.ac σ x / S.v σ - x‖ ≤ lam) → S.Stage Γ lam a n' →
      ∃ (P0 : Polynomial CC) (a' : Fin m → ℕ) (n'' : ℕ), P0.Monic ∧ (∀ k, ‖P0.coeff k‖ ≤ 1) ∧
        ∀ z : Ix m, (∀ i, (a' i : ℕ∞) ≤ z.a i) → n'' ≤ z.n → ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P →
          P.natDegree = P0.natDegree ∧ ∀ k, ‖P.coeff k - algebraMap CC _ (P0.coeff k)‖ ≤ ε

end
end AbsoluteGrothendieck.DifferentialModuleFamily
