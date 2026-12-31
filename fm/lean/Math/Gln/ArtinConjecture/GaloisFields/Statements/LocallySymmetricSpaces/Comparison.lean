import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGalois.GaussianShuffleComparison
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass
def jι {K : Type} [Field K] {N : ℕ} (Φ' : Finset (K →+* ℂ)) {E : Type} (e : E ≃ (K →+* ℂ)) (Φ : Finset E)
    (h : ∀ σ, e σ ∈ Φ' ↔ σ ∈ Φ) : (Φ' × Fin N × Fin N) ≃ (Φ × Fin N × Fin N) :=
  Equiv.prodCongr (Equiv.subtypeEquiv e.symm fun a => by rw [← h (e.symm a), Equiv.apply_symm_apply]) (Equiv.refl _)
def labelledShuffle {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (L : X.Z → GL (Fin N) K) (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') : ℂ :=
  z'.sum fun c' v' => z.sum fun c v => ∑ A ∈ Finset.powersetCard X.q (Finset.range (X.q + X.q')),
    (-1) ^ ((Finset.range (X.q + X.q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card *
    ArtinSoluble.Z.K.gauss (fun i => X.form
      (X.vx (fun j => ptγ X (L (c'.2 j, (QuotientGroup.mk c'.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)))) (A.filter (· < (o i).val)).card)
      (X.vx (fun j => ptγ X (L (c.2 j, (QuotientGroup.mk c.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)))) ((o i).val - (A.filter (· < (o i).val)).card)))
      (X.frac P φ c'.1 c.1 v' v)

def CompHom : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (o : X.ι ≃ Fin (X.q + X.q' + 1)) (L : X.Z → GL (Fin N) K) P (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ),
    X.Std → IsLabelling₂ X L → X.IsPol P → X.IsTest φ → (∀ x, x.det = 0 → φ x = 0) →
    ∀ (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q'), X.Cycle true z' → X.Cycle false z →
      labelledShuffle X o P φ L z' z = X.shuffleCocycle o P φ z' z

def GaussConv : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) eq P
  (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ) (hM : Match X e Φ 𝒱 k X.U eq), X.Std → X.IsPol P → X.IsTest φ →
  (∀ x, x.det = 0 → φ x = 0) → ∀ (γ' γ : X.ι → GL (Fin N) K) (a a' : FiniteAdelicGeneralLinear₂ K N) (i j : E → 𝒱.d),
    let H : X.ι → Matrix X.ι X.ι ℂ := fun r => X.form (ptγ X (γ' r)) (ptγ X (γ r))
    let α : ArtinSoluble.Z.K.Frac X.ι := fun l u => ArtinSoluble.L.Op.symbol e Φ 𝒱 k (fun g => φ (a⁻¹ * iK K N g * a').val) i j
        (fun r => l ((jι X.Φ e Φ hM.2.1).symm r)) (fun r => u ((jι X.Φ e Φ hM.2.1).symm r))
    (∀ t : X.ι → ℝ, (∀ r, 0 < t r) → Summable fun l : X.ι → ℂ => α l ((∑ r, (t r : ℂ) • H r) *ᵥ star l) *
      Complex.exp (-ArtinSoluble.Z.K.herm (∑ r, (t r : ℂ) • H r) l l) * (Matrix.of fun r => H r *ᵥ star l).det) ∧
    IntegrableOn (ArtinSoluble.Z.K.gaussAt H α) {t : X.ι → ℝ | ∀ r, 0 < t r}

def RepMatch : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) eq P
  (hM : Match X e Φ 𝒱 k X.U eq), X.Std → X.IsPol P →
  ∀ (U : X.Φ → Matrix (Fin N) (Fin N) ℂ) (g : GL (Fin N) K) (s t : X.δ),
    (∏ σ, P σ (if h : σ ∈ X.Φ then U ⟨σ, h⟩ else g.val.map σ) (s σ) (t σ)) =
    𝒱.tens (fun τ => if h : τ ∈ Φ then (U ⟨e τ, (hM.2.1 τ).mpr h⟩).det ^ (k τ + 𝒱.shift - N).toNat •
        𝒱.ρ (U ⟨e τ, (hM.2.1 τ).mpr h⟩)
      else e τ g.val.det ^ (-k τ) • 𝒱.rep (g⁻¹.map (e τ))) (eq t) (eq s)
def ComparisonOfGaussConvergence : Prop := RepMatch → GaussConv → CompHom → ArtinGalois.FundamentalChainEigenclass.Comp
end ArtinGalois.GaussianShuffleComparison
