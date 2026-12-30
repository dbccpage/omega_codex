import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelCocycleComparison
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass

def labelledShuffle {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (L : X.Z → GL (Fin N) K) (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') : ℂ :=
  z'.sum fun c' v' => z.sum fun c v => ∑ A ∈ Finset.powersetCard X.q (Finset.range (X.q + X.q')),
    (-1) ^ ((Finset.range (X.q + X.q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card *
    ArtinSoluble.Z.K.gauss (fun i => X.form
      (X.vx (fun j => ptγ X (L (c'.2 j, (QuotientGroup.mk c'.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)))) (A.filter (· < (o i).val)).card)
      (X.vx (fun j => ptγ X (L (c.2 j, (QuotientGroup.mk c.1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)))) ((o i).val - (A.filter (· < (o i).val)).card)))
      (X.frac P φ c'.1 c.1 v' v)

def ThetaCocycleLabelComparison : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X₀ : Setup K N)
  (o₀ : X₀.ι ≃ Fin (X₀.q + X₀.q' + 1)) (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E),
  ∃ ε : ℤˣ, ∀ (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1)), Fix X X₀ → HEq o o₀ →
  ∀ (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) eq
    (L : X.Z → GL (Fin N) K) P (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ), Match X e Φ 𝒱 k X.U eq → X.Std →
    IsLabelling₂ X L → X.IsPol P → X.IsTest φ → (∀ x, x.det = 0 → φ x = 0) → ∀ (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q'),
      kernelShuffleProductValue X eq (ArtinSoluble.L.Op.theta e Φ 𝒱 k φ) (chainLabels X L z') (chainLabels X L z) = ((ε : ℤ) : ℂ) * labelledShuffle X o P φ L z' z

def CompHom : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (o : X.ι ≃ Fin (X.q + X.q' + 1)) (L : X.Z → GL (Fin N) K) P (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ),
    X.Std → IsLabelling₂ X L → X.IsPol P → X.IsTest φ → (∀ x, x.det = 0 → φ x = 0) →
    ∀ (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q'), X.Cycle true z' → X.Cycle false z →
      labelledShuffle X o P φ L z' z = X.shuffleCocycle o P φ z' z

theorem comp_of_split (h1 : ThetaCocycleLabelComparison) (h2 : CompHom) : ArtinGalois.FundamentalChainEigenclass.Comp := by
  unfold ArtinGalois.FundamentalChainEigenclass.Comp
  intro K _ _ N X₀ o₀ E _ _ e Φ
  obtain ⟨ε, hε⟩ := h1 K N X₀ o₀ E e Φ
  refine ⟨ε, ?_⟩
  intro X o hF ho 𝒱 k eq L P φ hM hS hL hP hT h0 z' z hz' hz
  rw [hε X o hF ho 𝒱 k eq L P φ hM hS hL hP hT h0 z' z, h2 K N X o L P φ hS hL hP hT h0 z' z hz' hz]

end ArtinGaloisProofs.LabelCocycleComparison
