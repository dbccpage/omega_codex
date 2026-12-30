import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShuffleComparison.SymmetricFraction
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelCocycleComparison
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass

def FracMatch : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) eq P
  (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ) (hM : Match X e Φ 𝒱 k X.U eq), X.Std → X.IsPol P →
  (∀ x, x.det = 0 → φ x = 0) → ∀ (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (l u : X.ι → ℂ),
    (∑ i, ∑ j, v (eq.symm i) * ArtinSoluble.L.Op.symbol e Φ 𝒱 k (fun g => φ (a⁻¹ * iK K N g * a').val) i j
        (fun r => l ((jι X.Φ e Φ hM.2.1).symm r)) (fun r => u ((jι X.Φ e Φ hM.2.1).symm r)) * v' (eq.symm j)) =
    X.frac P φ a a' v' v l u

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


theorem gaussAt_bilin {J : Type} [Fintype J] [DecidableEq J] {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (H : J → Matrix J J ℂ) (α : ι₁ → ι₂ → ArtinSoluble.Z.K.Frac J) (c : ι₁ → ℂ) (d : ι₂ → ℂ) (t : J → ℝ)
    (hs : ∀ i j, Summable fun l : J → ℂ => α i j l ((∑ r, (t r : ℂ) • H r) *ᵥ star l) *
      Complex.exp (-ArtinSoluble.Z.K.herm (∑ r, (t r : ℂ) • H r) l l) * (Matrix.of fun r => H r *ᵥ star l).det) :
    ArtinSoluble.Z.K.gaussAt H (fun l u => ∑ i, ∑ j, c i * α i j l u * d j) t = ∑ i, ∑ j, c i * ArtinSoluble.Z.K.gaussAt H (α i j) t * d j := by
  unfold ArtinSoluble.Z.K.gaussAt
  calc _ = ∑' l : J → ℂ, ∑ i, ∑ j, c i * (α i j l ((∑ r, (t r : ℂ) • H r) *ᵥ star l) *
        Complex.exp (-ArtinSoluble.Z.K.herm (∑ r, (t r : ℂ) • H r) l l) * (Matrix.of fun r => H r *ᵥ star l).det) * d j := by
        refine tsum_congr fun l => ?_
        simp only [sum_mul]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑' l : J → ℂ, ∑ j, c i * (α i j l ((∑ r, (t r : ℂ) • H r) *ᵥ star l) *
        Complex.exp (-ArtinSoluble.Z.K.herm (∑ r, (t r : ℂ) • H r) l l) * (Matrix.of fun r => H r *ᵥ star l).det) * d j :=
        Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => ((hs i j).mul_left _).mul_right _
    _ = _ := sum_congr rfl fun i _ => by
        rw [Summable.tsum_finsetSum fun j _ => ((hs i j).mul_left _).mul_right _]
        exact sum_congr rfl fun j _ => by rw [tsum_mul_right, tsum_mul_left]

theorem gauss_bilin {J : Type} [Fintype J] [DecidableEq J] {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (H : J → Matrix J J ℂ) (α : ι₁ → ι₂ → ArtinSoluble.Z.K.Frac J) (c : ι₁ → ℂ) (d : ι₂ → ℂ)
    (hs : ∀ (t : J → ℝ), (∀ r, 0 < t r) → ∀ i j, Summable fun l : J → ℂ => α i j l ((∑ r, (t r : ℂ) • H r) *ᵥ star l) *
      Complex.exp (-ArtinSoluble.Z.K.herm (∑ r, (t r : ℂ) • H r) l l) * (Matrix.of fun r => H r *ᵥ star l).det)
    (hi : ∀ i j, IntegrableOn (ArtinSoluble.Z.K.gaussAt H (α i j)) {t : J → ℝ | ∀ r, 0 < t r}) :
    ArtinSoluble.Z.K.gauss H (fun l u => ∑ i, ∑ j, c i * α i j l u * d j) = ∑ i, ∑ j, c i * ArtinSoluble.Z.K.gauss H (α i j) * d j := by
  unfold ArtinSoluble.Z.K.gauss
  have hmeas : MeasurableSet {t : J → ℝ | ∀ r, 0 < t r} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun r => measurableSet_lt measurable_const (measurable_pi_apply r)
  rw [setIntegral_congr_fun hmeas (fun t ht => gaussAt_bilin H α c d t (hs t ht))]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((hi i j).const_mul _).mul_const _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ((hi i j).const_mul _).mul_const _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_const_mul]

theorem symFrac_of_fracMatch_of_gaussConv (h1 : FracMatch) (h2 : GaussConv) : SymFrac := by
  unfold SymFrac
  intro K _ _ N X E _ _ e Φ 𝒱 k eq P φ hM hS hP hT h0 γ' γ a a' v' v
  set H : X.ι → Matrix X.ι X.ι ℂ := fun r => X.form (ptγ X (γ' r)) (ptγ X (γ r))
  set α : (E → 𝒱.d) → (E → 𝒱.d) → ArtinSoluble.Z.K.Frac X.ι := fun i j l u =>
    ArtinSoluble.L.Op.symbol e Φ 𝒱 k (fun g => φ (a⁻¹ * iK K N g * a').val) i j
      (fun r => l ((jι X.Φ e Φ hM.2.1).symm r)) (fun r => u ((jι X.Φ e Φ hM.2.1).symm r))
  have hfr : X.frac P φ a a' v' v = fun l u => ∑ i, ∑ j, v (eq.symm i) * α i j l u * v' (eq.symm j) := by
    funext l u
    rw [← h1 K N X E e Φ 𝒱 k eq P φ hM hS hP h0 a a' v' v l u]
  rw [hfr]
  exact (gauss_bilin H α (fun i => v (eq.symm i)) (fun j => v' (eq.symm j))
    (fun t ht i j => (h2 K N X E e Φ 𝒱 k eq P φ hM hS hP hT h0 γ' γ a a' i j).1 t ht)
    (fun i j => (h2 K N X E e Φ 𝒱 k eq P φ hM hS hP hT h0 γ' γ a a' i j).2)).symm

theorem comparison_of_fracMatch_gaussConv_compHom (h1 : FracMatch) (h2 : GaussConv) (h3 : CompHom) : ArtinGalois.FundamentalChainEigenclass.Comp := comp_of (symFrac_of_fracMatch_of_gaussConv h1 h2) h3

end ArtinGaloisProofs.LabelCocycleComparison
