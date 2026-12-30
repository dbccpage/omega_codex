import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelCocycleComparison
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass

theorem hermitianMatrix_hermitianCoords {N : ℕ} (m : Matrix (Fin N) (Fin N) ℂ) (hm' : mᴴ = m) : hm (un m) = m := by
  ext a b
  have hab : m b a = star (m a b) := by
    have := congrFun (congrFun hm' b) a
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  simp only [hm, un, Matrix.of_apply, hab]
  apply Complex.ext <;> simp <;> ring

theorem hm_point_eq_mul_conjTranspose {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (γ : GL (Fin N) K) (σ : X.Φ) :
    hm (ptγ X γ σ) = γ.val.map σ.1 * (γ.val.map σ.1)ᴴ := by
  unfold ptγ
  apply hermitianMatrix_hermitianCoords
  simp [Matrix.conjTranspose_mul]

theorem inv_map_eq {K : Type} [Field K] {N : ℕ} (γ : GL (Fin N) K) (σ : K →+* ℂ) :
    (γ⁻¹).val.map σ = (γ.val.map σ)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero σ) (map_one σ)]


def jι {K : Type} [Field K] {N : ℕ} (Φ' : Finset (K →+* ℂ)) {E : Type} (e : E ≃ (K →+* ℂ)) (Φ : Finset E)
    (h : ∀ σ, e σ ∈ Φ' ↔ σ ∈ Φ) : (Φ' × Fin N × Fin N) ≃ (Φ × Fin N × Fin N) :=
  Equiv.prodCongr (Equiv.subtypeEquiv e.symm fun a => by rw [← h (e.symm a), Equiv.apply_symm_apply]) (Equiv.refl _)

theorem jι_apply {K : Type} [Field K] {N : ℕ} (Φ' : Finset (K →+* ℂ)) {E : Type} (e : E ≃ (K →+* ℂ)) (Φ : Finset E)
    (h : ∀ σ, e σ ∈ Φ' ↔ σ ∈ Φ) (i : Φ' × Fin N × Fin N) :
    e (jι (N := N) Φ' e Φ h i).1.1 = i.1.1 ∧ (jι (N := N) Φ' e Φ h i).2 = i.2 := by
  simp [jι]

theorem metric_eq {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {E : Type} [Fintype E] [DecidableEq E]
    (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (h : ∀ σ, e σ ∈ X.Φ ↔ σ ∈ Φ) (γ' γ : GL (Fin N) K) :
    ArtinSoluble.L.Op.metric e Φ (γ', γ) = Matrix.reindex (jι X.Φ e Φ h) (jι X.Φ e Φ h) (X.form (ptγ X γ') (ptγ X γ)) := by
  ext i' j'
  obtain ⟨i, rfl⟩ := (jι (N := N) X.Φ e Φ h).surjective i'
  obtain ⟨j, rfl⟩ := (jι (N := N) X.Φ e Φ h).surjective j'
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨hi1, hi2⟩ := jι_apply (N := N) X.Φ e Φ h i
  obtain ⟨hj1, hj2⟩ := jι_apply (N := N) X.Φ e Φ h j
  have heq : (jι (N := N) X.Φ e Φ h i).1 = (jι (N := N) X.Φ e Φ h j).1 ↔ i.1 = j.1 := by
    constructor
    · intro hh
      apply Subtype.ext
      rw [← hi1, ← hj1, hh]
    · intro hh
      apply Subtype.ext
      apply e.injective
      rw [hi1, hj1, hh]
  unfold ArtinSoluble.L.Op.metric Setup.form
  simp only [Matrix.of_apply]
  by_cases hc : i.1 = j.1
  · rw [if_pos (heq.mpr hc), if_pos hc, hi1, hi2, hj2, hm_point_eq_mul_conjTranspose, hm_point_eq_mul_conjTranspose, Matrix.mul_inv_rev, inv_map_eq,
      ← Matrix.conjTranspose_nonsing_inv]
  · rw [if_neg (fun hh => hc (heq.mp hh)), if_neg hc]

def SymFrac : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) eq P
  (φ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ) (hM : Match X e Φ 𝒱 k X.U eq), X.Std → X.IsPol P → X.IsTest φ →
  (∀ x, x.det = 0 → φ x = 0) → ∀ (γ' γ : X.ι → GL (Fin N) K) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ),
    (∑ i, ∑ j, v (eq.symm i) * ArtinSoluble.Z.K.gauss (fun r => X.form (ptγ X (γ' r)) (ptγ X (γ r)))
      (fun l u => ArtinSoluble.L.Op.symbol e Φ 𝒱 k (fun g => φ (a⁻¹ * iK K N g * a').val) i j
        (fun r => l ((jι X.Φ e Φ hM.2.1).symm r)) (fun r => u ((jι X.Φ e Φ hM.2.1).symm r))) * v' (eq.symm j)) =
    ArtinSoluble.Z.K.gauss (fun r => X.form (ptγ X (γ' r)) (ptγ X (γ r))) (X.frac P φ a a' v' v)

def perm {K : Type} [Field K] {N : ℕ} (Φ' : Finset (K →+* ℂ)) {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ))
    (Φ : Finset E) (h : ∀ σ, e σ ∈ Φ' ↔ σ ∈ Φ) (q q' : ℕ) (o : (Φ' × Fin N × Fin N) ≃ Fin (q + q' + 1)) :
    Equiv.Perm (Φ' × Fin N × Fin N) :=
  ((jι Φ' e Φ h).trans (Fintype.equivFin _)).trans ((finCongr ((Fintype.card_congr (jι Φ' e Φ h)).symm.trans
    ((Fintype.card_congr o).trans (Fintype.card_fin _)))).trans o.symm)

theorem perm_spec {K : Type} [Field K] {N : ℕ} (Φ' : Finset (K →+* ℂ)) {E : Type} [Fintype E] [DecidableEq E]
    (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (h : ∀ σ, e σ ∈ Φ' ↔ σ ∈ Φ) (q q' : ℕ) (o : (Φ' × Fin N × Fin N) ≃ Fin (q + q' + 1))
    (r : Φ' × Fin N × Fin N) : (o (perm Φ' e Φ h q q' o r)).val = (Fintype.equivFin _ (jι Φ' e Φ h r)).val := by
  simp [perm]

theorem perm_congr {K : Type} [Field K] {N : ℕ} {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E)
    (Φ₁ Φ₂ : Finset (K →+* ℂ)) (h₁ : ∀ σ, e σ ∈ Φ₁ ↔ σ ∈ Φ) (h₂ : ∀ σ, e σ ∈ Φ₂ ↔ σ ∈ Φ) (q₁ q₂ r₁ r₂ : ℕ)
    (o₁ : (Φ₁ × Fin N × Fin N) ≃ Fin (q₁ + r₁ + 1)) (o₂ : (Φ₂ × Fin N × Fin N) ≃ Fin (q₂ + r₂ + 1))
    (hΦ : Φ₁ = Φ₂) (hq : q₁ = q₂) (hr : r₁ = r₂) (ho : HEq o₁ o₂) :
    Equiv.Perm.sign (perm Φ₁ e Φ h₁ q₁ r₁ o₁) = Equiv.Perm.sign (perm Φ₂ e Φ h₂ q₂ r₂ o₂) := by
  subst hΦ hq hr
  cases ho
  rfl

end ArtinGaloisProofs.LabelCocycleComparison
