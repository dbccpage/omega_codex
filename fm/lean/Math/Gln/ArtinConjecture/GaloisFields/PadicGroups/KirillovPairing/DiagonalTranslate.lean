import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovNorm
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.HeckeTranslateConjugate
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm

def cT {x : LocalCorrespondence.LF} {N : ℕ} (t : x.G N) (a : Fin N) : x.K :=
  if h : a.val + 1 < N then t.val a a * (t.val ⟨a.val + 1, h⟩ ⟨a.val + 1, h⟩)⁻¹ else 0

theorem diag_cpt {k : Type} [Field k] [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.G k N) (hx : x.val.IsDiag) :
    (cpt w x).val.IsDiag := by
  intro i j hij
  unfold cpt
  simp [hx hij]

theorem inv_diag {K : Type} [Field K] {N : ℕ} (t : GL (Fin N) K) (ht : t.val.IsDiag) (i j : Fin N) :
    (t⁻¹ : GL (Fin N) K).val i j = if i = j then (t.val i i)⁻¹ else 0 := by
  have e1 : t.val = Matrix.diagonal (fun a => t.val a a) := ht.diagonal_diag.symm
  have h1 : t.val * (t⁻¹ : GL (Fin N) K).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hij := congrFun (congrFun h1 i) j
  rw [e1, Matrix.diagonal_mul, Matrix.one_apply] at hij
  have hd : t.val i i ≠ 0 := by
    intro h0
    have := congrFun (congrFun h1 i) i
    rw [e1, Matrix.diagonal_mul, Matrix.one_apply_eq, h0, zero_mul] at this
    exact zero_ne_one this
  split_ifs at hij ⊢ with h
  · subst h; exact eq_inv_of_mul_eq_one_right hij
  · exact (mul_eq_zero.1 hij).resolve_left hd

theorem diag_ne {K : Type} [Field K] {N : ℕ} (t : GL (Fin N) K) (ht : t.val.IsDiag) (i : Fin N) : t.val i i ≠ 0 := by
  intro h0
  have h1 : t.val * (t⁻¹ : GL (Fin N) K).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e1 : t.val = Matrix.diagonal (fun a => t.val a a) := ht.diagonal_diag.symm
  have := congrFun (congrFun h1 i) i
  rw [e1, Matrix.diagonal_mul, Matrix.one_apply_eq, h0, zero_mul] at this
  exact zero_ne_one this

theorem conj_entry {K : Type} [Field K] {N : ℕ} (t u : GL (Fin N) K) (ht : t.val.IsDiag) (i j : Fin N) :
    (t * u * t⁻¹ : GL (Fin N) K).val i j = t.val i i * u.val i j * (t.val j j)⁻¹ := by
  have e1 : t.val = Matrix.diagonal (fun a => t.val a a) := ht.diagonal_diag.symm
  have e2 : (t⁻¹ : GL (Fin N) K).val = Matrix.diagonal (fun a => (t.val a a)⁻¹) := by
    ext a b; rw [inv_diag t ht, Matrix.diagonal_apply]
  rw [Units.val_mul, Units.val_mul, e2, Matrix.mul_diagonal, e1, Matrix.diagonal_mul]
  simp

theorem left_tr {x : LocalCorrespondence.LF} {N : ℕ} (σ : LocalCorrespondence.Irr x N) (ψ : AddChar x.K Circle) (W : x.G N → ℂ) (hW : W ∈ σ.Wh ψ)
    (t : x.G N) (ht : t.val.IsDiag) (u g : x.G N) (hu : u.val.BlockTriangular id) (hu1 : ∀ i, u.val i i = 1) :
    W (t * (u * g)) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then cT t i * u.val i j else 0) : ℂ) * W (t * g) := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  have e : t * (u * g) = (t * u * t⁻¹) * (t * g) := by group
  have hu' : (t * u * t⁻¹ : x.G N).val.BlockTriangular id := by
    intro i j hij
    rw [conj_entry t u ht, hu hij]; simp
  have hu1' : ∀ i, (t * u * t⁻¹ : x.G N).val i i = 1 := by
    intro i; rw [conj_entry t u ht, hu1 i, mul_one, mul_inv_cancel₀ (diag_ne t ht i)]
  simp only
  rw [e, map_mul, Module.End.mul_apply, hΛ _ hu' hu1']
  congr 3
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [conj_entry t u ht, cT, dif_pos (by omega)]
    have : (⟨i.val + 1, by omega⟩ : Fin N) = j := Fin.ext h
    rw [this]; ring
  · rfl

theorem hecke_tr {x : LocalCorrespondence.LF} {N : ℕ} (α : Fin N → ℂ) (W : x.G N → ℂ) (t : x.G N) (h : HeckeEig x α W) :
    HeckeEig x α (fun g => W (t * g)) := by
  intro ϖ hϖ i hi g
  have := h ϖ hϖ i hi (t * g)
  simp only [localHeckeOperator, mul_assoc] at this ⊢
  exact this
theorem prod_conj {N : ℕ} (α : Fin N → ℂ) (q : ℕ) :
    (∏ a, ∏ b, ‖1 - (fun j => conj (α j)) a * conj ((fun j => conj (α j)) b) / (q : ℂ)‖) =
      ∏ a, ∏ b, ‖1 - α a * conj (α b) / (q : ℂ)‖ := by
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  have : 1 - conj (α a) * conj (conj (α b)) / (q : ℂ) = conj (1 - α a * conj (α b) / (q : ℂ)) := by
    simp [map_sub, map_div₀, map_mul]
  simp only
  rw [this, Complex.norm_conj]
end ArtinGaloisProofs.HeckeTranslateConjugate
