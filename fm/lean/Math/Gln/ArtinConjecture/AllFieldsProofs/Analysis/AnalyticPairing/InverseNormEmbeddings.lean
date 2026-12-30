import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc

theorem norm_emb_apply {p : ℕ} [Fact p.Prime] {K : PField p} (σ : Emb p K) (d : K) : ‖σ d‖ = ‖(d : PadicAlgCl p)‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  unfold spectralNorm
  rw [minpoly.algHom_eq σ σ.toRingHom.injective, ← minpoly.algHom_eq K.val Subtype.val_injective]
  rfl

theorem algebraMap_nrmInv_aux {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] (x : GL (Fin N) K)
    (hx : ‖(x : Vec.Mat K N).det‖ = 1) :
    algebraMap (NormalClosureIntegers K) ℂ_[p] (nrmInv x) = ∏ σ, embIn ℂ_[p] σ (x : Vec.Mat K N).det ^ (-(N : ℤ)) := by
  have hn : ‖∏ σ : Emb p K, σ (x : Vec.Mat K N).det‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun σ _ => (norm_emb_apply σ _).trans hx
  have hnc : (∏ σ : Emb p K, σ (x : Vec.Mat K N).det) ∈ IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p) :=
    prod_mem fun σ _ => σ.fieldRange_le_normalClosure ⟨_, rfl⟩
  have hmemIntegers : ∀ y : PadicAlgCl p, y ∈ IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p) → ‖y‖ ≤ 1 → y ∈ NormalClosureIntegers K :=
    fun y h1 h2 => ⟨h1, by show ‖(y : ℂ_[p])‖ ≤ 1; rw [PadicComplex.norm_extends]; exact h2⟩
  have h : (∏ σ : Emb p K, σ (x : Vec.Mat K N).det) ∈ NormalClosureIntegers K ∧ (∏ σ : Emb p K, σ (x : Vec.Mat K N).det)⁻¹ ∈ NormalClosureIntegers K :=
    ⟨hmemIntegers _ hnc hn.le, hmemIntegers _ (inv_mem hnc) (by rw [norm_inv, hn, inv_one])⟩
  unfold nrmInv
  rw [dif_pos h]
  show algebraMap (PadicAlgCl p) ℂ_[p] ((∏ σ : Emb p K, σ (x : Vec.Mat K N).det)⁻¹ ^ N) = _
  simp only [map_pow, map_inv₀, map_prod, zpow_neg, zpow_natCast, Finset.prod_pow, Finset.prod_inv_distrib]
  rw [inv_pow]
  rfl

end ArtinAllFieldsProofs.AnalyticPairing
