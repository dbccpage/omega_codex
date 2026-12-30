import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.UnramifiedProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.UnramifiedTwist
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyEpsilonFactor
open ArtinGaloisProofs.e_s4 (rho_norm_twist_apply norm_character_zero)

variable {x : LocalCorrespondence.LF} {n n' m m' l l' : ℕ}

theorem det_eig {V : WD x n} {Φ : x.W} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (c : Fin n → ℂ)
    (hb : ∀ w i, V.ρ w *ᵥ b i = nrm (c i) w • b i) : (V.ρ Φ).det = ∏ i, nrm (c i) Φ := by
  have h1 : LinearMap.toMatrix b b (V.ρ Φ).mulVecLin = Matrix.diagonal fun i => nrm (c i) Φ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hb, map_smul, b.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [← Matrix.det_diagonal, ← h1, LinearMap.det_toMatrix, ← Matrix.toLin'_apply', LinearMap.det_toLin']

theorem split' {V : WD x n} (hV : V.Unr) {Φ : x.W} (hΦ : deg Φ = -1) :
    ∃ c : Fin n → ℂ, (V.ρ Φ).det = ∏ i, nrm (c i) Φ ∧ ∀ (m l : ℕ) (X : WD x m) (U : WD x l), V.IsTensorProductWD X U →
      WD.IsSum (fun i => twistWeilDeligne₂ X (c i)) 0 U := by
  obtain ⟨b, c, hb⟩ := ArtinGaloisProofs.e_s4.eig_basis hV hΦ
  refine ⟨c, det_eig b c hb, fun m l X U h => ?_⟩
  obtain ⟨hl, t, hsp, ht⟩ := h
  refine ⟨by simp [hl], fun i => LinearMap.toMatrix' (t (b i)), eq_top_iff.2 ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [← hsp, Submodule.span_le]
    rintro y ⟨u, v, rfl⟩
    rw [← b.sum_repr u, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i ⟨v, by simp [LinearMap.toMatrix'_mulVec]⟩)
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      (ht _ _).1, hV.1, Matrix.zero_mulVec, map_zero, LinearMap.zero_apply, zero_add]
    rfl
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, ((ht _ _).2 w), hb w i, map_smul, LinearMap.smul_apply]
    rw [Pi.zero_apply, norm_character_zero, one_smul, rho_norm_twist_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      Matrix.smul_mulVec, map_smul]

theorem fac {Φ : x.W} (hΦ : deg Φ = -1) (b : ℂ) (f : ℤ) (s c : ℂ) :
    b * (x.q : ℂ) ^ (-(f * (s + c))) = b * (x.q : ℂ) ^ (-(f * s)) * nrm c Φ ^ f := by
  rw [nrm, hΦ, ← Complex.cpow_int_mul, mul_assoc, ← Complex.cpow_add _ _ (LocalCorrespondence.LocalFieldBasicFacts.q_ne x)]
  congr 2
  push_cast
  ring

theorem eps_unr {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) {Φ : x.W} (hΦ : deg Φ = -1)
    {V : WD x n} {V' : WD x n'} (hn : n = n') (hV : V.Unr) (hV' : V'.Unr) (hd : (V.ρ Φ).det = (V'.ρ Φ).det)
    {X : WD x m} {U : WD x l} {U' : WD x l'} (hU : V.IsTensorProductWD X U) (hU' : V'.IsTensorProductWD X U')
    {b : ℂ} {f : ℤ} (hX : ∀ s, X.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(f * s))) (s : ℂ) :
    U.eps ε Φ D.ψ s = U'.eps ε Φ D.ψ s := by
  subst hn
  have key : ∀ (W : WD x n), W.Unr → ∀ {l₀ : ℕ} (U₀ : WD x l₀), W.IsTensorProductWD X U₀ →
      U₀.eps ε Φ D.ψ s = (b * (x.q : ℂ) ^ (-(f * s))) ^ n * ((W.ρ Φ).det) ^ f := by
    intro W hW l₀ U₀ hU₀
    obtain ⟨c, hc, hs⟩ := split' hW hΦ
    have h := hs _ _ _ _ hU₀
    rw [ArtinGaloisProofs.e_s4.eps_isSum hE D h ?_ s]
    · simp only [(ArtinGaloisProofs.e_s4.twist_local_factors_shift ε D hΦ _ _ _).2, hX, fac hΦ, hc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_zpow]
    · exact (ArtinGaloisProofs.e_ranks.tr_sum h).2.trans (Finset.sum_congr rfl fun i _ => funext fun w => by simp [norm_character_zero])
  rw [key V hV U hU, key V' hV' U' hU', hd]

theorem eps_par {V : WD x n} {V' : WD x n'} {X : WD x m} {X' : WD x m'} {U : WD x l} {U' : WD x l'}
    (hU : V.IsTensorProductWD X U) (hU' : V'.IsTensorProductWD X' U') (hV : ArtinGaloisProofs.LocalParameterResInd.par V = ArtinGaloisProofs.LocalParameterResInd.par V')
    (hX : ArtinGaloisProofs.LocalParameterResInd.par X = ArtinGaloisProofs.LocalParameterResInd.par X') (ε : EpsilonFactorFunction) (ψ : AddChar x.K Circle) (Φ : x.W) (s : ℂ) :
    U.eps ε Φ ψ s = U'.eps ε Φ ψ s := by
  have hn : n = n' := (ArtinGaloisProofs.LocalParameterResInd.dim_par _ V).symm.trans ((congrArg SymmetricPowerDeduction.Loc.parameterDim hV).trans (ArtinGaloisProofs.LocalParameterResInd.dim_par _ V'))
  have hm : m = m' := (ArtinGaloisProofs.LocalParameterResInd.dim_par _ X).symm.trans ((congrArg SymmetricPowerDeduction.Loc.parameterDim hX).trans (ArtinGaloisProofs.LocalParameterResInd.dim_par _ X'))
  subst hn hm
  obtain rfl : l = n * m := hU.1
  obtain rfl : l' = n * m := hU'.1
  have hi : U.Iso U' := (ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).2 (by
    rw [(ArtinGaloisProofs.LocalParameterResInd.isTensor_iff_par_eq _ _ _).1 hU, (ArtinGaloisProofs.LocalParameterResInd.isTensor_iff_par_eq _ _ _).1 hU', hV, hX])
  exact (ArtinGaloisProofs.EpsilonGammaBounds.iso_facts hi Φ).2 ε ψ s

theorem r_cast_par (r : Rec) (h : n = n') (σ : Irr x n) :
    ArtinGaloisProofs.LocalParameterResInd.par (r x n' (h ▸ σ)) = ArtinGaloisProofs.LocalParameterResInd.par (r x n σ) := by
  subst h; rfl

theorem par_irr {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (h : IsLocalLanglandsData a ε r) {σ τ : Irr x n} (hi : σ.Iso τ) :
    ArtinGaloisProofs.LocalParameterResInd.par (r x n σ) = ArtinGaloisProofs.LocalParameterResInd.par (r x n τ) :=
  (ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).1 ((h.2.2.inj x n σ τ).1 hi)

end ArtinGaloisProofs.FamilyEpsilonFactor
