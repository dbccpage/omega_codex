import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BasicWeight.CentralCharacterFiniteOrder
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterValuation
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

theorem val_root {z : ℂ} {m : ℕ} (hm : 0 < m) (h : z ^ m = 1) : ArtinGalois.ParahoricJacquetModule.val B.iC z = 0 := by
  have h1 : ‖B.iC.symm z‖ ^ m = 1 := by rw [← norm_pow, ← map_pow, h, map_one, norm_one]
  rw [ArtinGalois.ParahoricJacquetModule.val, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h1, Real.logb_one, neg_zero]

theorem basic_rev (τ : D.F →+* Ql B.p) (k : Fin D.N) : (basic D).a τ (Fin.rev k) = -(basic D).a τ k := by
  have h1 := k.2
  have h2 : D.N = 2 * B.b + 1 := B.hp
  have h2z : (D.N : ℤ) = 2 * (B.b : ℤ) + 1 := by exact_mod_cast h2
  simp only [RegularWeightTuple.a, basic, Fin.val_rev]
  rw [Nat.cast_sub (by omega), h2z]
  push_cast
  ring

theorem cc_loc {φ : RamanujanSelberg.G D.K D.N → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) {g0 : RamanujanSelberg.G D.K D.N}
    (h0 : φ g0 ≠ 0) (w : RamanujanSelberg.Pl D.K) {σw : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N} (hl : ArtinGalois.Aut.Loc w φ σw)
    {ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ} (hω : σw.IsCentralCharacter ω) (z : (LocalCorrespondence.lf w).Kˣ) :
    (ω z : ℂ) = ArtinGaloisProofs.F8B_cen.cc φ g0 (ArtinGaloisProofs.F8B_cen.loc w z) := by
  obtain ⟨-, T, hT, hTg, hTm⟩ := hl
  obtain ⟨y, hy⟩ : ∃ y, T y ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hT (LinearMap.ext hh)
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hy
  have hmem : T y ∈ ArtinGalois.Aut.SatakeSpan φ := Submodule.subset_span ⟨hs, (hTm y hy).1, (hTm y hy).2⟩
  have h1 := hTg (RamanujanSelberg.blockScalarDiagonal D.N z) y x
  rw [hω z y, map_smul, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : T y (x * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal D.N z)) = ArtinGaloisProofs.F8B_cen.cc φ g0 (ArtinGaloisProofs.F8B_cen.loc w z) * T y x :=
    (congrArg (T y) ((congrArg (x * ·) (ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL w z)).trans (ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm _ x))).trans
      ((ArtinGaloisProofs.F8B_cen.good_of_mem hc hs h0 hmem).cen _ _)
  exact mul_right_cancel₀ hx (h1.trans h2)

end ArtinGaloisProofs.CentralCharacterValuation

theorem ArtinGalois.Fam.centralCharacterIntegral_holds : ArtinGalois.Fam.CentralCharacterIntegral := by
  unfold ArtinGalois.Fam.CentralCharacterIntegral
  intro B D φ hc hs hwt w _ σw hl cc ϖ χw _ _ vpi s S vq ω hω
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 hc.ne
  obtain ⟨m, hm, hfin⟩ := ArtinGaloisProofs.CentralCharacterValuation.cc_fin hc hs hwt h0
  let y : (FiniteAdeleRing (𝓞 D.K) D.K)ˣ :=
    Units.map (MonoidHom.snd _ _) (ArtinGaloisProofs.F8B_cen.loc w ϖ)
  have e : Units.map ArtinGaloisProofs.CentralCharacterValuation.finiteAdeleInclusion₂ y = ArtinGaloisProofs.F8B_cen.loc w ϖ := Units.ext rfl
  have hroot : (ω ϖ : ℂ) ^ m = 1 := by
    rw [ArtinGaloisProofs.CentralCharacterValuation.cc_loc hc hs h0 w hl hω ϖ, ← e]
    exact hfin y
  rw [ArtinGaloisProofs.CentralCharacterValuation.val_root hm hroot]
  have hrev : ∀ k, s (Fin.rev k) = -s k := fun k => by
    simp only [s, ArtinGaloisProofs.CentralCharacterValuation.basic_rev, Int.cast_neg, finsum_neg_distrib, mul_neg]
  have hall : S D.N = ∑ k, s k := by
    simp only [S, Fin.is_lt, Finset.filter_true]
  have h2 : ∑ k, s k = ∑ k, -s k := Fintype.sum_equiv Fin.revPerm _ _ fun k => by
    rw [Fin.revPerm_apply, hrev, neg_neg]
  rw [Finset.sum_neg_distrib] at h2
  rw [hall]
  linarith
