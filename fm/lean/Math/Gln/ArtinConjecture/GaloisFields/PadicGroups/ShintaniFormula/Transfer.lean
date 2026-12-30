import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.DiagonalConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShintaniRecursion
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

variable {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k} {N : ℕ}

theorem exists_integral_dgl_eq_mul (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (μ : Fin N → ℤ) : ∃ r ∈ IntegralGLSubgroup w (Fin N),
    (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D μ : GL (Fin N) (Fv k w)) = tμ N w μ * r := by
  have hu := UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif (w := w)
  set u0 : (Fv k w)ˣ := (SymplecticTransfer.unif w)⁻¹ * D.ϖ with hu0
  have hv : Valued.v (u0 : Fv k w) = 1 := by
    rw [hu0, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hu, show Valued.v D.ϖ.val = _ from D.unif]
    exact inv_mul_cancel₀ WithZero.exp_ne_zero
  have hn : ‖(u0 : Fv k w)‖ = 1 := by
    have := SymplecticTransfer.norm_of_val (v := w) (x := (u0 : Fv k w)) (k := 0) (by rw [hv]; rfl)
    rw [this, zpow_zero]
  refine ⟨dg fun i => u0 ^ μ i, diagonal_mem_integralGL_iff.2 fun i => by rw [Units.val_zpow_eq_zpow_val, norm_zpow, hn, _root_.one_zpow],
    Units.ext ?_⟩
  rw [Units.val_mul, tμ, diagonalGL_val, diagonalGL_val, diagonal_mul_diagonal]
  show diagonal _ = diagonal _
  congr 1; funext i
  rw [← Units.val_mul, ← mul_zpow, hu0, mul_inv_cancel_left]

theorem conv {ψ ψ' : AddChar (Fv k w) Circle} {t : GL (Fin N) (Fv k w)} {e : Fin N → ℂ}
    {W : GL (Fin N) (Fv k w) → ℂ} (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (hψ' : Unram w ψ') {c0 : Fv k w}
    (hψc : 1 < N → ∀ y, ψ (c0 * y) = ψ' y) (h0 : ∀ i, e i ≠ 0) (hS : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.IsTranslatedSphericalWhittaker w ψ t e W)
    {d s : GL (Fin N) (Fv k w)} (hsd : s = t * d) (hdK : d ∈ RamanujanSelberg.KO w N) {σ : Fin N → Fv k w}
    (hs : s.val = diagonal σ) (hσ0 : ∀ i, σ i ≠ 0) (hσc : ∀ a b : Fin N, a.val + 1 = b.val → σ a * (σ b)⁻¹ = c0) :
    (∀ μ : Fin N → ℤ, W (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D μ) = W 1 * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.casselmanShalikaValue₂ w μ e) ∧
      (W 1 = 0 → ∀ g, W g = 0) := by
  obtain ⟨hSN, hSK, hSH⟩ := hS
  set f : GL (Fin N) (Fv k w) → ℂ := fun x => W (s * x * s⁻¹) with hf
  have hconj : ∀ x c, c ∈ RamanujanSelberg.KO w N → W (x * (s * c * s⁻¹)) = W x := fun x c hc => by
    have : s * c * s⁻¹ = t * (d * c * d⁻¹) * t⁻¹ := by rw [hsd]; group
    rw [this]; exact hSK x _ (mul_mem (mul_mem hdK hc) (inv_mem hdK))
  have hK : ∀ c ∈ IntegralGLSubgroup w (Fin N), ∀ g, f (g * c) = f g := fun c hc g => by
    have hc' : c ∈ RamanujanSelberg.KO w N := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hc
    show W (s * (g * c) * s⁻¹) = W (s * g * s⁻¹)
    rw [show s * (g * c) * s⁻¹ = s * g * s⁻¹ * (s * c * s⁻¹) by group]; exact hconj _ c hc'
  have hV : ∀ x, W (t * d * x * t⁻¹) = f x := fun x => by
    show _ = W (s * x * s⁻¹)
    rw [show s * x * s⁻¹ = t * d * x * t⁻¹ * (t * d⁻¹ * t⁻¹) by rw [hsd]; group]
    exact (hSK _ _ (inv_mem hdK)).symm
  have hH : ∀ h x, ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w h f x = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w e h * f x := fun h x => by
    have e1 : ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w h f x = ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w h (fun z => W (z * t⁻¹)) (t * d * x) := by
      unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc
      refine finsum_congr fun h' => finsum_congr fun _ => ?_
      rw [← hV]; simp only [mul_assoc]
    rw [e1, hSH, hV]
  have hN : ∀ u, UniT u → ∀ g, f (u * g) = ψ' (supA u.val) * f g := fun u hu g => by
    by_cases hN1 : 1 < N
    · have hb : (s * u * s⁻¹).val.BlockTriangular id := fun i j hij => by
        rw [conj_apply hs hσ0, hu i j hij.le]; simp [Matrix.one_apply_ne (show i ≠ j from ne_of_gt hij)]
      have hd : ∀ i, (s * u * s⁻¹).val i i = 1 := fun i => by
        rw [conj_apply hs hσ0, hu i i le_rfl, one_apply_eq, mul_one, mul_inv_cancel₀ (hσ0 i)]
      have harg : (∑ i, ∑ j, if i.val + 1 = j.val then (s * u * s⁻¹).val i j else 0) = c0 * supA u.val := by
        unfold supA; rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => ?_
        by_cases hij : i.val + 1 = j.val
        · rw [if_pos hij, if_pos (fin_covBy.2 hij), conj_apply hs hσ0, ← hσc i j hij]; ring
        · rw [if_neg hij, if_neg (fun h => hij (fin_covBy.1 h)), mul_zero]
      show W (s * (u * g) * s⁻¹) = _ * W (s * g * s⁻¹)
      rw [show s * (u * g) * s⁻¹ = s * u * s⁻¹ * (s * g * s⁻¹) by group, hSN _ _ hb hd, harg, hψc hN1]
    · have hu1 : u = 1 := Units.ext (Matrix.ext fun i j => by
        have : i = j := Fin.ext (by have := i.2; have := j.2; omega)
        subst this; rw [hu i i le_rfl, Units.val_one])
      subst hu1; simp
  have hcore := core hψ' h0 hK hN hH
  have hf1 : f 1 = W 1 := by simp [hf]
  constructor
  · intro μ
    obtain ⟨r, hr, hdr⟩ := exists_integral_dgl_eq_mul D μ
    have hdg : (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D μ : GL (Fin N) (Fv k w)).val =
        diagonal fun i => ((D.ϖ ^ μ i : (Fv k w)ˣ) : Fv k w) := rfl
    have e1 : W (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D μ) = f (tμ N w μ) := by
      rw [← hK r hr, ← hdr]; show _ = W (s * _ * s⁻¹); rw [conj_diag hs hσ0 _ hdg]
    rw [e1, hcore, hf1]
    unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.casselmanShalikaValue₂ dominantSchur
    split_ifs
    · rw [ArtinGaloisProofs.a12_satake.modulusCharacter_half_eq]
    · simp
  · intro hW1 g
    obtain ⟨u, μ, c, hc, hu, he⟩ := iwasawa_GL (s⁻¹ * g * s)
    have : W g = f (s⁻¹ * g * s) := by
      show _ = W (s * (s⁻¹ * g * s) * s⁻¹); rw [show s * (s⁻¹ * g * s) * s⁻¹ = g by group]
    rw [this, he, hK c hc, hN u hu, hcore, hf1, hW1]; simp

end ArtinGaloisProofs.ShintaniRecursion
