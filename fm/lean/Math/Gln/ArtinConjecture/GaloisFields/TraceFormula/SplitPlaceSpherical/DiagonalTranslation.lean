import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.LocalAction
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

section ko
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem mem_O (w : RamanujanSelberg.Pl K) (x : w.adicCompletion K) : x ∈ w.adicCompletionIntegers K ↔ ‖x‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← map_one (Valued.v (R := w.adicCompletion K)), vle', norm_one]

theorem norm_entry_le_one_of_mem_KO₂ {w : RamanujanSelberg.Pl K} {M : GL (Fin N) (w.adicCompletion K)} (h : M ∈ RamanujanSelberg.KO w N) (a b : Fin N) :
    ‖M.val a b‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := h
  exact (mem_O w _).1 (A.val a b).2

theorem norm_det_eq_one_of_mem_KO₃ {w : RamanujanSelberg.Pl K} {M : GL (Fin N) (w.adicCompletion K)} (h : M ∈ RamanujanSelberg.KO w N) : ‖M.val.det‖ = 1 := by
  obtain ⟨A, rfl⟩ := h
  have e : (Matrix.GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype A).val.det =
      ((A.val.det : w.adicCompletionIntegers K) : w.adicCompletion K) := by
    exact (RingHom.map_det (w.adicCompletionIntegers K).subtype A.val).symm
  rw [e]
  have hu : IsUnit A.val.det := (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
  have hv := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 hu
  have := (vle' w ((A.val.det : w.adicCompletionIntegers K) : w.adicCompletion K) 1)
  have h2 := (vle' w 1 ((A.val.det : w.adicCompletionIntegers K) : w.adicCompletion K))
  rw [map_one, norm_one] at this h2
  exact le_antisymm (this.1 hv.le) (h2.1 hv.ge)

theorem mem_KO_of_norm_entry_le_of_norm_det {w : RamanujanSelberg.Pl K} (M : GL (Fin N) (w.adicCompletion K)) (h1 : ∀ a b, ‖M.val a b‖ ≤ 1)
    (h2 : ‖M.val.det‖ = 1) : M ∈ RamanujanSelberg.KO w N := by
  let A : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers K) := Matrix.of fun a b => ⟨M.val a b, (mem_O w _).2 (h1 a b)⟩
  have hA : A.map (w.adicCompletionIntegers K).subtype = M.val := rfl
  have hdet : ((A.det : w.adicCompletionIntegers K) : w.adicCompletion K) = M.val.det := by
    rw [← hA]
    exact RingHom.map_det (w.adicCompletionIntegers K).subtype A
  have hn : ‖((A.det : w.adicCompletionIntegers K) : w.adicCompletion K)‖ = 1 := by rw [hdet, h2]
  have hu : IsUnit A.det := by
    apply HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.2
    have h3 := (vle' w ((A.det : w.adicCompletionIntegers K) : w.adicCompletion K) 1).2 (by rw [hn, norm_one])
    have h4 := (vle' w 1 ((A.det : w.adicCompletionIntegers K) : w.adicCompletion K)).2 (by rw [hn, norm_one])
    rw [Valuation.map_one] at h3 h4
    exact le_antisymm h3 h4
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).2 hu
  exact ⟨hAu.unit, Units.ext hA⟩

theorem congO_of_mem_KO {w : RamanujanSelberg.Pl K} {M : GL (Fin N) (w.adicCompletion K)} (h : M ∈ RamanujanSelberg.KO w N) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent (x := LocalCorrespondence.lf w) M.val 0 := by
  refine ⟨norm_entry_le_one_of_mem_KO₂ h, norm_det_eq_one_of_mem_KO₃ h, fun a b => ?_⟩
  have e : (((LocalCorrespondence.lf w).q : ℕ) : ℝ) ^ (-((0 : ℕ) : ℤ)) = 1 := by simp
  show ‖(M.val - 1 : Matrix (Fin N) (Fin N) (w.adicCompletion K)) a b‖ ≤ (((LocalCorrespondence.lf w).q : ℕ) : ℝ) ^ (-((0 : ℕ) : ℤ))
  rw [e]
  rw [Matrix.sub_apply, Matrix.one_apply]
  have := norm_entry_le_one_of_mem_KO₂ h a b
  split_ifs
  · exact (mem_O w _).1 (sub_mem ((mem_O w _).2 this) (one_mem _))
  · rw [sub_zero]; exact this

end ko

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem jFin_val (u : RamanujanSelberg.Pl k) (y : GL (Fin N) (u.adicCompletion k)) (i j : Fin N) :
    (RamanujanSelberg.finitePlaceEmbedding u y).val i j = (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j + l0 u ((y.val - 1) i j) := rfl

theorem rho_val (x : RamanujanSelberg.G k N) (i j : Fin N) : (ArtinGaloisProofs.ThetaSpectralExpansion.rho x).val i j = (x.val i j).1 := rfl

theorem io_map_one (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : (io g w : GL (Fin N) _ ≃* _) 1 = 1 := map_one _

theorem exists_diagonal_bar_invariant_translation (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (t₁ : GL (Fin N) (w.adicCompletion k))
    (hd : t₁.val.IsDiag) : ∃ tv : RamanujanSelberg.G k N, (∀ u, u ≠ w → u ≠ conjOf w → cpt u tv = 1) ∧
      (∀ a b, (tv.val a b).1 = if a = b then 1 else 0) ∧ cpt w tv = t₁ ∧ io g w (cpt (conjOf w) tv) = t₁ ∧
      tv.val.IsDiag ∧ g.bar tv = tv ∧ (t₁ = 1 → ∀ u, cpt u tv = 1) := by
  have hw' : w ≠ conjOf w := fun e => hw e.symm
  set y := (io g w).symm t₁ with hy
  refine ⟨RamanujanSelberg.finitePlaceEmbedding w t₁ * RamanujanSelberg.finitePlaceEmbedding (conjOf w) y, fun u h1 h2 => ?_, fun a b => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ h1, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ h2, mul_one]
  · rw [← rho_val, map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.rho_jFin, ArtinGaloisProofs.ThetaSpectralExpansion.rho_jFin, mul_one]
    rfl
  · rw [map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw', mul_one]
  · rw [map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw, one_mul, hy,
      MulEquiv.apply_symm_apply]
  · have hyd : y.val.IsDiag := fun a b hab => by
      have e1 : ((io g w).symm t₁).val a b = (E g.c g.hc w).symm (t₁.val a b) := io_symm_val_apply g w t₁ a b
      have e2 : t₁.val a b = 0 := hd hab
      rw [e2, map_zero] at e1
      exact e1
    have d1 : ∀ (u : RamanujanSelberg.Pl k) (z : GL (Fin N) (u.adicCompletion k)), z.val.IsDiag → (RamanujanSelberg.finitePlaceEmbedding u z).val.IsDiag :=
      fun u z hz a b hab => by
        show (RamanujanSelberg.finitePlaceEmbedding u z).val a b = 0
        rw [jFin_val, Matrix.sub_apply, Matrix.one_apply_ne hab, Matrix.one_apply_ne hab,
          show z.val a b = 0 from hz hab, sub_zero, zero_add]
        refine Prod.ext rfl ?_
        apply RestrictedProduct.ext
        intro v
        by_cases hv : v = u
        · subst hv
          exact l0_same v 0
        · exact l0_ne hv 0
    rw [Units.val_mul, (d1 _ _ hd).diagonal_diag.symm, (d1 _ _ hyd).diagonal_diag.symm, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  · refine ArtinGaloisProofs.ThetaSpectralExpansion.G_ext _ _ ?_ fun u => ?_
    · refine Units.ext (Matrix.ext fun a b => ?_)
      rw [rho_val, rho_val]
      have e1 : ∀ z : RamanujanSelberg.Ad k, (g.c z).1 = ArtinGaloisProofs.a12_conj.tau g.c z.1 := fun z => by
        rw [ArtinGaloisProofs.a12_conj.c_eq g.c g.hc z]
        show (ArtinGaloisProofs.a12_conj.tau g.c z.1) + 0 = _
        rw [add_zero]
      show (g.c ((RamanujanSelberg.finitePlaceEmbedding w t₁ * RamanujanSelberg.finitePlaceEmbedding (conjOf w) y).val a b)).1 = _
      rw [e1]
      have e2 : ((RamanujanSelberg.finitePlaceEmbedding w t₁ * RamanujanSelberg.finitePlaceEmbedding (conjOf w) y).val a b).1 = if a = b then 1 else 0 := by
        rw [← rho_val, map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.rho_jFin, ArtinGaloisProofs.ThetaSpectralExpansion.rho_jFin, mul_one]
        rfl
      rw [e2]
      split_ifs
      · exact ArtinGaloisProofs.a12_conj.map_infiniteIdempotent_fst g.c g.hc
      · show (g.c (ArtinGaloisProofs.a12_conj.inI 0)).1 = 0
        rw [show (ArtinGaloisProofs.a12_conj.inI 0 : RamanujanSelberg.Ad k) = 0 from rfl, map_zero]
        rfl
    · have c1 : ∀ u', u' ≠ w → u' ≠ conjOf w → cpt u' (RamanujanSelberg.finitePlaceEmbedding w t₁ * RamanujanSelberg.finitePlaceEmbedding (conjOf w) y) = 1 := fun u' h1 h2 => by
        rw [map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ h1, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ h2, mul_one]
      by_cases h1 : u = w
      · subst h1
        rw [cpt_bar_w]
        simp only [map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw,
          ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw', one_mul, mul_one]
        rw [hy, MulEquiv.apply_symm_apply]
      by_cases h2 : u = conjOf w
      · subst h2
        rw [localComponent_conjOf_bar]
        simp only [map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw,
          ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw', one_mul, mul_one]
        rw [hy]
      · have h3 : conjOf u ≠ w := fun e => h2 (by rw [← e, ArtinGaloisProofs.g1true.conjOf_conjOf])
        have h4 : conjOf u ≠ conjOf w := fun e => h1 (by
          rw [← ArtinGaloisProofs.g1true.conjOf_conjOf u, e, ArtinGaloisProofs.g1true.conjOf_conjOf])
        rw [cpt_bar_w, c1 u h1 h2, c1 _ h3 h4, map_one]
  · intro h1 u
    subst h1
    rw [hy, map_one, map_one, map_one, mul_one, map_one]

end ArtinGaloisProofs.SplitOutsideComparison
