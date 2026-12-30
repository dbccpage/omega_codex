import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.DiagonalTranslation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem iwasawaExponent_conjGLEquiv_mul (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : GL (Fin N) ((conjOf w).adicCompletion k))
    (κ : GL (Fin N) (w.adicCompletion k)) (hκ : κ ∈ RamanujanSelberg.KO w N) : iwasawaExponents w (io g w y * κ) = iwasawaExponents (conjOf w) y := by
  have hP : InIwasawaCell w (io g w y * κ) = InIwasawaCell (conjOf w) y := by
    funext a
    apply propext
    constructor
    · rintro ⟨b, hb1, hb2, hb3⟩
      refine ⟨(io g w).symm b, fun i j hij => ?_, ?_, fun i => ?_⟩
      · exact (io_symm_val_apply g w b i j).trans (by rw [show b.val i j = 0 from hb1 hij, map_zero])
      · have e : (io g w).symm (b⁻¹ * (io g w y * κ) * κ⁻¹) = ((io g w).symm b)⁻¹ * y := by
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, MulEquiv.symm_apply_apply, mul_assoc,
            mul_assoc, mul_inv_cancel, mul_one]
        rw [← e]
        exact io_symm_mem_KO g w (mul_mem hb2 (inv_mem hκ))
      · rw [show ((io g w).symm b).val i i = (E g.c g.hc w).symm (b.val i i) from io_symm_val_apply g w b i i, valued_conjEquiv_symm, hb3 i]
    · rintro ⟨b, hb1, hb2, hb3⟩
      refine ⟨io g w b, fun i j hij => ?_, ?_, fun i => ?_⟩
      · exact (conjGLEquiv_val_apply g w b i j).trans (by rw [show b.val i j = 0 from hb1 hij, map_zero])
      · have e : (io g w b)⁻¹ * (io g w y * κ) = io g w (b⁻¹ * y) * κ := by
          rw [map_mul, map_inv, mul_assoc]
        rw [e]
        exact mul_mem (io_mem_KO g w hb2) hκ
      · rw [show (io g w b).val i i = E g.c g.hc w (b.val i i) from conjGLEquiv_val_apply g w b i i, val_E, hb3 i]
  unfold iwasawaExponents
  rw [hP]

theorem modulus_conjOf (w : RamanujanSelberg.Pl k) (x : ℝ) (a : Fin N → ℤ) : dl (conjOf w) x a = dl w x a := by
  unfold dl RamanujanSelberg.q
  rw [ArtinGaloisProofs.g1true.absNorm_conjOf]

theorem lam_eq (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (a : Fin N → ℂ) (x : GL (Fin N) (w.adicCompletion k)) :
    sphericalHeckeEigenvalue₂ (conjOf w) a ((io g w).symm x) = sphericalHeckeEigenvalue₂ w a x := by
  unfold sphericalHeckeEigenvalue₂
  let lQ : GL (Fin N) ((conjOf w).adicCompletion k) ⧸ RamanujanSelberg.KO (conjOf w) N →
      GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N :=
    Quotient.map' (io g w) fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      rw [← map_inv, ← map_mul]
      exact io_mem_KO g w h
  have lQ_mk : ∀ a : GL (Fin N) ((conjOf w).adicCompletion k), lQ a = (io g w a : _ ⧸ RamanujanSelberg.KO w N) := fun _ => rfl
  refine finsum_mem_eq_of_bijOn lQ ⟨?_, ?_, ?_⟩ fun y _ => ?_
  · rintro _ ⟨κ, rfl⟩
    refine ⟨⟨io g w κ.1, io_mem_KO g w κ.2⟩, ?_⟩
    show _ = lQ ((κ.1 * (io g w).symm x : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO (conjOf w) N)
    rw [lQ_mk, map_mul, MulEquiv.apply_symm_apply]
    rfl
  · intro y _ z _
    induction y using QuotientGroup.induction_on with
    | H a =>
    induction z using QuotientGroup.induction_on with
    | H b =>
      intro h
      rw [lQ_mk, lQ_mk, QuotientGroup.eq] at h
      have := io_symm_mem_KO g w h
      rw [map_mul, map_inv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at this
      exact QuotientGroup.eq.2 this
  · rintro _ ⟨κ, rfl⟩
    refine ⟨(((io g w).symm κ.1 * (io g w).symm x : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO (conjOf w) N),
      ⟨⟨_, io_symm_mem_KO g w κ.2⟩, rfl⟩, ?_⟩
    rw [lQ_mk, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl
  · obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (io g w y.out)
    have e' : lQ y = (io g w y.out : _ ⧸ RamanujanSelberg.KO w N) := by rw [← lQ_mk, QuotientGroup.out_eq']
    rw [e', hκ, iwasawaExponent_conjGLEquiv_mul g w _ _ κ.2, modulus_conjOf]

end ArtinGaloisProofs.SplitOutsideComparison
