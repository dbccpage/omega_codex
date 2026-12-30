import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.CompactInvariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.EllipticWhittakerLocal

section loc
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem out_smul (w : RamanujanSelberg.Pl K) (κ : GL (Fin N) (w.adicCompletion K)) (hκ : κ ∈ RamanujanSelberg.KO w N)
    (F : GL (Fin N) (w.adicCompletion K) → ℂ) (hF : ∀ y κ', κ' ∈ RamanujanSelberg.KO w N → F (y * κ') = F y)
    (x : GL (Fin N) (w.adicCompletion K)) (h : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N) :
    F (x * κ * h.out) = F (x * (κ • h).out) := by
  have e : κ • h = ((κ * h.out : GL (Fin N) (w.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO w N) := by
    conv_lhs => rw [← QuotientGroup.out_eq' h]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  obtain ⟨κ', hκ'⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (κ * h.out)
  rw [e, hκ', ← mul_assoc, ← mul_assoc, hF _ _ κ'.2]

theorem localHecke_mul_right_of_mem_KO (w : RamanujanSelberg.Pl K) (p : GL (Fin N) (w.adicCompletion K)) (F : GL (Fin N) (w.adicCompletion K) → ℂ)
    (hF : ∀ y κ', κ' ∈ RamanujanSelberg.KO w N → F (y * κ') = F y) (x κ : GL (Fin N) (w.adicCompletion K))
    (hκ : κ ∈ RamanujanSelberg.KO w N) : hkLoc w p F (x * κ) = hkLoc w p F x := by
  unfold hkLoc
  refine finsum_mem_eq_of_bijOn (fun h => κ • h) ⟨?_, ?_, ?_⟩ fun h _ => out_smul w κ hκ F hF x h
  · rintro _ ⟨k, rfl⟩
    refine ⟨⟨κ * k.1, mul_mem hκ k.2⟩, ?_⟩
    show ((κ * k.1 * p : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N) = κ • ((k.1 * p : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
  · intro a _ b _ hab
    exact MulAction.injective κ hab
  · rintro _ ⟨k, rfl⟩
    refine ⟨((κ⁻¹ * k.1 * p : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N), ⟨⟨κ⁻¹ * k.1, mul_mem (inv_mem hκ) k.2⟩, rfl⟩, ?_⟩
    show κ • ((κ⁻¹ * k.1 * p : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N) = ((k.1 * p : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

end loc

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem orbit_sum (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (p : GL (Fin N) (w.adicCompletion k))
    (F : GL (Fin N) (w.adicCompletion k) → ℂ) (hF : ∀ y κ', κ' ∈ RamanujanSelberg.KO w N → F (y * κ') = F y) :
    ∑ᶠ (h : GL (Fin N) ((conjOf w).adicCompletion k) ⧸ RamanujanSelberg.KO (conjOf w) N)
      (_ : h ∈ MulAction.orbit (RamanujanSelberg.KO (conjOf w) N)
        (((io g w).symm p : GL (Fin N) _) : GL (Fin N) _ ⧸ RamanujanSelberg.KO (conjOf w) N)), F (io g w h.out) =
    ∑ᶠ (h : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)
      (_ : h ∈ MulAction.orbit (RamanujanSelberg.KO w N) ((p : GL (Fin N) _) : GL (Fin N) _ ⧸ RamanujanSelberg.KO w N)), F h.out := by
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
    show _ = lQ ((κ.1 * (io g w).symm p : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO (conjOf w) N)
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
    refine ⟨(((io g w).symm κ.1 * (io g w).symm p : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO (conjOf w) N),
      ⟨⟨_, io_symm_mem_KO g w κ.2⟩, rfl⟩, ?_⟩
    rw [lQ_mk, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl
  · obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (io g w y.out)
    have e' : lQ y = (io g w y.out : _ ⧸ RamanujanSelberg.KO w N) := by rw [← lQ_mk, QuotientGroup.out_eq']
    rw [e', hκ, hF _ _ κ.2]

end ArtinGaloisProofs.SplitOutsideComparison
