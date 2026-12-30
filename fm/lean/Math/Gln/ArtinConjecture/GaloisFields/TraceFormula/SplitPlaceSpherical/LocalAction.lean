import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.ConjugationValuation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

section q
variable {K : Type} [Field K] [NumberField K]

theorem vle' (w : RamanujanSelberg.Pl K) (x y : w.adicCompletion K) : Valued.v x ≤ Valued.v y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_le_coe]
  exact ((WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).le_iff_le).symm

theorem val_q_le (w : RamanujanSelberg.Pl K) :
    Valued.v (((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion K)) ≤ WithZero.exp (-1) := by
  have hm : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 K) ∈ w.asIdeal := Ideal.absNorm_mem _
  have h1 := (w.intValuation_le_pow_iff_mem ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 K) 1).2 (by rwa [pow_one])
  have h2 := w.valuedAdicCompletion_eq_valuation (K := K) ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 K)
  rw [HeightOneSpectrum.valuation_of_algebraMap] at h2
  simp only [map_natCast] at h2
  rw [h2]
  simpa using h1

theorem norm_q_le (w : RamanujanSelberg.Pl K) :
    ‖((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion K)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := by
  rw [FinitePlace.norm_def]
  have hm := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone (val_q_le w)
  rw [WithZeroMulInt.toNNReal_neg_apply _ (WithZero.exp_ne_zero)] at hm
  have e : (WithZero.unzero (WithZero.exp_ne_zero (a := (-1 : ℤ)))).toAdd = -1 := rfl
  rw [e, zpow_neg_one] at hm
  exact_mod_cast hm

theorem norm_absNorm_pow_le_rpow_neg (w : RamanujanSelberg.Pl K) (a : ℕ) :
    ‖(((Ideal.absNorm w.asIdeal ^ a : ℕ)) : w.adicCompletion K)‖ ≤
      ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(a : ℝ)) := by
  rw [Nat.cast_pow, norm_pow, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_q_le w) a

end q

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

def io (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : GL (Fin N) ((conjOf w).adicCompletion k) ≃* GL (Fin N) (w.adicCompletion k) where
  toFun := ArtinGaloisProofs.SatakeAutomorphismTransport.lT (E g.c g.hc w)
  invFun := ArtinGaloisProofs.SatakeAutomorphismTransport.lT (E g.c g.hc w).symm
  left_inv x := ArtinGaloisProofs.SatakeAutomorphismTransport.localGLMap_symm_apply _ x
  right_inv x := ArtinGaloisProofs.SatakeAutomorphismTransport.localGLMap_apply_symm _ x
  map_mul' := map_mul _

theorem conjGLEquiv_val_apply (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x : GL (Fin N) ((conjOf w).adicCompletion k)) (i j : Fin N) :
    (io g w x).val i j = E g.c g.hc w (x.val i j) := rfl

theorem io_symm_val_apply (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) (i j : Fin N) :
    ((io g w).symm x).val i j = (E g.c g.hc w).symm (x.val i j) := rfl

theorem io_val_eq_map (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x : GL (Fin N) ((conjOf w).adicCompletion k)) :
    (io g w x).val = x.val.map (E g.c g.hc w) := rfl

theorem io_symm_val_eq_map (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) :
    ((io g w).symm x).val = x.val.map (E g.c g.hc w).symm := rfl

theorem cpt_bar_w (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.G k N) : cpt w (g.bar x) = io g w (cpt (conjOf w) x) :=
  Units.ext (Matrix.ext fun i j => c_w' g.c g.hc w (x.val i j))

theorem localComponent_conjOf_bar (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x : RamanujanSelberg.G k N) :
    cpt (conjOf w) (g.bar x) = (io g w).symm (cpt w x) :=
  Units.ext (Matrix.ext fun i j => c_wb' g.c g.hc w (x.val i j))

theorem io_mem_KO (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) {x : GL (Fin N) ((conjOf w).adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO (conjOf w) N) :
    io g w x ∈ RamanujanSelberg.KO w N := ArtinGaloisProofs.SatakeAutomorphismTransport.localGLMap_mem_KO (val_E g.c g.hc w) hx

theorem io_symm_mem_KO (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) {x : GL (Fin N) (w.adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO w N) :
    (io g w).symm x ∈ RamanujanSelberg.KO (conjOf w) N := ArtinGaloisProofs.SatakeAutomorphismTransport.localGLMap_mem_KO (valued_conjEquiv_symm g.c g.hc w) hx

theorem localComponent_conjOf_eq_of_inS (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) :
    cpt (conjOf w) s = (io g w).symm (cpt w s)⁻¹ := by
  have := congrArg (cpt (conjOf w)) hs
  rw [map_mul, map_one, localComponent_conjOf_bar] at this
  rw [map_inv]
  exact eq_inv_of_mul_eq_one_left this

theorem act_w (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (s U : RamanujanSelberg.G k N) :
    cpt w (g.act s U) = (cpt w U)⁻¹ * cpt w s * io g w (cpt (conjOf w) U) := by
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt, cpt_bar_w]

theorem localComponent_conjOf_act (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (s U : RamanujanSelberg.G k N) :
    cpt (conjOf w) (g.act s U) = (cpt (conjOf w) U)⁻¹ * cpt (conjOf w) s * (io g w).symm (cpt w U) := by
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.act_cpt, localComponent_conjOf_bar]

end ArtinGaloisProofs.SplitOutsideComparison
