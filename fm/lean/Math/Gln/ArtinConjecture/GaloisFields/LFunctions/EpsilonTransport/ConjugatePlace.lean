import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonTransport.Measures
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LocalEquationTransport
open ArtinGaloisProofs.ConjugateCompletionIso

theorem toNNReal_congr₂ {a b : NNReal} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a = b) (z : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal ha z = WithZeroMulInt.toNNReal hb z := by
  subst hab; rfl

section cm
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem val_alg (v : RamanujanSelberg.Pl k) (a : k) :
    Valued.v (algebraMap k (v.adicCompletion k) a) = v.valuation k a := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

theorem val_k (w : RamanujanSelberg.Pl k) (a : k) :
    Valued.v (E w (algebraMap k _ a)) = Valued.v (algebraMap k ((ArtinGalois.PW.conjOf w).adicCompletion k) a) := by
  rw [E_alg]
  rw [val_alg, val_alg]
  have := ArtinGaloisProofs.LatticePermutationAction.val_map (cc (k := k)) w a
  rw [conjOf_eq_plc_cc]
  exact this

theorem absNorm_eq_absNorm_conjOf (w : RamanujanSelberg.Pl k) : (Ideal.absNorm w.asIdeal : NNReal) = (Ideal.absNorm (ArtinGalois.PW.conjOf w).asIdeal : NNReal) := by
  rw [ArtinGaloisProofs.g1true.absNorm_conjOf]

theorem norm_k (w : RamanujanSelberg.Pl k) (a : k) :
    ‖E w (algebraMap k _ a)‖ = ‖algebraMap k ((ArtinGalois.PW.conjOf w).adicCompletion k) a‖ := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, val_k]
  congr 1
  exact toNNReal_congr₂ _ _ (absNorm_eq_absNorm_conjOf w) _

theorem norm_all (w : RamanujanSelberg.Pl k) (z : (ArtinGalois.PW.conjOf w).adicCompletion k) : ‖E w z‖ = ‖z‖ :=
  (HeightOneSpectrum.denseRange_algebraMap (K := k) (v := ArtinGalois.PW.conjOf w)).induction_on z
    (isClosed_eq (continuous_norm.comp (E_cont w)) continuous_norm) (norm_k w)

theorem val_all (w : RamanujanSelberg.Pl k) (z : (ArtinGalois.PW.conjOf w).adicCompletion k) : Valued.v (E w z) = Valued.v z := by
  have h1 := norm_all w z
  rw [FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_inj,
    ← toNNReal_congr₂ (HeightOneSpectrum.absNorm_ne_zero w) (HeightOneSpectrum.absNorm_ne_zero _) (absNorm_eq_absNorm_conjOf w)] at h1
  exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).injective h1

theorem good_conjugateCompletionEquiv (w : RamanujanSelberg.Pl k) : Good (x := LocalCorrespondence.lf w) (y := LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) (E w) where
  c := E_cont w
  cs := E_symm_cont w
  n := norm_all w
  v := val_all w
  q := by
    show Ideal.absNorm w.asIdeal = Ideal.absNorm (ArtinGalois.PW.conjOf w).asIdeal
    exact (ArtinGaloisProofs.g1true.absNorm_conjOf w).symm
end cm
end ArtinGaloisProofs.LocalEquationTransport
