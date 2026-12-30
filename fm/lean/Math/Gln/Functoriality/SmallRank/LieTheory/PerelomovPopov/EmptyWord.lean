import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GelfandWords
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.HighestWeightScalars
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.RealGroups.PrincipalSeries.FiniteVectors
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.ArchimedeanChains
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.LeviCentre
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.TwistedDivergence
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.DiagonalBlockSum
section
open Matrix Finset PowerSeries
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.PerelomovPopovSequence
open UnitaryBaseChange UnitaryBaseChange.Wt AutomorphicRepresentationsGL.Loc TwistedTraceFormula.HighestWeightScalars
theorem geo (l : ℂ) : (PowerSeries.mk fun j => l ^ j) * (1 - C l * X) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have e : (PowerSeries.mk fun j => l ^ j) * (1 - C l * X) =
        (PowerSeries.mk fun j => l ^ j) - C l * ((PowerSeries.mk fun j => l ^ j) * X) := by ring
    rw [e, map_sub, coeff_C_mul, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_one]
    simp [pow_succ']
theorem perelomovPopov_polynomial_eq_prod {N : ℕ} (x : Fin N → ℂ) (s : ℂ) :
    ppP (univ.val.map x) s = ∏ i, (1 - C (x i + s) * X) := by
  simp only [ppP, Multiset.map_map, Function.comp_def]; rfl
theorem generatingFunction_perelomovPopov {N : ℕ} (lam : Fin N → ℂ) :
    PerelomovPopovGeneratingIdentity (UnitaryWhittaker.pp lam) (univ.val.map fun j => lam j + ((N : ℂ) - 1) / 2) := by
  set Q : PowerSeries ℂ := ∏ i, (1 - C (lam i + ((N : ℂ) + 1) / 2) * X) *
    PowerSeries.mk fun j => (lam i + ((N : ℂ) - 1) / 2) ^ j with hQ
  have h1 : Q * ∏ i, (1 - C (lam i + ((N : ℂ) - 1) / 2 + 0) * X) =
      ∏ i, (1 - C (lam i + ((N : ℂ) - 1) / 2 + 1) * X) := by
    rw [hQ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_assoc, add_zero, geo, mul_one]
    congr 3; ring
  have h2 : 1 - X * PowerSeries.mk (UnitaryWhittaker.pp lam) = Q := by
    have c0 : constantCoeff Q = 1 := by
      simp [hQ, map_prod]
    ext n
    cases n with
    | zero =>
      simp only [coeff_zero_eq_constantCoeff_apply, c0]; simp
    | succ n =>
      have : coeff (n + 1) (1 : PowerSeries ℂ) = 0 := by simp [coeff_one]
      rw [map_sub, this, mul_comm, coeff_succ_mul_X, coeff_mk, UnitaryWhittaker.pp]
      simp only [Fintype.card_fin, zero_sub, neg_neg, hQ]
  unfold PerelomovPopovGeneratingIdentity
  rw [h2, perelomovPopov_polynomial_eq_prod, perelomovPopov_polynomial_eq_prod, h1]
theorem coeff1 (L : Multiset ℂ) (s : ℂ) : coeff 1 (ppP L s) = -(L.map fun l => l + s).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [ppP, coeff_one]
  | cons l L ih =>
    have e : ppP (l ::ₘ L) s = (1 - C (l + s) * X) * ppP L s := by simp [ppP]
    have c : constantCoeff (ppP L s) = 1 := constantCoeff_ppP L s
    have e2 : (1 - C (l + s) * X) * ppP L s = ppP L s - C (l + s) * (ppP L s * X) := by ring
    rw [e, e2, map_sub, coeff_C_mul, ih, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_mul_X]
    simp [c]; ring
theorem generatingFunction_zero_eq_card {γ : ℕ → ℂ} {L : Multiset ℂ} (h : PerelomovPopovGeneratingIdentity γ L) : γ 0 = (Multiset.card L : ℂ) := by
  have e := congrArg (coeff 1) h
  have e2 : (1 - X * PowerSeries.mk γ) * ppP L 0 = ppP L 0 - (PowerSeries.mk γ * ppP L 0) * X := by ring
  rw [e2, map_sub, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_mul_X, show 0 + 1 = 1 from rfl, coeff1, coeff1,
    coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_ppP] at e
  simp only [add_zero, mul_one, Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
    nsmul_eq_mul] at e
  simp at e
  linear_combination -e
end TwistedTraceFormula.S.PerelomovPopovSequence
end
end
section
open NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.BorelEquivariantFunctions
open UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum UnitaryTraceFormula S
open Complex (I)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem wI_eq_self (i : AutomorphicRepresentationsGL.CP E) : wI (A0 E n) i = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
theorem ix_eq_self (i : AutomorphicRepresentationsGL.CP E) : ix (A0 E n) i = i := by
  have := archIndex_archPlace (A0 E n) i
  rwa [show wI (A0 E n) i = i from wI_eq_self i] at this
theorem sw_eq_self (i : AutomorphicRepresentationsGL.CP E) (g : GL (Fin (n + 1)) ℂ) : sw (A0 E n) i g = g := by
  have : (A0 E n).φ i = AutomorphicRepresentationsGL.coE (wI (A0 E n) i) := by
    rw [show wI (A0 E n) i = i from wI_eq_self i]; rfl
  unfold sw
  rw [if_pos this]
  rfl
theorem jP_eq_jC (d : LatticeDatumChoices E n) (i : AutomorphicRepresentationsGL.CP E) (g : GL (Fin (n + 1)) ℂ) : jP d i g = AutomorphicRepresentationsGL.jC i g := by
  classical
  have e : ∀ a, d.g.j1 a = ((eI (A0 E n) (1 : (A0 E n).I → GL (Fin (n + 1)) ℂ)).symm a, 1) :=
    fun a => Prod.ext rfl (map_one (e0 E (n + 1)))
  show d.g.j1 _ = _
  rw [e]
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) rfl
  · exact absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)
  · refine (sw_eq_self (ix (A0 E n) w) _).trans ?_
    have hx : ix (A0 E n) w = w := ix_eq_self w
    show (1 : GL (Fin (n + 1)) ℂ)⁻¹ * _ * 1 = _
    rw [inv_one, one_mul, mul_one]
    show (Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i g) (ix (A0 E n) w) = _
    rw [hx]
    rfl
end TwistedTraceFormula.S.BorelEquivariantFunctions
end
end
section
open NumberField Matrix
open UnitaryBaseChange UnitaryTraceFormula LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
namespace CentralScalarGelfand
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem cZ (d : LatticeDatumChoices E n) (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ)
    (hs : ∀ (w : AutomorphicRepresentationsGL.CP E) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => F (a * AutomorphicRepresentationsGL.jC w g))
    (hc : ∀ i (h : Bool), ∃ c : ℂ, gelfandInvariantTrace (eH (if h then -Complex.I else Complex.I) (jP d i)) 1 F = c • F)
    (w : AutomorphicRepresentationsGL.CP E) : ∃ c : ℂ, ∀ g, AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC w) 1 F g = c * F g := by
  have e : jP d w = AutomorphicRepresentationsGL.jC w := MonoidHom.ext (BorelEquivariantFunctions.jP_eq_jC d w)
  obtain ⟨c1, h1⟩ := hc w true
  obtain ⟨c2, h2⟩ := hc w false
  rw [e] at h1 h2
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  have z : ∀ s : ℂ, ∀ a c, eH s (AutomorphicRepresentationsGL.jC w) a c (0 : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) = 0 := fun s a c => by
    simp [eH, C.lieD_zero_fun]
  rw [C.gelfandTrace_one (eH _ (AutomorphicRepresentationsGL.jC w)) (z _)] at h1 h2
  refine ⟨c1 + c2, fun g => ?_⟩
  have k1 := congrFun h1 g
  have k2 := congrFun h2 g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eH, Pi.add_apply, C.lieD_eq_lD_at_one (AutomorphicRepresentationsGL.jC w), ← Finset.mul_sum,
    Finset.sum_add_distrib] at k1 k2
  rw [← C.lD_finset_sum (hs w g), ← C.lD_finset_sum (hs w g), ← Finset.smul_sum, C.sum_single] at k1 k2
  rw [C.lieD_eq_lD_at_one]
  linear_combination k1 + k2
open Classical in
theorem scZ {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ} (hR : IsEmpty (AutomorphicRepresentationsGL.RP K)) (F : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)
    (hs : ∀ (w : AutomorphicRepresentationsGL.CP K) (a : AutomorphicRepresentationsGL.GA K (Fin N)), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin N) ℂ => F (a * AutomorphicRepresentationsGL.jC w g))
    (hc : ∀ w : AutomorphicRepresentationsGL.CP K, ∃ c : ℂ, ∀ g, AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC w) 1 F g = c * F g) :
    ∃ κ : ℂ, ∀ (t : ℝ) g, F (g * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = Complex.exp (κ * t) * F g := by
  choose cc hcc using hc
  refine ⟨∑ w, cc w, fun t g => ?_⟩
  let eC' : (AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ) →* AutomorphicRepresentationsGL.GA K (Fin N) := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)
  let xC := GeneralLinearGroup.scalar (Fin N) (Units.mk0 (Complex.exp t) (Complex.exp_ne_zero _))
  have e : AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) = eC' (fun _ => xC) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext w; exact hR.elim w
    · funext w; simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, eC', xC]
    · simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, eC']
  have sc : ∀ w g, F (g * eC' (Pi.mulSingle w xC)) = Complex.exp (cc w * t) * F g := fun w g => by
    rw [← C.ode (AutomorphicRepresentationsGL.jC w) F (hs w) (cc w) (hcc w) g t, C.sC_eq]; rfl
  rw [e, C.prod_step eC' F xC cc t sc]
theorem noReal (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
end CentralScalarGelfand
theorem regZ : S.SplitCentreActsByCharacter := fun E _ _ n d F _ hs hc =>
  CentralScalarGelfand.scZ (CentralScalarGelfand.noReal E) F hs (CentralScalarGelfand.cZ d F hs hc)
end TwistedTraceFormula.S
end
end
section
open NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
open Complex (I)
theorem S.prinNe : S.PrincipalSeriesNonzero := BorelEquivariantFunctions.exists_mem_principalSeries_ne_zero
open Classical in
theorem S.jLink : S.EmbeddingMatchesPlaceIndex := by
  intro E _ _ n d τ
  have hc : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  refine ⟨⟨InfinitePlace.mk τ, hc⟩, hc, InfinitePlace.embedding_mk_eq τ, fun F hF => ?_⟩
  have e : jP d ⟨InfinitePlace.mk τ, hc⟩ = AutomorphicRepresentationsGL.jC ⟨InfinitePlace.mk τ, hc⟩ := MonoidHom.ext (BorelEquivariantFunctions.jP_eq_jC d _)
  have h0 : (A0 E n).φ ⟨InfinitePlace.mk τ, hc⟩ = (InfinitePlace.mk τ).embedding := rfl
  have hs : (if (InfinitePlace.mk τ).embedding = τ then -I else I) = if τ = (InfinitePlace.mk τ).embedding then -I else I := by
    by_cases h : τ = (InfinitePlace.mk τ).embedding
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [e, h0, hs]
  exact ⟨fun a => BorelEquivariantFunctions.smoothG_complexPlace_of_uniform_moderate_growth _ hF a, fun k => rfl⟩
end TwistedTraceFormula
end
end
section
open Matrix Finset
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
def CWGenR : Prop := ∀ (N d : ℕ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (a : Fin N → ℤ) (hw : DefiniteUnitaryGroup.IsHighestWeightRep a ξ),
  S.PerelomovPopovGeneratingIdentity (fun k => if k = 0 then (N : ℂ) else cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem hw) true false k)
    (Finset.univ.val.map fun j => -((a j : ℂ) + AutomorphicRepresentationsGL.rhoB N j) + ((N : ℂ) - 1) / 2) ∧
  S.PerelomovPopovGeneratingIdentity (fun k => if k = 0 then (N : ℂ) else cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem hw) false false k)
    (Finset.univ.val.map fun j => ((a j : ℂ) + AutomorphicRepresentationsGL.rhoB N j) + ((N : ℂ) - 1) / 2)
namespace PerelomovPopovSequence
open UnitaryBaseChange UnitaryBaseChange.Wt AutomorphicRepresentationsGL.Loc TwistedTraceFormula.HighestWeightScalars
variable {N d : ℕ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {a : Fin N → ℤ}
theorem d_pos (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : Nonempty (Fin d × Fin d) := by
  obtain ⟨-, -, v, v0, -⟩ := h
  obtain ⟨i, -⟩ := Function.ne_iff.1 v0
  exact ⟨(i, i)⟩
theorem gelfandScalar_eq_of_acts_by_scalar (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (b : Bool) (k : ℕ) (c : ℂ) (hc : ∀ M, gelfandInvariant₂ (CoefficientMatrixAction h) b false k M = c • M) :
    cW (generalLinearCoefficientSystem h) b false k = c := by
  have := d_pos h
  have c0 : (Fintype.card (Fin d × Fin d) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [cW]
  refine (congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M.trace / (Fintype.card (Fin d × Fin d) : ℂ)) (hc 1)).trans ?_
  simp only [trace_smul, trace_one, smul_eq_mul]
  exact mul_div_cancel_right₀ _ c0
theorem cW_zero_eq_one (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (b : Bool) : cW (generalLinearCoefficientSystem h) b false 0 = 1 :=
  gelfandScalar_eq_of_acts_by_scalar h b 0 1 fun M => by simp [gelfandInvariant₂]
theorem tr_alg {ι B C : Type} [Fintype ι] [DecidableEq ι] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]
    (κ : B →ₐ[ℂ] C) (A : Matrix ι ι B) (m : ℕ) : ((A.map κ) ^ m).trace = κ ((A ^ m).trace) := by
  rw [show A.map κ = A.map (κ : B →+* C) from rfl, tr_map]
  rfl
theorem trY (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (m : ℕ) :
    (((DualDerivMatrix ξ).map q1) ^ m).trace = q1 (UnitaryWhittaker.pp (fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB N i)) m • 1) := by
  rw [tr_alg]
  exact congrArg _ (trace_pow_dual_gelfand_invariant h m)
theorem neg_transpose_eq_map (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) : -(DualDerivMatrix ξ)ᵀ = (OppositeTranspose (MatrixUnitDerivativeMatrix ξ)).map (psi (Fin d)) := by
  ext1 x y
  simp [DualDerivMatrix, Ps_ap, psi_ap, MatrixUnitDerivativeMatrix]
theorem trF (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (m : ℕ) :
    ((-(DualDerivMatrix ξ)ᵀ) ^ m).trace = UnitaryWhittaker.pp (fun i => (a i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) m • 1 := by
  rw [neg_transpose_eq_map, tr_map, ← Ps_pow, Ps_tr, val_self h m, psi_ap]
  simp
theorem trace_pow_eq_perelomovPopov (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (m : ℕ) :
    (((-(DualDerivMatrix ξ)ᵀ).map q2) ^ m).trace = q2 (UnitaryWhittaker.pp (fun i => (a i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) m • 1) := by
  rw [tr_alg]
  exact congrArg _ (trF h m)
theorem cW_holomorphic_succ (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (n : ℕ) :
    cW (generalLinearCoefficientSystem h) true false (n + 1) = UnitaryWhittaker.pp (fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB N i)) (n + 1) :=
  gelfandScalar_eq_of_acts_by_scalar h true _ _ fun M => by
    rw [(GelfandInvariantAction₂.gelfandInvariant_eq_trace_pow (CoefficientMatrixAction h) true _ (hp_true h) n M).1, trY (isHW_xiU h)]
    simp [map_smul]
theorem cW_antiholomorphic_succ (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (n : ℕ) :
    cW (generalLinearCoefficientSystem h) false false (n + 1) = UnitaryWhittaker.pp (fun i => (a i : ℂ) + AutomorphicRepresentationsGL.rhoB N i) (n + 1) :=
  gelfandScalar_eq_of_acts_by_scalar h false _ _ fun M => by
    rw [(GelfandInvariantAction₂.gelfandInvariant_eq_trace_pow (CoefficientMatrixAction h) false _ (hp_false h) n M).1, trace_pow_eq_perelomovPopov (isHW_xiU h)]
    simp [map_smul]
theorem repl {γ γ' : ℕ → ℂ} {L : Multiset ℂ} (h : PerelomovPopovGeneratingIdentity γ L) (h0 : γ' 0 = γ 0) (hs : ∀ n, γ' (n + 1) = γ (n + 1)) :
    PerelomovPopovGeneratingIdentity γ' L := by
  have : γ' = γ := by
    funext k; cases k with
    | zero => exact h0
    | succ n => exact hs n
  rw [this]; exact h
end PerelomovPopovSequence
open PerelomovPopovSequence in
theorem cWGenR : CWGenR := fun N d ξ a hw => by
  have g1 := generatingFunction_perelomovPopov fun j => -((a j : ℂ) + AutomorphicRepresentationsGL.rhoB N j)
  have g2 := generatingFunction_perelomovPopov fun j => (a j : ℂ) + AutomorphicRepresentationsGL.rhoB N j
  refine ⟨repl g1 ?_ fun n => ?_, repl g2 ?_ fun n => ?_⟩
  · exact (if_pos rfl).trans (by rw [generatingFunction_zero_eq_card g1]; simp)
  · exact (if_neg n.succ_ne_zero).trans (cW_holomorphic_succ hw n)
  · exact (if_pos rfl).trans (by rw [generatingFunction_zero_eq_card g2]; simp)
  · exact (if_neg n.succ_ne_zero).trans (cW_antiholomorphic_succ hw n)
open PerelomovPopovSequence in
theorem not_cWGen : ¬ S.DualWeightGelfandInvariants := fun H => by
  have g := generatingFunction_zero_eq_card (H 2 1 1 0 (UnitarySimilitudeShimura.HeckePolynomialTransfer.isHighestWeight_zero 2)).1
  rw [cW_zero_eq_one] at g
  simp at g
end TwistedTraceFormula.S
end
end
section
open Finset NumberField
open scoped NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
open Complex (I)
namespace S.PerelomovPopovSeries
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
def x0 (l : AlgebraicWeight₂ (A0 E n)) (τ : E →+* ℂ) : Fin (n + 1) → ℂ :=
  fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + (((n + 1 : ℕ) : ℂ) - 1) / 2
theorem rho_rev (j : Fin (n + 1)) : AutomorphicRepresentationsGL.rhoB (n + 1) j.rev = -AutomorphicRepresentationsGL.rhoB (n + 1) j := by
  have h : ((j.rev : ℕ) : ℂ) = (n : ℂ) - (j : ℕ) := by
    rw [Fin.val_rev]
    have : n + 1 - ((j : ℕ) + 1) = n - j := by omega
    rw [this, Nat.cast_sub (by omega)]
  simp only [AutomorphicRepresentationsGL.rhoB, h]
  push_cast; ring
open Classical in
theorem scalar_sequence_eq_ite_cW (l : AlgebraicWeight₂ (A0 E n)) (τ : E →+* ℂ) (i : (A0 E n).I)
    (hφ : (A0 E n).φ i = τ ∨ (A0 E n).φ i = ComplexEmbedding.conjugate τ) :
    PerelomovPopovSequence₂ (univ.val.map (x0 l τ)) = fun k => if k = 0 then ((n + 1 : ℕ) : ℂ) else
      cW (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (decide ((A0 E n).φ i = τ)) false k := by
  refine generatingIdentity_unique (generatingIdentity_generatingSeries _) ?_
  by_cases h : (A0 E n).φ i = τ
  · rw [decide_eq_true h]
    have e : x0 l τ = fun j => -((l.a ((A0 E n).φ i) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + (((n + 1 : ℕ) : ℂ) - 1) / 2 := by
      rw [h]; rfl
    rw [e]
    exact (cWGenR _ _ _ _ (l.hw i)).1
  · rw [decide_eq_false h]
    have hc := hφ.resolve_left h
    have e : univ.val.map (x0 l τ) = univ.val.map fun j =>
        ((l.a ((A0 E n).φ i) j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + (((n + 1 : ℕ) : ℂ) - 1) / 2 := by
      conv_lhs => rw [← Multiset.map_univ_val_equiv (Fin.revPerm (n := n + 1)), Multiset.map_map]
      congr 1; funext j
      simp only [Function.comp_def, x0, Fin.revPerm_apply, rho_rev, hc, l.cj]
      push_cast; ring
    rw [e]
    exact (cWGenR _ _ _ _ (l.hw i)).2
end S.PerelomovPopovSeries
open S.PerelomovPopovSeries in
open Classical in
theorem S.infNear_of (ho : RealComplexGeneralLinearLieAction) (hP : GelfandTracePolynomial) (hN : PrincipalSeriesNonzero) (hJ : EmbeddingMatchesPlaceIndex) : S.InfNear := by
  intro E _ _ n d l J dg hlev η hη
  choose ρτ hρτ0 hρτ using fun τ : E →+* ℂ => near (x0 l τ) hη
  obtain ⟨ρ, hρ0, hρle⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ, ρ ≤ ρτ τ := by
    rcases isEmpty_or_nonempty (E →+* ℂ) with h | h
    · exact ⟨1, one_pos, fun τ => (h.false τ).elim⟩
    · obtain ⟨t, ht⟩ := Finite.exists_min ρτ
      exact ⟨ρτ t, hρτ0 t, ht⟩
  refine ⟨ρ, hρ0, fun F hH hU hK hg => ?_⟩
  have main : ∀ τ : E →+* ℂ, ∃ L : Multiset ℂ, HasGelfandEigenvalues F τ L ∧ ∃ x : Fin (n + 1) → ℂ, L = univ.val.map x ∧
      ∀ j, ‖x j + ((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j)‖ ≤ η := by
    intro τ
    obtain ⟨i, hc, hφ, hF⟩ := hJ E n d τ
    obtain ⟨hsm, hgt⟩ := hF F hU
    have hs_eq : (if decide ((A0 E n).φ i = τ) = true then -I else I) = (if (A0 E n).φ i = τ then -I else I) := by
      simp only [decide_eq_true_eq]
    have hg' := hg i (decide ((A0 E n).φ i = τ))
    rw [hs_eq] at hg'
    choose gg hgg using hg'
    obtain ⟨g', hg'def⟩ : ∃ g' : ℕ → ℂ, g' = fun k => if hk : k < n + 2 ∧ k ≠ 0 then
      gg ⟨k, hk.1⟩ (fun h => hk.2 (congrArg Fin.val h)) else ((n + 1 : ℕ) : ℂ) := ⟨_, rfl⟩
    have hg0 : g' 0 = ((n + 1 : ℕ) : ℂ) := by rw [hg'def]; exact dif_neg fun h => h.2 rfl
    have hgk : ∀ (k : Fin (n + 2)) (hk : k ≠ 0), g' k = gg k hk := fun k hk => by
      have h1 : (k : ℕ) < n + 2 ∧ (k : ℕ) ≠ 0 := ⟨k.2, fun h => hk (Fin.ext h)⟩
      rw [hg'def]; exact dif_pos h1
    obtain ⟨x, hx⟩ := surj hg0
    have eig : ∀ k : Fin (n + 1 + 1), gelfandInvariantTrace (eH (if (A0 E n).φ i = τ then -I else I) (jP d i)) k F =
        PerelomovPopovSequence₂ (univ.val.map x) k • F := fun k => by
      by_cases hk : k = 0
      · subst hk
        simp only [Fin.val_zero]
        rw [gelfandInvariantTrace_zero, generatingSeries_zero]; simp
      · rw [hx k (Nat.lt_succ_iff.1 k.2), hgk k hk]
        exact (hgg k hk).1
    have ae := archEigen_of_gelfandTrace ho hP hN F τ hc (jP d i) _ (by split_ifs <;> simp) hsm hgt x eig
    obtain ⟨σ, hσ⟩ := hρτ τ x fun k hk => by
      rw [scalar_sequence_eq_ite_cW l τ i hφ]
      by_cases h0 : k = 0
      · subst h0
        rw [hx 0 hk, hg0]
        simpa using (hρ0.le.trans (hρle τ))
      · have hk2 : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 2)) ≠ 0 := fun h => h0 (congrArg Fin.val h)
        have := (hgg _ hk2).2
        rw [← hgk _ hk2] at this
        simp only [if_neg h0]
        rw [hx k hk]
        exact this.trans (hρle τ)
    refine ⟨_, ae, fun j => x (σ j) - (((n + 1 : ℕ) : ℂ) - 1) / 2, ?_, fun j => ?_⟩
    · conv_lhs => rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
      rfl
    · have := hσ j
      have e : x (σ j) - (((n + 1 : ℕ) : ℂ) - 1) / 2 + ((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) = x (σ j) - x0 l τ j := by
        simp only [x0]; ring
      rw [e]; exact this
  choose lam h1 h2 using main
  exact ⟨lam, h1, h2⟩
end TwistedTraceFormula
end
end
section
namespace TwistedTraceFormula
theorem S.infNear : S.InfNear := S.infNear_of S.opsRC S.gtrPoly S.prinNe S.jLink
end TwistedTraceFormula
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
theorem S.regD : S.EigencochainComplexPlaceSmoothness := by
  intro E _ _ n d l J V μ Q zQ x' G H R hx p w a
  have := H.haar
  have hQ := H.qz.1 w
  have e : ∀ g, AutomorphicRepresentationsGL.jC w g = jP d w g := fun g => (BorelEquivariantFunctions.jP_eq_jC d w g).symm
  have cH : ContinuousMul d.g.H := by have := d.g.lg; infer_instance
  let f : CochainIndex (n + 1) (Fin (l.d w) × Fin (l.d w)) → GC (n + 1) → ℂ := fun q y =>
    G (a * jP d w y) (Function.update p w q)
  have fc : ∀ q, Continuous (f q) := fun q =>
    (R.cont _).comp (continuous_const.mul (PlacewiseOperatorProducts.continuous_jP_at_place d w))
  have cs : ∀ q, HasCompactSupport fun x => Q w x (p w) q := fun q =>
    show HasCompactSupport ((fun M : CochainMatrix (n + 1) (Fin (l.d w) × Fin (l.d w)) => M (p w) q) ∘ Q w) from hQ.cs.comp_left rfl
  have key : ∀ g, G (a * AutomorphicRepresentationsGL.jC w g) p =
      (x' (Sum.inr (Sum.inl w)))⁻¹ * ∑ q, ∫ x, Q w x (p w) q * f q (g * x) ∂μ := fun g => by
    have E' : ∫ x, ∑ q, Q w x (p w) q * G ((a * AutomorphicRepresentationsGL.jC w g) * jP d w x) (Function.update p w q) ∂μ =
        x' (Sum.inr (Sum.inl w)) * G (a * AutomorphicRepresentationsGL.jC w g) p := R.eig (Sum.inr (Sum.inl w)) (a * AutomorphicRepresentationsGL.jC w g) p
    have e2 : ∀ x q, G ((a * AutomorphicRepresentationsGL.jC w g) * jP d w x) (Function.update p w q) = f q (g * x) := fun x q => by
      simp only [f, e, map_mul, mul_assoc]
    simp only [e2] at E'
    rw [integral_finsetSum _ fun q _ => SmoothKernelConvolution.conv_int (hQ.sm _ _) (cs q) (fc q) g] at E'
    rw [E', inv_mul_cancel_left₀ (hx w)]
  have sm : AutomorphicRepresentationsGL.SmoothG fun g => ∑ q, ∫ x, Q w x (p w) q * f q (g * x) ∂μ :=
    SmoothKernelConvolution.smoothG_finset_sum₂ _ fun q => SmoothKernelConvolution.conv_smooth (hQ.sm _ _) (cs q) (fc q)
  have e3 : (fun g : GL (Fin (n + 1)) ℂ => G (a * AutomorphicRepresentationsGL.jC w g) p) = (x' (Sum.inr (Sum.inl w)))⁻¹ •
      fun g => ∑ q, ∫ x, Q w x (p w) q * f q (g * x) ∂μ := funext fun g => by
    rw [key g]; rfl
  rw [e3]
  exact AutomorphicRepresentationsGL.Loc.smoothG_smul _ sm
end TwistedTraceFormula
end
end
