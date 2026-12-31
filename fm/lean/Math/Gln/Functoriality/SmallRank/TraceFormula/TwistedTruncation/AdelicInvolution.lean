import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviCovering
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.PluckerVector
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
section
open NumberField Matrix Module
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open UnitaryLift (stU outerInvolution_mul outerInvolution_one outerInvolution_inv outerInvolution_outerInvolution outerInvolution_apply outerInvolution_inv_apply)
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
theorem reverseIndices_val {R : Type} [CommRing R] (g : GL (Fin N) R) (a b) : (rvG N R g).val a b = g.val a.rev b.rev := by
  simp [rvG, reindexAlgEquiv, Fin.revPerm]
theorem reverseIndices_star_inv {A : Type} [CommRing A] [StarRing A] (g : GL (Fin N) A) : rvG N A (star g)⁻¹ = stU g := by
  refine Units.ext ?_
  ext a b
  rw [reverseIndices_val, outerInvolution_apply, Units.coe_star_inv]
  simp
theorem adelicInvolution_eq_revStarInv (x : AdelicGeneralLinear E N) : thJ x = ((fun w => stU (x.1.1 w), fun w => stU (x.1.2 w)), stU x.2) := by
  simp only [thJ, reverseIndices_star_inv]
theorem localInvolution_eq_revStarInv (g : GC N) : TwistedTraceFormula.thJ g = stU g := by
  refine Units.ext ?_
  ext a b
  rw [outerInvolution_apply]
  show (rvE ((SymmetricComplexGL N).θ g)).val a b = _
  show (rvG N ℂ (UnitaryBaseChange.Sy.cartanInvolutionGL g)).val a b = _
  rw [reverseIndices_val, UnitaryBaseChange.Sy.cTu_val]
  simp [conjTranspose_apply]
theorem adelicInvolution_mul (x y : AdelicGeneralLinear E N) : thJ (x * y) = thJ x * thJ y := by
  simp only [adelicInvolution_eq_revStarInv]
  refine Prod.ext (Prod.ext (funext fun w => outerInvolution_mul _ _) (funext fun w => outerInvolution_mul _ _)) (outerInvolution_mul _ _)
theorem adelicInvolution_one : thJ (1 : AdelicGeneralLinear E N) = 1 := by
  simp only [adelicInvolution_eq_revStarInv]
  refine Prod.ext (Prod.ext (funext fun w => outerInvolution_one) (funext fun w => outerInvolution_one)) outerInvolution_one
theorem adelicInvolution_inv (x : AdelicGeneralLinear E N) : thJ x⁻¹ = (thJ x)⁻¹ := by
  simp only [adelicInvolution_eq_revStarInv]
  refine Prod.ext (Prod.ext (funext fun w => outerInvolution_inv _) (funext fun w => outerInvolution_inv _)) (outerInvolution_inv _)
theorem adelicInvolution_adelicInvolution (x : AdelicGeneralLinear E N) : thJ (thJ x) = x := by
  simp only [adelicInvolution_eq_revStarInv]
  refine Prod.ext (Prod.ext (funext fun w => outerInvolution_outerInvolution _) (funext fun w => outerInvolution_outerInvolution _)) (outerInvolution_outerInvolution _)
theorem continuous_adelicInvolution : Continuous (thJ : AdelicGeneralLinear E N → AdelicGeneralLinear E N) := by
  have : (thJ : AdelicGeneralLinear E N → AdelicGeneralLinear E N) = fun x => ((fun w => stU (x.1.1 w), fun w => stU (x.1.2 w)), stU x.2) :=
    funext adelicInvolution_eq_revStarInv
  rw [this]
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)) ?_
  · exact UnitaryLift.continuous_outerInvolution.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
  · exact UnitaryLift.continuous_outerInvolution.comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))
  · exact UnitaryLift.continuous_outerInvolution.comp continuous_snd
theorem blockDiagonal_revStarInv {A : Type} [CommRing A] [StarRing A] (hI : IsThetaStableBreakSet N I) {g : GL (Fin N) A} (h : isBlockDiagonalFor I g.val) : isBlockDiagonalFor I (stU g).val :=
  fun a b e => by
    rw [outerInvolution_apply, blockDiagonal_inv₂ h b.rev a.rev fun e' => e ?_, star_zero]
    simpa using (blockIndex_rev_eq hI e').symm
theorem adelicInvolution_mem_adelicLevi (hI : IsThetaStableBreakSet N I) {x : AdelicGeneralLinear E N} (h : x ∈ AdelicLevi₂ E I) : thJ x ∈ AdelicLevi₂ E I := by
  have h' := mem_adelicLevi.1 h
  rw [adelicInvolution_eq_revStarInv]
  exact mem_adelicLevi.2 ⟨fun w => blockDiagonal_revStarInv hI (h'.1 w), fun w => blockDiagonal_revStarInv hI (h'.2.1 w), blockDiagonal_revStarInv hI h'.2.2⟩
theorem adelicInvolution_complexPlaceInclusion (w : AutomorphicRepresentationsGL.CP E) (g : GC N) : thJ (AutomorphicRepresentationsGL.jC w g) = AutomorphicRepresentationsGL.jC w (stU g) := by
  classical
  rw [adelicInvolution_eq_revStarInv]
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)) ?_
  · simp [AutomorphicRepresentationsGL.jC]
  · by_cases e : w' = w
    · subst e; simp [AutomorphicRepresentationsGL.jC]
    · simp [AutomorphicRepresentationsGL.jC, e]
  · simp [AutomorphicRepresentationsGL.jC]
theorem complexEmbedding_star (w : AutomorphicRepresentationsGL.CP E) (e : E) : AutomorphicRepresentationsGL.coE w (star e) = star (AutomorphicRepresentationsGL.coE w e) :=
  IsCMField.complexEmbedding_complexConj E (AutomorphicRepresentationsGL.coE w) e
theorem star_alg (e : E) : algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star e) = star (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) e) :=
  ((UnitaryLift.cA E).ext e).symm
theorem no_real (w : AutomorphicRepresentationsGL.RP E) : False :=
  (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2
theorem adelicInvolution_rational (γ : GL (Fin N) E) : thJ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (stU γ) := by
  rw [adelicInvolution_eq_revStarInv]
  exact Prod.ext (Prod.ext (funext fun w => (no_real w).elim) (funext fun w => (UnitaryLift.map_outerInvolution (AutomorphicRepresentationsGL.coE w) (complexEmbedding_star w) γ).symm))
    (UnitaryLift.map_outerInvolution (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) star_alg γ).symm
theorem revStarInv_mem_rationalLevi (hI : IsThetaStableBreakSet N I) {γ : GL (Fin N) E} (h : γ ∈ RationalLevi E I) : stU γ ∈ RationalLevi E I :=
  mem_rationalLevi.2 (blockDiagonal_revStarInv hI (mem_rationalLevi.1 h))
theorem sc_val {A : Type} [Field A] (c : Aˣ) : (c • (1 : GL (Fin N) A)).val = c.val • (1 : Matrix (Fin N) (Fin N) A) := rfl
theorem sc_inv {A : Type} [Field A] (u : Aˣ) : (u • (1 : GL (Fin N) A))⁻¹ = u⁻¹ • 1 := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul, sc_val, sc_val]
  simp [smul_smul]
theorem revStarInv_smul_one {A : Type} [Field A] [StarRing A] (u : Aˣ) (hu : star u.val = u.val) :
    stU (u • (1 : GL (Fin N) A)) = u⁻¹ • 1 := by
  refine Units.ext ?_
  ext a b
  rw [outerInvolution_apply, sc_inv, sc_val]
  by_cases e : a = b
  · subst e
    simp [hu]
  · have : b.rev ≠ a.rev := fun h => e (Fin.rev_injective h).symm
    simp [e, this]
theorem sc_comm {A : Type} [Field A] (u : Aˣ) (g : GL (Fin N) A) : (u • (1 : GL (Fin N) A)) * g = g * (u • 1) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, sc_val]
  simp
theorem adelicInvolution_twoPowScalar (k : ℤ) : thJ (sc2 E (N := N) k) = sc2 E (-k) := by
  rw [adelicInvolution_eq_revStarInv]
  refine Prod.ext (Prod.ext (funext fun w => (no_real w).elim) (funext fun w => ?_)) outerInvolution_one
  show stU ((Units.mk0 (2 : ℂ) two_ne_zero ^ k) • (1 : GC N)) = (Units.mk0 (2 : ℂ) two_ne_zero ^ (-k)) • 1
  rw [revStarInv_smul_one _ (by simp [Units.val_zpow_eq_zpow_val]), _root_.zpow_neg]
theorem twoPowScalar_mul_comm (k : ℤ) (x : AdelicGeneralLinear E N) : sc2 E k * x = x * sc2 E k := by
  refine Prod.ext (Prod.ext (funext fun w => (no_real w).elim) (funext fun w => sc_comm _ _)) ?_
  show 1 * x.2 = x.2 * 1
  simp
theorem twoPowScalar_add (j k : ℤ) : sc2 E (N := N) (j + k) = sc2 E j * sc2 E k := by
  refine Prod.ext (Prod.ext (funext fun w => (no_real w).elim) (funext fun w => ?_)) (by simp [sc2])
  refine Units.ext ?_
  show _ = ((Units.mk0 (2 : ℂ) two_ne_zero ^ j) • (1 : GC N) * (Units.mk0 (2 : ℂ) two_ne_zero ^ k) • (1 : GC N)).val
  rw [Units.val_mul]
  show ((Units.mk0 (2 : ℂ) two_ne_zero ^ (j + k)) • (1 : GC N)).val = _
  rw [sc_val, sc_val, sc_val, _root_.zpow_add]
  simp [smul_smul, mul_comm]
theorem twoPowScalar_zero : sc2 E (N := N) 0 = 1 := by
  refine Prod.ext (Prod.ext (funext fun w => (no_real w).elim) (funext fun w => ?_)) rfl
  show (Units.mk0 (2 : ℂ) two_ne_zero ^ (0 : ℤ)) • (1 : GC N) = 1
  simp
def cW (w : AutomorphicRepresentationsGL.CP E) : AdelicGeneralLinear E N →* GC N :=
  (Pi.evalMonoidHom _ w).comp ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))
theorem complex_component_mem_of_mem_KM {k : AdelicGeneralLinear E N} (h : k ∈ LeviMaximalCompact₃ E I) (w : AutomorphicRepresentationsGL.CP E) :
    k.1.2 w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) ∧ inM I (k.1.2 w : Matrix (Fin N) (Fin N) ℂ) := by
  refine ⟨?_, (mem_adelicLevi.1 h.2).2.1 w⟩
  have : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N ≤ (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)).comap (cW w) := (Subgroup.closure_le _).2 fun g hg => hg.2.1 w
  exact this h.1
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Pointwise
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open UnitaryLift (stU outerInvolution_mul outerInvolution_one outerInvolution_inv outerInvolution_outerInvolution)
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
def yy (m : AdelicGeneralLinear E N) (p : ↥(RationalLevi E (N := N) I) × ℤ) : AdelicGeneralLinear E N := (thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * m
theorem leviKernel_eq_tsum (h : AdelicGeneralLinear E N → ℂ) (m : AdelicGeneralLinear E N) : leviTwistedKernel I h m = ∑' p : ↥(RationalLevi E (N := N) I) × ℤ, h (yy m p) := rfl
theorem yy_mul_right (m a : AdelicGeneralLinear E N) (p : ↥(RationalLevi E (N := N) I) × ℤ) : yy (m * a) p = (thJ a)⁻¹ * yy m p * a := by
  simp only [yy, adelicInvolution_mul, _root_.mul_inv_rev, mul_assoc]
theorem map_top' (γ : GL (Fin N) E) : (⊤ : Submodule E (Fin N → E)).map (Matrix.toLin' γ.val) = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top]
  intro v
  refine ⟨Matrix.toLin' (γ⁻¹).val v, ?_⟩
  rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul]
  simp
theorem deg_top_rational_twoPowScalar_mul (h1 : DegreeInvariance) (δ : GL (Fin N) E) (k : ℤ) (x : AdelicGeneralLinear E N) :
    deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * x) ⊤ = deg x ⊤ + N * (k * AntidiagonalForm.dK E) := by
  have := (h1 E N (sc2 E k * x)).2.1 δ ⊤
  rw [map_top'] at this
  rw [mul_assoc, this, AntidiagonalForm.deg_sc]
  simp
theorem scalarDegreeShift_pos : 0 < AntidiagonalForm.dK E := by
  have : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    exact Fintype.card_pos_iff.2 ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
  unfold AntidiagonalForm.dK
  have l := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.CP E) := by exact_mod_cast this
  positivity
theorem fin_pairs (h1 : DegreeInvariance) (hN : 1 ≤ N) {L : Set (AdelicGeneralLinear E N)} (hL : IsCompact L) :
    {p : ↥(RationalLevi E (N := N) I) × ℤ | AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 ∈ L}.Finite := by
  obtain ⟨B, hB0, hB⟩ := Ch.lip_cpt h1 hL
  obtain ⟨B', hB0', hB'⟩ := Ch.lip_cpt h1 hL.inv
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd := scalarDegreeShift_pos (E := E)
  have kb : ∀ p : ↥(RationalLevi E (N := N) I) × ℤ, AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 ∈ L →
      -B ≤ p.2 * AntidiagonalForm.dK E ∧ (p.2 : ℝ) * AntidiagonalForm.dK E ≤ B' := fun p hp => by
    set z := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 with hz
    have e : deg z ⊤ = deg (1 : AdelicGeneralLinear E N) ⊤ + N * (p.2 * AntidiagonalForm.dK E) := by
      have := deg_top_rational_twoPowScalar_mul h1 p.1.1 p.2 (1 : AdelicGeneralLinear E N)
      rwa [mul_one] at this
    have a1 := hB z hp 1 ⊤
    have a2 := hB' z⁻¹ (Set.inv_mem_inv.2 hp) z ⊤
    rw [one_mul, e, finrank_top, finrank_fin_fun] at a1
    rw [mul_inv_cancel, e, finrank_top, finrank_fin_fun] at a2
    constructor
    · by_contra c
      push Not at c
      nlinarith
    · by_contra c
      push Not at c
      nlinarith
  have fk : (Set.Icc ⌊-B / AntidiagonalForm.dK E⌋ ⌈B' / AntidiagonalForm.dK E⌉).Finite := Set.finite_Icc _ _
  refine (fk.biUnion (t := fun k => (fun δ => (δ, k)) '' {δ : ↥(RationalLevi E (N := N) I) | AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ.1 ∈ L * {sc2 E (-k)}})
    fun k _ => ?_).subset ?_
  · refine Set.Finite.image _ ?_
    have := AutomorphicRepresentationsGL.rat_finite (K := E) (ι := Fin N) (hL.mul (isCompact_singleton (x := sc2 E (-k))))
    exact Set.Finite.preimage (f := (Subtype.val : ↥(RationalLevi E (N := N) I) → GL (Fin N) E)) Subtype.val_injective.injOn this
  · intro p hp
    obtain ⟨a, b⟩ := kb p hp
    refine Set.mem_biUnion (x := p.2) ⟨?_, ?_⟩ ⟨p.1, ?_, rfl⟩
    · refine Int.floor_le_iff.2 (lt_of_le_of_lt ((div_le_iff₀ hd).2 a) (by linarith))
    · refine Int.le_ceil_iff.2 (lt_of_lt_of_le (by linarith) ((le_div_iff₀ hd).2 b))
    · refine Set.mem_mul.2 ⟨_, hp, _, rfl, ?_⟩
      rw [mul_assoc, ← twoPowScalar_add]
      simp [twoPowScalar_zero]
theorem fin_y (h1 : DegreeInvariance) (hN : 1 ≤ N) {D C : Set (AdelicGeneralLinear E N)} (hD : IsCompact D) (hC : IsCompact C) :
    {p : ↥(RationalLevi E (N := N) I) × ℤ | ∃ m ∈ D, yy m p ∈ C}.Finite := by
  have hL : IsCompact ((thJ '' D) * C * D⁻¹) := ((hD.image continuous_adelicInvolution).mul hC).mul hD.inv
  refine (fin_pairs h1 hN hL).subset ?_
  rintro p ⟨m, hm, hy⟩
  refine Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨thJ m, ⟨m, hm, rfl⟩, yy m p, hy, rfl⟩, m⁻¹, Set.inv_mem_inv.2 (by simpa using hm), ?_⟩
  simp only [yy, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
theorem inv_closure {G X : Type} [Group G] {S : Set G} (f : G → X) (h : ∀ s ∈ S, ∀ m, f (s * m) = f m) :
    ∀ γ ∈ Subgroup.closure S, ∀ m, f (γ * m) = f m := fun γ hγ => by
  induction hγ using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ hx hy => intro m; rw [mul_assoc, hx, hy]
  | inv x _ hx => intro m; rw [← hx, mul_inv_cancel_left]
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Finset
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open MinorNorms
variable {N k : ℕ}
theorem grm_diagonal_mul_le (A : Matrix (Fin N) (Fin k) ℂ) (d : Fin N → ℝ) (e : ℝ) (he0 : 0 ≤ e) (he : ∀ a, |d a| ≤ e) :
    auxiliaryConstruction₅ (diagonal (fun a => (d a : ℂ)) * A) ≤ e ^ (2 * k) * auxiliaryConstruction₅ A := by
  have h1 : ∀ s : Fin k → Fin N, ‖((diagonal (fun a => (d a : ℂ)) * A).submatrix s id).det‖ ^ 2 ≤
      e ^ (2 * k) * ‖(A.submatrix s id).det‖ ^ 2 := fun s => by
    have e1 : (diagonal (fun a => (d a : ℂ)) * A).submatrix s id = of fun i j => (d (s i) : ℂ) * (A.submatrix s id) i j := by
      ext i j; simp [diagonal_mul]
    rw [e1, det_mul_column, norm_mul, mul_pow, norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (∏ i, ‖(d (s i) : ℂ)‖) ^ 2 ≤ (∏ _i : Fin k, e) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_) 2
          simpa using he _
      _ = _ := by simp [mul_comm, ← pow_mul]
  unfold auxiliaryConstruction₅
  rw [← mul_div_assoc, mul_sum]
  gcongr
  exact h1 _
theorem herm_exp {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Yᴴ = Y) : ∃ (U : Matrix (Fin N) (Fin N) ℂ) (l : Fin N → ℝ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ s : ℝ, NormedSpace.exp ((s : ℂ) • Y) = U * diagonal (fun a => ((Real.exp (s * l a) : ℝ) : ℂ)) * Uᴴ := by
  have hA : Y.IsHermitian := hY
  set U : Matrix (Fin N) (Fin N) ℂ := hA.eigenvectorUnitary.1 with hU
  have u1 : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have u2 : U * Uᴴ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have sp : Y = U * diagonal (fun a => ((hA.eigenvalues a : ℝ) : ℂ)) * Uᴴ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, Function.comp_def] using this
  refine ⟨U, hA.eigenvalues, u1, u2, fun s => ?_⟩
  have iu : IsUnit U := ⟨⟨U, Uᴴ, u2, u1⟩, rfl⟩
  have inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv u2
  have e1 : (s : ℂ) • Y = U * ((s : ℂ) • diagonal (fun a => ((hA.eigenvalues a : ℝ) : ℂ))) * U⁻¹ := by
    rw [inv]; conv_lhs => rw [sp]
    simp [Matrix.mul_assoc]
  rw [e1, Matrix.exp_conj _ _ iu, inv]
  congr 2
  rw [show (s : ℂ) • diagonal (fun a => ((hA.eigenvalues a : ℝ) : ℂ)) = diagonal (fun a => (s : ℂ) * ((hA.eigenvalues a : ℝ) : ℂ)) by
    ext a b; by_cases h : a = b <;> simp [h, diagonal]]
  rw [Matrix.exp_diagonal]
  congr 1
  funext a
  simp only [Pi.coe_exp, Complex.ofReal_exp, Complex.ofReal_mul]
  rw [Complex.exp_eq_exp_ℂ]
theorem exists_grm_exp_mul_le {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Yᴴ = Y) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ℕ) (A : Matrix (Fin N) (Fin k) ℂ) (s : ℝ),
    auxiliaryConstruction₅ (NormedSpace.exp ((s : ℂ) • Y) * A) ≤ Real.exp (2 * k * (c * |s|)) * auxiliaryConstruction₅ A := by
  obtain ⟨U, l, u1, u2, h⟩ := herm_exp hY
  refine ⟨∑ a, |l a|, by positivity, fun k A s => ?_⟩
  set c := ∑ a, |l a|
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, gramDet_unitary_mul _ U u1]
  have := grm_diagonal_mul_le (Uᴴ * A) (fun a => Real.exp (s * l a)) (Real.exp (c * |s|)) (Real.exp_pos _).le fun a => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have : |l a| ≤ c := single_le_sum (f := fun a => |l a|) (fun _ _ => abs_nonneg _) (mem_univ a)
    calc s * l a ≤ |s| * |l a| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ c * |s| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have e2 : auxiliaryConstruction₅ (Uᴴ * A) = auxiliaryConstruction₅ A := gramDet_unitary_mul _ Uᴴ (by rw [conjTranspose_conjTranspose, u2])
  rw [e2] at this
  calc _ ≤ _ := this
    _ = _ := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
theorem oneParameterExp_inv_val (Y : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    ((AutomorphicRepresentationsGL.matrixExpGL Y s)⁻¹).val = NormedSpace.exp (((-s : ℝ) : ℂ) • Y) := by
  rw [Matrix.coe_units_inv]
  show (NormedSpace.exp ((s : ℂ) • Y))⁻¹ = _
  rw [← Matrix.exp_neg]
  simp
theorem oneParameterExp_val (Y : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) : (AutomorphicRepresentationsGL.matrixExpGL Y s).val = NormedSpace.exp ((s : ℂ) • Y) := rfl
variable {K : Type} [Field K] [NumberField K]
theorem deg_flow {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Yᴴ = Y) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : AutomorphicRepresentationsGL.GA K (Fin N)) (w : AutomorphicRepresentationsGL.CP K)
    (W : Submodule K (Fin N → K)) (s : ℝ), |deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) W - deg x W| ≤ c * |s| * finrank K W := by
  obtain ⟨c, hc, hg⟩ := exists_grm_exp_mul_le (N := N) hY
  refine ⟨2 * c, by positivity, fun x w W s => ?_⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = columnMatrix₄ (fun j => ((Module.finBasis K W j : W) : Fin N → K)) := ⟨_, rfl⟩
  have hB : HasNonzeroMaximalMinor B := hBd ▸ AntidiagonalForm.nz_columnMatrix_of_linearIndependent ((Module.finBasis K W).linearIndependent.map' W.subtype (Submodule.ker_subtype W))
  have dd : ∀ y : AutomorphicRepresentationsGL.GA K (Fin N), deg y W = degB y B := fun y => by rw [hBd]; rfl
  obtain ⟨k, hk⟩ : ∃ k, k = finrank K W := ⟨_, rfl⟩
  have e := MatrixEntryBounds₄.basisDegree_mul_jC x w (AutomorphicRepresentationsGL.matrixExpGL Y s) B
  have e' : deg (x * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)) W - deg x W = Real.log (nuC w (x.1.2 w) B) - Real.log (nuC w (x.1.2 w * AutomorphicRepresentationsGL.matrixExpGL Y s) B) := by
    rw [dd, dd, e]; ring
  rw [e', nuC_eq_gramDet, nuC_eq_gramDet]
  set A := ((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w) with hA
  have e2 : ((x.1.2 w * AutomorphicRepresentationsGL.matrixExpGL Y s)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w) = NormedSpace.exp (((-s : ℝ) : ℂ) • Y) * A := by
    rw [_root_.mul_inv_rev, Units.val_mul, oneParameterExp_inv_val, Matrix.mul_assoc]
  have pa : 0 < auxiliaryConstruction₅ A := gramDet_inv_mul_pos _ _ (nz_map _ hB)
  have pb : 0 < auxiliaryConstruction₅ (NormedSpace.exp (((-s : ℝ) : ℂ) • Y) * A) := by
    rw [← e2]; exact gramDet_inv_mul_pos _ _ (nz_map _ hB)
  rw [e2]
  have a1 := hg _ A (-s)
  have a2 := hg _ (NormedSpace.exp (((-s : ℝ) : ℂ) • Y) * A) s
  have e3 : NormedSpace.exp ((s : ℂ) • Y) * (NormedSpace.exp (((-s : ℝ) : ℂ) • Y) * A) = A := by
    rw [← Matrix.mul_assoc, ← oneParameterExp_val, ← oneParameterExp_inv_val, Units.mul_inv, Matrix.one_mul]
  rw [e3] at a2
  rw [abs_neg] at a1
  have l1 := (Real.log_le_log pb a1)
  have l2 := (Real.log_le_log pa a2)
  rw [Real.log_mul (Real.exp_pos _).ne' pa.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' pb.ne', Real.log_exp] at l2
  rw [abs_le]
  constructor <;> nlinarith
section abs
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {D D' : DegF K V}
theorem near_stable {c : ℝ} (hc : 0 ≤ c) (h : Near D D' c (LinearEquiv.refl K V)) {k : ℕ} (k1 : 1 ≤ k) (k2 : k < finrank K V)
    (hg : 6 * c * k < D.gap k) {W : Submodule K V} (hW : finrank K W = k) (hd : D.deg W = D.p k) : D'.deg W = D'.p k := by
  have h3 := (hn3 K V D D').2 c _ hc h
  have hg' := h3.2.1 k k1 k2
  have hk : (0 : ℝ) ≤ k := by positivity
  have pos : 0 < D'.gap k := by nlinarith [mul_nonneg hc hk]
  obtain ⟨W', r', d'⟩ := (hn1 K V D').2.2.1 k k2.le
  have e := (hn2 K V D').2.1 k k1 k2 pos
  have := h3.2.2 k W W' k1 k2 hg hW r' hd (d'.trans e)
  simp only [LinearEquiv.refl_toLinearMap, Submodule.map_id] at this
  rw [this, d', e]
end abs
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open MinorNorms
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem continuous_grm_inv_mul {k : ℕ} (C : Matrix (Fin N) (Fin k) ℂ) : Continuous fun g : GC N => auxiliaryConstruction₅ ((g⁻¹).val * C) := by
  have h : Continuous fun g : GC N => (g⁻¹).val * C :=
    (Units.continuous_val.comp continuous_inv).matrix_mul continuous_const
  unfold auxiliaryConstruction₅
  refine Continuous.div_const (continuous_finsetSum _ fun s _ => ?_) _
  exact (h.matrix_submatrix s id).matrix_det.norm.pow 2
theorem deg_cont (h1 : DegreeInvariance) (W : Submodule E (Fin N → E)) : Continuous fun x : AdelicGeneralLinear E N => deg x W := by
  haveI : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨no_real⟩
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨B, hBd⟩ : ∃ B, B = columnMatrix₄ (fun j => ((Module.finBasis E W j : W) : Fin N → E)) := ⟨_, rfl⟩
  have hB : HasNonzeroMaximalMinor B := hBd ▸ AntidiagonalForm.nz_columnMatrix_of_linearIndependent ((Module.finBasis E W).linearIndependent.map' W.subtype (Submodule.ker_subtype W))
  have dd : ∀ y : AdelicGeneralLinear E N, deg y W = degB y B := fun y => by rw [hBd]; rfl
  let f : AdelicGeneralLinear E N → ℝ := fun x => degB ((x.1, x0.2) : AdelicGeneralLinear E N) B
  have c2 : Continuous f := by
    have e : f = fun x => -(∑ w : AutomorphicRepresentationsGL.CP E, Real.log (auxiliaryConstruction₅ (((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w)))) -
        ∑ᶠ v : AdelicSymplecticBasics.Pl E, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x0.2) B) := by
      funext x
      simp [f, degB, nuC_eq_gramDet]
    rw [e]
    refine Continuous.sub (Continuous.neg (continuous_finsetSum _ fun w _ => ?_)) continuous_const
    refine Continuous.log ((continuous_grm_inv_mul _).comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))) fun x => ?_
    exact (gramDet_inv_mul_pos _ _ (nz_map _ hB)).ne'
  let z : AdelicGeneralLinear E N → AdelicGeneralLinear E N := fun x => ((1, 1), x0.2⁻¹ * x.2)
  have cz : Continuous z := continuous_const.prodMk (continuous_const.mul continuous_snd)
  have z1 : Tendsto z (𝓝 x0) (𝓝 1) := by
    have := cz.tendsto x0
    have e : z x0 = 1 := by simp [z]
    rwa [e] at this
  have ev := z1.eventually (MatrixEntryBounds₄.ev_near (K := E) (N := N))
  refine (c2.continuousAt).congr (ev.mono fun x hx => ?_)
  have mk : z x ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N := Subgroup.subset_closure ⟨fun w => one_mem _, fun w => one_mem _, fun v => ?_⟩
  · have e : x = ((x.1, x0.2) : AdelicGeneralLinear E N) * z x := by
      refine Prod.ext ?_ ?_
      · show x.1 = x.1 * 1
        simp
      · show x.2 = x0.2 * (x0.2⁻¹ * x.2)
        simp
    have := (h1 E N ((x.1, x0.2) : AdelicGeneralLinear E N)).2.2.1 (z x) mk W
    rw [← e] at this
    show degB ((x.1, x0.2) : AdelicGeneralLinear E N) B = deg x W
    rw [← dd, this]
  · refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
    · exact (hx.2 a b).1 v
    · exact (hx.2 a b).2 v
theorem meas_hull {X : Type} [MeasurableSpace X] (n k : ℕ) (hk : k ≤ n) (f : X → ℕ → ℝ)
    (hf : ∀ j ≤ n, Measurable fun x => f x j) : Measurable fun x => MaximalDegreePolygon.hull n (f x) k := by
  refine measurable_of_Ioi fun c => ?_
  have e : (fun x => MaximalDegreePolygon.hull n (f x) k) ⁻¹' Set.Ioi c =
      ⋃ a ∈ Set.Iic k, ⋃ b ∈ Set.Icc k n, (fun x => MaximalDegreePolygon.ch (f x) k a b) ⁻¹' Set.Ioi c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, MaximalDegreePolygon.hull, exists_prop, Set.mem_Iic, Set.mem_Icc]
    rw [lt_csSup_iff (MaximalDegreePolygon.hs_finite n _ k).bddAbove ⟨_, k, k, le_rfl, le_rfl, hk, rfl⟩]
    constructor
    · rintro ⟨y, ⟨a, b, h1, h2, h3, rfl⟩, h⟩
      exact ⟨a, h1, b, ⟨h2, h3⟩, h⟩
    · rintro ⟨a, h1, b, ⟨h2, h3⟩, h⟩
      exact ⟨_, ⟨a, b, h1, h2, h3, rfl⟩, h⟩
  rw [e]
  refine MeasurableSet.biUnion (Set.to_countable _) fun a ha => MeasurableSet.biUnion (Set.to_countable _) fun b hb => ?_
  refine measurableSet_preimage ?_ measurableSet_Ioi
  have hak : a ≤ n := (Set.mem_Iic.1 ha).trans hk
  have hbn := (Set.mem_Icc.1 hb).2
  unfold MaximalDegreePolygon.ch
  by_cases h : a = b
  · simpa [h] using hf k hk
  · simp only [h, if_false]
    exact (((hf a hak).const_mul _).add ((hf b hbn).const_mul _)).div_const _
instance subC : Countable (Submodule E (Fin N → E)) := by
  have : Function.Surjective (fun s : Finset (Fin N → E) => Submodule.span E (s : Set (Fin N → E))) := fun W => by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian W)
    exact ⟨s, hs⟩
  exact this.countable
variable [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem meas_deg (h1 : DegreeInvariance) (W : Submodule E (Fin N → E)) : Measurable fun x : AdelicGeneralLinear E N => deg x W :=
  (deg_cont h1 W).measurable
theorem measurable_degree_at_rank (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) {k : ℕ} (hk : k ≤ N) : Measurable fun x : AdelicGeneralLinear E N => (adelicDegreeFunction h2 x).dm k := by
  refine measurable_of_Ioi fun c => ?_
  have hk' : k ≤ finrank E (Fin N → E) := by simpa using hk
  have e : (fun x : AdelicGeneralLinear E N => (adelicDegreeFunction h2 x).dm k) ⁻¹' Set.Ioi c =
      ⋃ W ∈ {W : Submodule E (Fin N → E) | finrank E W = k}, (fun x : AdelicGeneralLinear E N => deg x W) ⁻¹' Set.Ioi c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    obtain ⟨W, r, d, m⟩ := MaximalDegreePolygon.exists_deg_eq_maxDegree (adelicDegreeFunction h2 x) hk'
    constructor
    · intro h; exact ⟨W, r, by rwa [show deg x W = (adelicDegreeFunction h2 x).dm k from d]⟩
    · rintro ⟨W', r', h⟩; exact lt_of_lt_of_le h (m W' r')
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) fun W _ => measurableSet_preimage (meas_deg h1 W) measurableSet_Ioi
theorem meas_p (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) {k : ℕ} (hk : k ≤ N) : Measurable fun x : AdelicGeneralLinear E N => (adelicDegreeFunction h2 x).p k := by
  have := meas_hull (X := AdelicGeneralLinear E N) N k hk (fun x => (adelicDegreeFunction h2 x).dm) fun j hj => measurable_degree_at_rank h1 h2 hj
  have e : (fun x : AdelicGeneralLinear E N => (adelicDegreeFunction h2 x).p k) = fun x => MaximalDegreePolygon.hull N (adelicDegreeFunction h2 x).dm k := by
    funext x
    rw [MaximalDegreePolygon.p_eq]; simp
  rwa [e]
theorem meas_gap (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) {k : ℕ} (hk : k + 1 ≤ N) : Measurable fun x : AdelicGeneralLinear E N => (adelicDegreeFunction h2 x).gap k := by
  unfold DegF.gap
  exact ((meas_p h1 h2 (by omega)).const_mul 2 |>.sub (meas_p h1 h2 (by omega))).sub (meas_p h1 h2 hk)
theorem meas_pol (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) {k : ℕ} (hk : k ≤ N) : Measurable fun x : AdelicGeneralLinear E N => pol h2 x k := by
  unfold pol
  exact (meas_p h1 h2 hk).sub ((meas_deg h1 ⊤).const_mul _)
theorem measurable_polygonVector (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) : Measurable fun x : AdelicGeneralLinear E N => halfPolygonVector h2 x := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun i => ?_
  have := i.2
  unfold halfPolygonVector
  exact (meas_pol h1 h2 (by omega)).add (meas_pol h1 h2 (by omega))
theorem measurable_standardIndicator (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) {I : Finset ℕ} (hI : ∀ j ∈ I, j ≤ N) : Measurable fun x : AdelicGeneralLinear E N => standardFlagPolygonIndicator h2 I x := by
  classical
  unfold standardFlagPolygonIndicator
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {x : AdelicGeneralLinear E N | ∀ j ∈ I, deg x (standardFlagSubspace E N j) = (adelicDegreeFunction h2 x).p j} =
      ⋂ j ∈ (I : Set ℕ), {x : AdelicGeneralLinear E N | deg x (standardFlagSubspace E N j) = (adelicDegreeFunction h2 x).p j} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun j hj =>
    measurableSet_eq_fun (meas_deg h1 _) (meas_p h1 h2 (hI j hj))
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Set
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cv
open LocalHarmonicAnalysis.FlathNumberField Ch Cl
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (ht_eq localHeight_le norm_entry_le_localHeight one_le_localHeight PP RR one_le_ht ht_mul ht_cont)
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem le_exp_of_max_log_le {x ρ : ℝ} (hx : 0 ≤ x) (h : max 0 (Real.log x) ≤ ρ) : x ≤ Real.exp ρ := by
  rcases hx.eq_or_lt with rfl | hp
  · exact (Real.exp_pos _).le
  · rw [← Real.log_le_iff_le_exp hp]
    exact (le_max_right _ _).trans h

theorem lipschitz_finsum_log_maxEntry_nonneg (z : AutomorphicRepresentationsGL.GA K (Fin N)) :
    0 ≤ ∑ᶠ v : Pl K, max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val)) :=
  finsum_nonneg fun _ => le_max_left _ _

theorem norm_le_maxEntry_of_eq_entry {R : Type} [NormedRing R] {x : R} {A : Matrix (Fin N) (Fin N) R} (a b) (h : x = A a b) : ‖x‖ ≤ mxE A :=
  h ▸ MinorNorms.norm_apply_le_maxEntryNorm A a b

theorem ent_inf (hN : 1 ≤ N) (z : AutomorphicRepresentationsGL.GA K (Fin N)) (i j : Fin N) : ‖((jG z).val i j).1‖ ≤ Real.exp (lip z⁻¹) := by
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have s1 : ∀ w, 0 ≤ max 0 (Real.log (N * mxE (((z⁻¹).1.1 w)⁻¹).val)) := fun w => le_max_left _ _
  have s2 : ∀ w, 0 ≤ 2 * max 0 (Real.log (N * mxE (((z⁻¹).1.2 w)⁻¹).val)) := fun w => by positivity
  have hR : ∀ w, max 0 (Real.log (N * mxE (((z⁻¹).1.1 w)⁻¹).val)) ≤ lip z⁻¹ := fun w => by
    have a := Finset.single_le_sum (fun w _ => s1 w) (Finset.mem_univ w)
    have b := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => s2 w
    have c := lipschitz_finsum_log_maxEntry_nonneg z⁻¹
    rw [lip]
    linarith
  have hC : ∀ w, max 0 (Real.log (N * mxE (((z⁻¹).1.2 w)⁻¹).val)) ≤ lip z⁻¹ := fun w => by
    have a := Finset.single_le_sum (fun w _ => s2 w) (Finset.mem_univ w)
    have b := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => s1 w
    have c := lipschitz_finsum_log_maxEntry_nonneg z⁻¹
    have d := s2 w
    rw [lip]
    linarith
  have e0 := (Real.exp_pos (lip z⁻¹)).le
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg e0).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg e0).2 fun w => ?_)
  · have m := le_exp_of_max_log_le (mul_nonneg (by positivity) (MinorNorms.maxEntryNorm_nonneg₂ _)) (hR w)
    have e : ((z⁻¹).1.1 w)⁻¹ = z.1.1 w := inv_inv _
    rw [e] at m
    have q : ‖(z.1.1 w).val i j‖ ≤ mxE (z.1.1 w).val := MinorNorms.norm_apply_le_maxEntryNorm _ i j
    have r := MinorNorms.maxEntryNorm_nonneg₂ (z.1.1 w).val
    exact q.trans (by nlinarith)
  · have m := le_exp_of_max_log_le (mul_nonneg (by positivity) (MinorNorms.maxEntryNorm_nonneg₂ _)) (hC w)
    have e : ((z⁻¹).1.2 w)⁻¹ = z.1.2 w := inv_inv _
    rw [e] at m
    have q : ‖(z.1.2 w).val i j‖ ≤ mxE (z.1.2 w).val := MinorNorms.norm_apply_le_maxEntryNorm _ i j
    have r := MinorNorms.maxEntryNorm_nonneg₂ (z.1.2 w).val
    exact q.trans (by nlinarith)

theorem PP_fM_le_exp_lip (z : AutomorphicRepresentationsGL.GA K (Fin N)) : PP (UnitaryWhittaker.AdelicUnitaryHeight.fM (jG z).val) ≤ Real.exp (lip z⁻¹) := by
  classical
  set M := UnitaryWhittaker.AdelicUnitaryHeight.fM (jG z).val with hM
  let l : Pl K → ℝ := fun v => max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (z⁻¹).2)⁻¹).val))
  have hfin : (Function.support l).Finite := MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv (z⁻¹).2
  let T := hfin.toFinset
  have hl : ∀ w, UnitaryWhittaker.AdelicUnitaryHeight.lw w M ≤ Real.exp (l w) := fun w =>
    localHeight_le (Real.one_le_exp (le_max_left _ _)) fun i j => by
      have e : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) (z⁻¹).2)⁻¹ = GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) z.2 := by
        rw [← map_inv]; congr 1
      have q : ‖AutomorphicRepresentationsGL.ev w (M i j)‖ ≤ mxE (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) z.2).val := MinorNorms.norm_apply_le_maxEntryNorm (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) z.2).val i j
      rw [← e] at q
      exact q.trans (le_exp_of_max_log_le (MinorNorms.maxEntryNorm_nonneg₂ _) le_rfl)
  have hs : Function.mulSupport (fun w => UnitaryWhittaker.AdelicUnitaryHeight.lw w M) ⊆ (T : Set (Pl K)) := fun w hw => by
    by_contra hc
    have h0 : l w = 0 := by
      by_contra h
      exact hc (hfin.mem_toFinset.2 h)
    have := hl w
    rw [h0, Real.exp_zero] at this
    exact hw (le_antisymm this (one_le_localHeight _ _))
  have e1 : PP M = ∏ w ∈ T, UnitaryWhittaker.AdelicUnitaryHeight.lw w M := finprod_eq_prod_of_mulSupport_subset _ hs
  have e2 : ∑ᶠ v, l v = ∑ w ∈ T, l w := finsum_eq_sum_of_support_subset _ (by simp [T])
  have s0 : 0 ≤ (∑ w, max 0 (Real.log (N * mxE (((z⁻¹).1.1 w)⁻¹).val))) +
      ∑ w, 2 * max 0 (Real.log (N * mxE (((z⁻¹).1.2 w)⁻¹).val)) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (le_max_left _ _))
  have e3 : ∑ᶠ v, l v ≤ lip z⁻¹ := by
    rw [lip]; linarith
  calc PP M = ∏ w ∈ T, UnitaryWhittaker.AdelicUnitaryHeight.lw w M := e1
    _ ≤ ∏ w ∈ T, Real.exp (l w) := Finset.prod_le_prod₀ (fun w _ => zero_le_one.trans (one_le_localHeight _ _)) fun w _ => hl w
    _ = Real.exp (∑ᶠ v, l v) := by rw [e2, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.2 e3

theorem ht_lip (hN : 1 ≤ N) (z : AutomorphicRepresentationsGL.GA K (Fin N)) :
    ht (jG z) ≤ (1 + (N : ℝ) ^ 2 * Real.exp (lip z⁻¹)) * Real.exp (lip z⁻¹) := by
  rw [ht_eq]
  have a : RR (jG z).val ≤ 1 + (N : ℝ) ^ 2 * Real.exp (lip z⁻¹) := by
    have : ∑ i, ∑ j, ‖((jG z).val i j).1‖ ≤ ∑ i : Fin N, ∑ j : Fin N, Real.exp (lip z⁻¹) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ent_inf hN z i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    show 1 + _ ≤ _
    nlinarith
  exact mul_le_mul a (PP_fM_le_exp_lip z) (zero_le_one.trans (UnitaryWhittaker.AdelicUnitaryHeight.one_le_finiteHeight _)) (by positivity)

theorem ht_aT (t : Fin N → ℝ) {T : ℝ} (hT : ∀ i, t i ≤ T) (hT0 : 0 ≤ T) :
    ht (aT t : GL (Fin N) (AdeleRingProduct K)) ≤ 1 + (N : ℝ) ^ 2 * Real.exp T := by
  rw [ht_eq]
  have hP : PP (UnitaryWhittaker.AdelicUnitaryHeight.fM (aT t : GL (Fin N) (AdeleRingProduct K)).val) = 1 := by
    have : ∀ w : Pl K, UnitaryWhittaker.AdelicUnitaryHeight.lw w (UnitaryWhittaker.AdelicUnitaryHeight.fM (aT t : GL (Fin N) (AdeleRingProduct K)).val) = 1 := fun w =>
      le_antisymm (localHeight_le le_rfl fun i j => by
        have : (UnitaryWhittaker.AdelicUnitaryHeight.fM (aT t : GL (Fin N) (AdeleRingProduct K)).val) i j = (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j := by
          show ((aT t : GL (Fin N) (AdeleRingProduct K)).val i j).2 = _
          rw [aT_val]
          by_cases h : i = j
          · subst h; simp [eA]
          · simp [h]
        rw [this]
        by_cases h : i = j
        · subst h; simp
        · simp [h]) (one_le_localHeight _ _)
    simp only [PP, this, finprod_one]
  rw [hP, mul_one]
  have : ∑ i, ∑ j, ‖((aT t : GL (Fin N) (AdeleRingProduct K)).val i j).1‖ ≤ ∑ i : Fin N, ∑ j : Fin N, Real.exp T :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [aT_val]
      by_cases h : i = j
      · subst h
        simp only [diagonal_apply_eq, eA]
        rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (hT i)
      · simp [h, (Real.exp_pos T).le]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  show 1 + _ ≤ _
  nlinarith

theorem KU_le_UG {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι] : AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 ι ≤ UG 𝕜 ι :=
  (Subgroup.closure_le _).2 fun k (hk : k.valᴴ * k.val = 1) => mul_eq_one_comm.1 hk

theorem KA_le_comap_KK : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K N ≤ (AdelicMaximalCompact₂ K (Fin N)).comap (jG : AutomorphicRepresentationsGL.GA K (Fin N) →* _) :=
  (Subgroup.closure_le _).2 fun g hg => by
    refine mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => KU_le_UG (hg.1 w), fun w => KU_le_UG (hg.2.1 w)⟩, fun v => ?_⟩
    have : GeneralLinearGroup.map (eV v) (jG g) = GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) g.2 := Units.ext rfl
    rw [this]
    exact hg.2.2 v

theorem ht_bdd {S : Set (AutomorphicRepresentationsGL.GA K (Fin N))} (hS : IsCompact S) : ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ S, ht (jG z) ≤ B := by
  obtain ⟨b, hb⟩ := (hS.image (ht_cont.comp isClosedEmbedding_jG.continuous)).bddAbove
  exact ⟨max b 1, le_max_right _ _, fun z hz => (hb ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩

theorem exists_height_bound_on_maximalCompact (K : Type) [Field K] [NumberField K] (N : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K N, ht (jG k) ≤ B := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin N)
  obtain ⟨b, hb⟩ := ((isCompact_adelicMaximalCompact₂ χ).image (ht_cont (E := K) (ι := Fin N))).bddAbove
  exact ⟨max b 1, le_max_right _ _, fun k hk => (hb ⟨_, KA_le_comap_KK hk, rfl⟩).trans (le_max_left _ _)⟩

section deg
variable (h1 : DegreeInvariance)
include h1
theorem D_mul (x y : AutomorphicRepresentationsGL.GA K (Fin N)) : deg (x * y) ⊤ = deg x ⊤ + deg y ⊤ := by
  rw [(h1 K N _).2.2.2.2.2, (h1 K N x).2.2.2.2.2, (h1 K N y).2.2.2.2.2, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃,
    Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne']

theorem D_one : deg (1 : AutomorphicRepresentationsGL.GA K (Fin N)) ⊤ = 0 := by
  have := D_mul h1 (1 : AutomorphicRepresentationsGL.GA K (Fin N)) 1
  rw [mul_one] at this
  linarith

theorem D_inv (x : AutomorphicRepresentationsGL.GA K (Fin N)) : deg x⁻¹ ⊤ = -deg x ⊤ := by
  have := D_mul h1 x x⁻¹
  rw [mul_inv_cancel, D_one h1] at this
  linarith

theorem D_rat (γ : GL (Fin N) K) : deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ) ⊤ = 0 := by
  obtain ⟨W, hW, hd⟩ := deg_rat h1 (1 : AutomorphicRepresentationsGL.GA K (Fin N)) γ ⊤
  rw [mul_one] at hd
  rw [hd, Submodule.eq_top_of_finrank_eq (hW.trans (finrank_top K _)), D_one h1]

theorem D_K {k : AutomorphicRepresentationsGL.GA K (Fin N)} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K N) : deg k ⊤ = 0 := by
  have := (h1 K N 1).2.2.1 k hk ⊤
  rw [one_mul, D_one h1] at this
  exact this

theorem D_lip (x : AutomorphicRepresentationsGL.GA K (Fin N)) : -(N * lip x) ≤ deg x ⊤ := by
  have := (h1 K N 1).2.2.2.1 x ⊤
  rw [one_mul, D_one h1, finrank_top, finrank_fin_fun] at this
  linarith

theorem D_sc (k : ℤ) : deg (sc2 K (N := N) k) ⊤ =
    (Fintype.card (AutomorphicRepresentationsGL.RP K) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP K)) * (N * (k * Real.log 2)) := by
  have ht : standardFlagSubspace K N N = ⊤ := Submodule.eq_top_of_finrank_eq ((rk_std le_rfl).trans (finrank_fin_fun K).symm)
  have a := deg_aT (K := K) h1 (le_refl N) (fun _ => (k : ℝ) * Real.log 2)
  have b := deg_aT (K := K) h1 (le_refl N) (fun _ => ((0 : ℤ) : ℝ) * Real.log 2)
  rw [← sc_aT, ht] at a b
  have z : sc2 K (N := N) 0 = 1 := by
    have := sc_aT (K := K) (N := N) 0
    rw [this]
    exact isClosedEmbedding_jG.injective (by rw [jG_tG_eq_self, map_one]; exact Units.ext (Matrix.ext fun i j => by
      rw [aT_val]; by_cases h : i = j
      · subst h; simp [eA]
      · simp [h]))
  rw [z, D_one h1] at b
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a b
  simp only [Int.cast_zero, zero_mul, mul_zero] at b
  rw [a]
  linarith
end deg

section cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem torusElement_complexPlace_val (t : Fin N → ℝ) (w : AutomorphicRepresentationsGL.CP E) : ((tG (aT t : GL (Fin N) (AdeleRingProduct E))).1.2 w).val = diagonal fun i => ((Real.exp (t i) : ℝ) : ℂ) := by
  show (aT t : GL (Fin N) (AdeleRingProduct E)).val.map (eC w) = _
  rw [aT_val]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.map_apply, diagonal_apply_eq]
    simp [eA, eC]
  · simp [hab]

theorem adelicInvolution_torusElement (n : Fin N → ℝ) : thJ (tG (aT n : GL (Fin N) (AdeleRingProduct E))) = tG (aT (fun i => -n i.rev) : GL (Fin N) (AdeleRingProduct E)) := by
  rw [FundamentalDomainFolding.adelicInvolution_eq_revStarInv]
  refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => Units.ext ?_)) ?_
  · ext a b
    show (UnitaryLift.stU _).val a b = _
    rw [UnitaryLift.outerInvolution_apply, inv_tG_aT_complex_eq_diagonal_exp_neg, torusElement_complexPlace_val]
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq]
      exact Complex.conj_ofReal _
    · have : b.rev ≠ a.rev := fun q => hab (Fin.rev_injective q).symm
      simp [hab, this]
  · show UnitaryLift.stU _ = _
    rw [snd_one, snd_one, UnitaryLift.outerInvolution_one]
end cm
end TwistedTraceFormula.C.Cv
end
end
