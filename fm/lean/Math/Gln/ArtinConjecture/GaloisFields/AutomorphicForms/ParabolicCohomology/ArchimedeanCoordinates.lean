import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.CentralCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
set_option autoImplicit false
open scoped NumberField Matrix Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL localComponentGL)
open LocallySymmetricDeRham (latticeImage)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI coE)
open AutomorphicCohomology (GfN standardParabolic)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.cohn
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
section emb
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E]
theorem conjugate_placeEmbedding_ne (i : AutomorphicRepresentationsGL.CP E) : ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) ≠ AutomorphicRepresentationsGL.coE i := fun e =>
  (InfinitePlace.not_isReal_iff_isComplex.2 i.2) (InfinitePlace.isReal_iff.2 e)
theorem mk_placeEmbedding₂ (i : AutomorphicRepresentationsGL.CP E) : InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := InfinitePlace.mk_embedding _
theorem sum_emb (f : (E →+* ℂ) → ℝ) : ∑ τ, f τ = ∑ i : AutomorphicRepresentationsGL.CP E, (f (AutomorphicRepresentationsGL.coE i) + f (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) := by
  classical
  let P : AutomorphicRepresentationsGL.CP E × Bool → (E →+* ℂ) := fun p => if p.2 then AutomorphicRepresentationsGL.coE p.1 else ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE p.1)
  have mkP : ∀ p, InfinitePlace.mk (P p) = p.1.1 := fun p => by
    rcases p with ⟨i, b⟩
    cases b
    · simp only [P]; simp [InfinitePlace.mk_conjugate_eq, mk_placeEmbedding₂]
    · simp only [P]; simp [mk_placeEmbedding₂]
  have hb : Function.Bijective P := by
    refine ⟨fun p q h => ?_, fun τ => ?_⟩
    · have h1 : p.1 = q.1 := Subtype.ext (by rw [← mkP p, ← mkP q, h])
      rcases p with ⟨i, b⟩
      rcases q with ⟨j, c⟩
      obtain rfl : i = j := h1
      cases b <;> cases c
      · rfl
      · exact absurd h (conjugate_placeEmbedding_ne i)
      · exact absurd h.symm (conjugate_placeEmbedding_ne i)
      · rfl
    · let i : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
      have hc : AutomorphicRepresentationsGL.coE i = (InfinitePlace.mk τ).embedding := by simp [AutomorphicRepresentationsGL.coE, i]
      rcases InfinitePlace.embedding_mk_eq τ with e | e
      · exact ⟨(i, true), by simp only [P]; simp [hc, e]⟩
      · refine ⟨(i, false), ?_⟩
        simp only [P]
        simp only [Bool.false_eq_true, if_false]
        rw [hc, e]
        ext x
        simp [ComplexEmbedding.conjugate_coe_eq]
  rw [← hb.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [P]
end emb
section nu
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}
def abD (g : GLa E N) : ℝ := AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, g) : AutomorphicRepresentationsGL.GA E (Fin N)))
theorem absDet_eq_finiteAbs_det (g : GLa E N) : abD g = AutomorphicRepresentationsGL.abF (Matrix.GeneralLinearGroup.det g) := by
  simp [abD, AutomorphicRepresentationsGL.ideleNorm_eq_prod, AutomorphicRepresentationsGL.adelicDet]
theorem absDet_mul₄ (g h : GLa E N) : abD (g * h) = abD g * abD h := by
  simp only [absDet_eq_finiteAbs_det, map_mul, AutomorphicRepresentationsGL.finiteIdelicNorm_mul]
theorem absDet_pos₅ (g : GLa E N) : 0 < abD g := AutomorphicRepresentationsGL.ideleNorm_pos₂ _
theorem absDet_one₅ : abD (1 : GLa E N) = 1 := by simp [absDet_eq_finiteAbs_det, AutomorphicRepresentationsGL.finiteIdelicNorm_one]
def nu (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ) (s : ℝ) : GLa E N →* ℂˣ where
  toFun g := Units.mk0 ((abD g ^ s : ℝ) : ℂ) (by exact_mod_cast (Real.rpow_pos_of_pos (absDet_pos₅ g) s).ne')
  map_one' := Units.ext (by simp [absDet_one₅])
  map_mul' g h := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, absDet_mul₄, Real.mul_rpow (absDet_pos₅ g).le (absDet_pos₅ h).le]; push_cast; rfl)
theorem nu_val (s : ℝ) (g : GLa E N) : ((nu E N s g : ℂˣ) : ℂ) = ((abD g ^ s : ℝ) : ℂ) := rfl
theorem nu_inv_val (s : ℝ) (g : GLa E N) : (((nu E N s g)⁻¹ : ℂˣ) : ℂ) = ((abD g ^ (-s) : ℝ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, nu_val, Real.rpow_neg (absDet_pos₅ g).le]; push_cast; rfl
theorem absDet_eq_one_of_integral {J : ∀ w : Pl E, Subgroup (AutomorphicComparison.GLv (Fin N) w)} (hJ : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) {g : GLa E N} (hg : g ∈ prodGL J) : abD g = 1 := by
  rw [absDet_eq_finiteAbs_det, AutomorphicRepresentationsGL.abF]
  refine finprod_eq_one_of_forall_eq_one fun w => ?_
  have h1 : localComponentGL w g ∈ J w := (Subgroup.mem_iInf.1 hg w)
  have h2 := SymplecticTransfer.norm_det_integralGLSubgroup (hJ w h1)
  have h3 : (localComponentGL w g).val.det = AutomorphicRepresentationsGL.ev w (Matrix.GeneralLinearGroup.det g).val := by
    show (g.val.map (AutomorphicRepresentationsGL.ev w)).det = AutomorphicRepresentationsGL.ev w g.val.det
    exact (RingHom.map_det _ _).symm
  rw [← h3]; exact h2
theorem absDet_rational_product_formula (γ : GLq E N) : (∏ i : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE i γ.val.det‖) ^ 2 * abD (rationalToAdelicGL₅ E N γ) = 1 := by
  have h := AutomorphicRepresentationsGL.ideleNorm_principal_eq_one (K := E) (Matrix.GeneralLinearGroup.det γ)
  rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod, Finset.prod_eq_one (fun w _ => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)), one_mul] at h
  rw [absDet_eq_finiteAbs_det, ← Finset.prod_pow]
  have h3 : Matrix.GeneralLinearGroup.det (rationalToAdelicGL₅ E N γ) = (AutomorphicRepresentationsGL.principalIdele₂ E (Matrix.GeneralLinearGroup.det γ)).2 := Units.ext (by
    show ((γ.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))).det = _
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl)
  rw [h3]
  exact h
end nu
section arc
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] {N : ℕ}
  (A : ArtinGalois.ArchimedeanStandardDatum.Arc (E := E) 𝔅 N)
theorem swap_map_placeEmbedding (i : A.I) (γ : GL (Fin N) E) :
    ArtinGalois.ArchimedeanStandardDatum.conjAtIndex A i (GeneralLinearGroup.map (coE (ArtinGalois.ArchimedeanStandardDatum.wI A i)) γ) = GeneralLinearGroup.map (A.φ i) γ := by
  unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex
  split_ifs with h
  · rw [h]; rfl
  · have e : InfinitePlace.mk (A.φ i) = InfinitePlace.mk (coE (ArtinGalois.ArchimedeanStandardDatum.wI A i)) := by
      rw [coE, InfinitePlace.mk_embedding]; rfl
    rcases InfinitePlace.mk_eq_iff.1 e with h' | h'
    · exact absurd h' h
    · have h2 : A.φ i = ComplexEmbedding.conjugate (coE (ArtinGalois.ArchimedeanStandardDatum.wI A i)) := by
        rw [← h']; exact (star_star _).symm
      exact Units.ext (Matrix.ext fun a b => by
        simp only [UnitaryBaseChange.MatrixLatticeDatum.cj, GeneralLinearGroup.map_apply, h2]
        rfl)
theorem archCoord_rational_eq_conj (gi : A.I → GL (Fin N) ℂ) (γ : GL (Fin N) E) (i : A.I) :
    ArtinGalois.ArchimedeanStandardDatum.eI A gi (rationalToAdelicGL₄ E _ γ).1 i = gi i * GeneralLinearGroup.map (A.φ i) γ * (gi i)⁻¹ := by
  rw [ArtinGalois.ArchimedeanStandardDatum.archimedeanConjugation_apply, ← swap_map_placeEmbedding]; rfl
theorem archCoord_scalar_two_pow (gi : A.I → GL (Fin N) ℂ) (k : ℤ) (i : A.I) :
    ArtinGalois.ArchimedeanStandardDatum.eI A gi ((scA (aI (Real.log 2)) : GA E (Fin N)) ^ k).1 i =
      GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k := by
  set t : GL (Fin N) ℂ := GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) with ht
  have h1 : ((scA (aI (Real.log 2)) : GA E (Fin N)) ^ k).1 = (scA (aI (Real.log 2)) : GA E (Fin N)).1 ^ k := rfl
  have hs : ArtinGalois.ArchimedeanStandardDatum.conjAtIndex A i t = t := by
    unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex
    split_ifs
    · rfl
    · refine Units.ext (Matrix.ext fun a b => ?_)
      by_cases e : a = b
      · subst e; simp [UnitaryBaseChange.MatrixLatticeDatum.cj, ht, GeneralLinearGroup.scalar]; exact map_ofNat _ 2
      · simp [UnitaryBaseChange.MatrixLatticeDatum.cj, ht, GeneralLinearGroup.scalar, Matrix.diagonal_apply_ne _ e]
  have hc : gi i * t * (gi i)⁻¹ = t := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    simp only [ht, GeneralLinearGroup.scalar, Units.val_mul]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.map, MonoidHom.mk'_apply]
    simp [← Matrix.smul_one_eq_diagonal]
  have h2 : ArtinGalois.ArchimedeanStandardDatum.eI A gi (scA (aI (Real.log 2)) : GA E (Fin N)).1 i = t := by
    rw [ArtinGalois.ArchimedeanStandardDatum.archimedeanConjugation_apply]
    have : (scA (aI (Real.log 2)) : GA E (Fin N)).1.2 (ArtinGalois.ArchimedeanStandardDatum.wI A i) = t := by
      refine Units.ext ?_
      have : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_exp, Real.exp_log two_pos]; norm_num
      simp [scA, aI, ht, GeneralLinearGroup.scalar]
      intro _; exact Complex.exp_log two_ne_zero
    rw [this, hs, hc]
  rw [h1, map_zpow, Pi.pow_apply, h2]
end arc
end ArtinGaloisProofs.cohn
