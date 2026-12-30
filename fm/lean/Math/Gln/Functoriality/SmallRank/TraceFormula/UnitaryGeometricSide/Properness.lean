import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationProperness.MatrixAlgebras
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.CentraliserProperness
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.FinitelyManyPolynomials
open scoped NumberField TensorProduct Topology Matrix
open NumberField Polynomial SimpleTraceFormula UnitaryBaseChange
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedFrameProperness
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}

def cj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (x : G) : G ≃ₜ* G where
  toFun g := x⁻¹ * g * x
  invFun g := x * g * x⁻¹
  left_inv g := by group
  right_inv g := by group
  map_mul' a b := by group
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem czN (h0 : SimpleTraceFormula.AdelicGroupProperties) (hN : 0 < N) (e : FiniteAdelicUnits₃ E 𝔅 ≃ₜ* SimpleTraceFormula.GF E N) (α : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E)
    (rat_e : ∀ b : 𝔅ˣ, (e (rat b)).val = (α b.val).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :
    UnitaryBaseChange.ConjugationProperness.ConjugationProperModCentralizer (E := E) (𝔅 := 𝔅) (N := N) := by
  intro γ hγ
  have ap := (SimpleTraceFormula.ap h0 SimpleTraceFormula.conjugationProperFinitePlace_holds E N hN).1
  have hmin : (α γ.val).charpoly = minpoly E γ.val := by
    rw [← minpoly.algEquiv_eq α γ.val]
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (Matrix.charpoly_monic _) (Matrix.minpoly_dvd_charpoly _) ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, minpoly.algEquiv_eq, hγ.2]
  have hsep : (α γ.val).charpoly.Separable := hmin ▸ hγ.1
  have h0' : (α γ.val).charpoly.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]; intro h
    have hd := Matrix.det_eq_sign_charpoly_coeff (α γ.val); rw [h, mul_zero] at hd
    have : IsUnit (α γ.val) := γ.isUnit.map α
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero hd
  let g : FiniteAdelicGLAwayFrom₂ N (∅ : Finset (Pl E)) := ⟨e (rat γ), by simp [FiniteAdelicGLAwayFrom₂]⟩
  have hcp : HasCharpolyAwayFrom ∅ g.1 (α γ.val).charpoly := fun w _ => by
    have : (cp w g.1).val = (α γ.val).map (algebraMap E (Fv E w)) := by
      ext i j; simp [cp, g, rat_e]; rfl
    rw [this, Matrix.charpoly_map]
  exact UnitaryBaseChange.ConjugationProperness.prp_centralizer_of_continuousMulEquiv e (rat γ) (UnitaryBaseChange.ConjugationProperness.prp_centralizer_coe_of_forall_mem _ (fun x => by simp [FiniteAdelicGLAwayFrom₂]) g (ap ∅ _ g hsep h0' hcp).1)

variable {A : UnitaryBaseChange.Arc (E := E) 𝔅 N}

def e' (q : UnitaryTraceFormula.HermitianMatrixFrame A) : FiniteAdelicUnits₃ E 𝔅 ≃ₜ* SimpleTraceFormula.GF E N := q.e.trans (cj q.x₀)

theorem rat_e' (q : UnitaryTraceFormula.HermitianMatrixFrame A) (b : 𝔅ˣ) : (e' q (rat b)).val = (q.α b.val).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  have h : (e' q (rat b)).val = (q.x₀⁻¹).val * (q.e (rat b)).val * q.x₀.val := rfl
  have h1 : (rat (E := E) b).val = (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b.val := rfl
  rw [h, q.e_val, h1, UnitaryBaseChange.MatrixLatticeDatum.Ph_tmul_eq_smul_map, one_smul]
  have a : (q.x₀⁻¹).val * q.x₀.val = 1 := by simp
  calc _ = ((q.x₀⁻¹).val * q.x₀.val) * (q.α b.val).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * ((q.x₀⁻¹).val * q.x₀.val) := by
        simp only [mul_assoc]
    _ = _ := by rw [a, one_mul, mul_one]

end UnitaryTraceFormula.TwistedFrameProperness
namespace UnitaryTraceFormula
theorem properness_holds : EllipticOrbitProperness := fun h0 hS E _ _ _ N 𝔅 _ _ _ _ _ A q hN => by
  have sa := hS E 𝔅 N A hN
  haveI := sa.2.2.1
  have hz := TwistedFrameProperness.czN h0 hN (TwistedFrameProperness.e' q) q.α (TwistedFrameProperness.rat_e' q)
  exact ⟨UnitaryBaseChange.ConjugationProperness.ellipticOrbitsProperAt_of A sa.2.1 hz (UnitaryBaseChange.UnitaryTorusNorm.torPrp A hN), UnitaryBaseChange.Fn.fin_of (TwistedFrameProperness.e' q) q.α (TwistedFrameProperness.rat_e' q) A h0 hN sa hz⟩
end UnitaryTraceFormula
