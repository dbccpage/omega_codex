import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.EntryBounds
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.CompactFiniteness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.DifferenceOperator
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.Commutation
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev localComponentGL)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.ReproducedFormModerateGrowth
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGalois.ArchimedeanStandardDatum (GiN ιN SymmetricSpaceGL₂ GeneralLinearDatum₂ fN δN loI)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel Form IsEquivariantForm Frm SqI formSmoothing heckeActionForm)
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open AutomorphicCohomology.SmoothingKernelForm
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem orb {H : Type} [Group H] (U : Subgroup H) (g : H) : MulAction.orbit U (g : H ⧸ U) = UnitaryTraceComparison.dc U g := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.1, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
theorem inc_eq {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (w : Pl E) (g : GLv (Fin N) w) : UnitaryTraceFormula.inc w g = localToAdelicGL w g := by
  refine Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  have key : SimpleTraceFormula.cp u (UnitaryTraceFormula.inc w g) = localComponentGL u (localToAdelicGL w g) := by
    by_cases h : u = w
    · subst h
      rw [(TwistedTraceFormula.HeckeCommutation.inc_spec u g).1]
      exact Units.ext (Matrix.ext fun _ _ => (AutomorphicRepresentationsGL.ev_update_self _ _ _).symm)
    · rw [(TwistedTraceFormula.HeckeCommutation.inc_spec w g).2 u h]
      exact (Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
        simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev u)]))).symm
  exact congrArg (fun x : GL (Fin N) (Fv E u) => x.val a b) key
theorem zGrowM (u : GeneralLinearDatum₂ l) {L : Level ℂ (GfN E n)} {ψ : Frm (GiN E n) (GfN E n) (ιN E n) (δN l)}
    {Φ : GiN E n → Matrix (Finset (ιN E n)) (Finset (ιN E n)) ℝ} (hO : OpenLev L)
    (hF : Form u.w u.Γ L ψ) (hq : SqI u.d.g ψ) (hE : EulerPoincareKernel (SymmetricSpaceGL₂ E n) u.d.g.μG Φ) (hs : formSmoothing u.w u.d.g.μG Φ ψ = ψ)
    (p : Finset (ιN E n) × δN l) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) (FormEntryFunction₂ u ψ p) ∧ TwistedTraceFormula.S.HUm (FormEntryFunction₂ u ψ p) := by
  obtain ⟨hun, J, Jo, Jc, hJ, hχ⟩ := hO
  haveI := u.d.g.hG
  have inv : ∀ (x : GiN E n × GfN E n), ∀ y ∈ J, ψ (x.1, x.2 * y) = ψ x := fun x y hy => by
    have := hF.1.lev ⟨y, hJ hy⟩ x
    rw [hχ y hy] at this
    simpa using this
  have sm : ∀ y, Continuous fun x => ψ (x, y) := fun y => (hF.2 y).cont
  have cψ : Continuous ψ := cont_frm sm Jo J.one_mem fun x y v hv => inv (x, y) v hv
  let Gg : u.d.g.H → Finset (ιN E n) × δN l → ℂ := fun a => ψ (u.d.g.e a)
  have hc : ∀ p, Continuous fun a => Gg a p := fun p => (continuous_apply p).comp (cψ.comp u.d.g.e.continuous)
  have linv : ∀ γ ∈ u.d.g.Γ, ∀ a, Gg (γ * a) = Gg a := fun γ hγ a => by
    show ψ (u.d.g.e (γ * a)) = _
    rw [map_mul]
    exact hF.1.inv _ ⟨γ, hγ, rfl⟩ _
  have jn : ∀ y ∈ J, ∀ a p, Gg (a * u.d.g.j2 y) p = Gg a p := fun y hy a p => by
    have e : u.d.g.e (a * u.d.g.j2 y) = ((u.d.g.e a).1, (u.d.g.e a).2 * y) := by
      rw [map_mul]
      have : u.d.g.e (u.d.g.j2 y) = (1, y) := u.d.g.e.apply_symm_apply _
      rw [this]
      exact Prod.ext (mul_one _) rfl
    show ψ _ p = ψ _ p
    rw [e, inv _ y hy]
  have jm : ∀ a z, u.d.g.e (a * u.d.g.j1 z) = ((u.d.g.e a).1 * z, (u.d.g.e a).2) := fun a z => by
    rw [map_mul]
    have : u.d.g.e (u.d.g.j1 z) = (z, 1) := u.d.g.e.apply_symm_apply _
    rw [this]
    exact Prod.ext rfl (mul_one _)
  have sq := sq_ent (fun p => (hc p).aestronglyMeasurable) hq
  have hv : ∀ a p, Gg a p = ∑ q, ∫ z, kroneckerKernelEntry u.w Φ p q z * Gg (a * u.d.g.j1 z) q ∂u.d.μG := fun a p => by
    have := smoo_apply_eq_sum_integral u.w hE (c := ψ) sm (u.d.g.e a) p
    rw [hs] at this
    refine this.trans (Finset.sum_congr rfl fun q _ => integral_congr_ae (.of_forall fun z => ?_))
    show _ * ψ _ q = _ * ψ _ q
    rw [jm]
  have αc := continuous_kroneckerKernelEntry u.w hE
  have αs := hasCompactSupport_kroneckerKernelEntry u.w hE
  have mg := moderateGrowth_of_kernel_reproduces hc linv Jo Jc J.one_mem (fun y hy a p => by rw [jn y hy]) sq αc αs hv
  exact ⟨mg p, hUm hc mg (Jo.mem_nhds J.one_mem) jn αc αs (fun p q x => exists_contDiff_kroneckerKernelEntry_eq u.w hE p q x) hv p⟩
theorem zHk (u : GeneralLinearDatum₂ l) (L : Level ℂ (GLa E (n + 1))) (S : Finset (Pl E)) ψ (v : Pl E) (k : ℕ) (c : ℂ)
    (hk : heckeActionForm (AutomorphicCohomology.tN v k) ψ = c • ψ) (p) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) :
    TwistedTraceFormula.S.hR v k (fun y => FormEntryFunction₂ u ψ p (a.1, y)) a.2 = c * FormEntryFunction₂ u ψ p a := by
  have hf := TwistedTraceFormula.HeckeCommutation.finite_doubleCoset_integralGL (N := n + 1) v (UnitaryTraceFormula.tk v (n + 1) k)
  have h := congrFun (congrFun hk (u.d.g.e a)) p
  have e : ∀ s : GLv (Fin (n + 1)) v ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)),
      u.d.g.e ((a.1, a.2 * UnitaryTraceFormula.inc v s.out) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) =
        ((u.d.g.e a).1, (u.d.g.e a).2 * (e0 E (n + 1)).symm (localToAdelicGL v s.out)) := fun s => by
    have e1 : ((a.1, a.2 * UnitaryTraceFormula.inc v s.out) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) = a * (1, UnitaryTraceFormula.inc v s.out) :=
      Prod.ext (mul_one _).symm rfl
    have e2 : u.d.g.e ((1, UnitaryTraceFormula.inc v s.out) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) = (1, (e0 E (n + 1)).symm (localToAdelicGL v s.out)) :=
      Prod.ext (by simp [eH_fst_eq_eI]) (by simp [eH_snd_eq_symm_snd, inc_eq])
    rw [e1, map_mul, e2]
    exact Prod.ext (mul_one _) rfl
  have T : heckeActionForm (AutomorphicCohomology.tN v k) ψ (u.d.g.e a) p =
      ∑ s ∈ hf.toFinset, ψ ((u.d.g.e a).1, (u.d.g.e a).2 * (e0 E (n + 1)).symm (localToAdelicGL v s.out)) p := by
    unfold heckeActionForm AutomorphicCohomology.tN ArithmeticGroupCohomology.dbl
    rw [orb, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ArithmeticGroupCohomology.transl_single, one_smul]
    rfl
  rw [TwistedTraceFormula.S.hR, finsum_mem_eq_finite_toFinset_sum _ hf]
  show ∑ s ∈ hf.toFinset, ψ (u.d.g.e ((a.1, a.2 * UnitaryTraceFormula.inc v s.out) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))) p = c * ψ (u.d.g.e a) p
  simp only [e]
  rw [← T, h]
  rfl
end ArtinGaloisProofs.ReproducedFormModerateGrowth
