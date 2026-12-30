import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.PairingHeckeAdjoint
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ConjugateStar
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.HeckeAdjointTranslation
open MeasureTheory LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open AutomorphicCohomology (Frm formInnerProduct heckeActionForm HasCompactSupportModLattice IsSmoothForm)
open AutomorphicCohomology.FormInnerProductVanishing (HasBoundedPointwisePairing pi2_cpt formInnerProduct_smul_add_left_of_pointwisePairing formInnerProduct_swap_eq_conj)
open LocallySymmetricDeRham (latticeImage OpenLev)
open AutomorphicCohomology.ConjugateStarOnVectors AutomorphicCohomology.ConjugateStarInnerProduct
section gen
variable {G ι Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Fintype ι] [LinearOrder ι]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] (g : Glob G Gf)

def tr (a : Gf) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x => c (x.1, x.2 * a)

theorem e_mul (x : g.H) (a : Gf) : g.e (x * g.j2 a) = ((g.e x).1, (g.e x).2 * a) := by
  rw [map_mul, UnitaryBaseChange.HarmonicModuleAction.e_j2]
  ext <;> simp

theorem tr_inv {c : Frm G Gf ι δ} (hc : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (a : Gf) :
    ∀ γ ∈ latticeImage g, ∀ x, tr a c (γ * x) = tr a c x := fun γ hγ x => by
  have e : ((γ * x).1, (γ * x).2 * a) = γ * (x.1, x.2 * a) := by ext <;> simp [mul_assoc]
  show c _ = c _
  rw [e, hc γ hγ]

theorem tr_cont {c : Frm G Gf ι δ} (hc : Continuous c) (a : Gf) : Continuous (tr a c) :=
  hc.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))

theorem tr_cpt {c : Frm G Gf ι δ} (hc : HasCompactSupportModLattice (latticeImage g) c) (a : Gf) : HasCompactSupportModLattice (latticeImage g) (tr a c) := by
  obtain ⟨Q, hQ, s⟩ := hc
  refine ⟨(fun q : G × Gf => (q.1, q.2 * a⁻¹)) '' Q, hQ.image (continuous_fst.prodMk (continuous_snd.mul continuous_const)), fun x hx => ?_⟩
  obtain ⟨γ, hγ, q, hq, e⟩ := s (x.1, x.2 * a) hx
  refine ⟨γ, hγ, _, Set.mem_image_of_mem _ hq, ?_⟩
  have e1 : x.1 = γ.1 * q.1 := congrArg Prod.fst e
  have e2 : x.2 * a = γ.2 * q.2 := congrArg Prod.snd e
  ext
  · exact e1
  · show x.2 = γ.2 * (q.2 * a⁻¹)
    rw [← mul_assoc, ← e2, mul_inv_cancel_right]

theorem innr_rightTranslate_left {c f : Frm G Gf ι δ} (ic : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x)
    (iF : ∀ γ ∈ latticeImage g, ∀ x, f (γ * x) = f x) (a : Gf) :
    formInnerProduct g (tr a c) f = formInnerProduct g c (tr a⁻¹ f) := by
  let F : g.H → ℂ := fun x => ∑ P, c (g.e x) P * conj (tr a⁻¹ f (g.e x) P)
  have hF : ∀ γ ∈ g.Γ, ∀ x, F (γ * x) = F x := fun γ hγ x => by
    have hm : g.e γ ∈ latticeImage g := ⟨γ, hγ, rfl⟩
    simp only [F]
    rw [map_mul, ic _ hm, tr_inv g iF a⁻¹ _ hm]
  have h := SymplecticTransfer.WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right g.hD hF (g.j2 a)
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [F, e_mul, tr, mul_inv_cancel_right]

theorem heckeAction_add₃ (S T : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι δ) : heckeActionForm (S + T) c = heckeActionForm S c + heckeActionForm T c := by
  funext x
  simp [heckeActionForm, map_add]

theorem heckeAction_zero₃ (c : Frm G Gf ι δ) : heckeActionForm (0 : MonoidAlgebra ℂ Gf) c = 0 := by
  funext x
  simp [heckeActionForm, map_zero]

theorem heckeAction_single (a : Gf) (s : ℂ) (c : Frm G Gf ι δ) : heckeActionForm (MonoidAlgebra.single a s) c = s • tr a c := by
  funext x
  exact ArithmeticGroupCohomology.transl_single a s (fun y => c (x.1, y)) x.2

theorem groupAlgebraAdjoint_add (S T : MonoidAlgebra ℂ Gf) : ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint (S + T) = ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint S + ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint T := by
  unfold ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp)

theorem groupAlgebraAdjoint_single (a : Gf) (s : ℂ) :
    ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint (MonoidAlgebra.single a s) = MonoidAlgebra.single a⁻¹ (conj s) := by
  unfold ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

theorem groupAlgebraAdjoint_zero : ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint (0 : MonoidAlgebra ℂ Gf) = 0 := by
  simp [ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint]

theorem pi2_add {a a' b : Frm G Gf ι δ} (s : ℂ) (h : HasBoundedPointwisePairing g a b) (h' : HasBoundedPointwisePairing g a' b) : HasBoundedPointwisePairing g (s • a + a') b := by
  obtain ⟨ca, cb, C, hC⟩ := h
  obtain ⟨ca', -, C', hC'⟩ := h'
  refine ⟨(ca.const_smul s).add ca', cb, ‖s‖ * C + C', fun x => ?_⟩
  have e : pair ((s • a + a') x) (b x) = s * pair (a x) (b x) + pair (a' x) (b x) := by
    simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hC' x))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg s)

theorem pi2_swap {a b : Frm G Gf ι δ} (h : HasBoundedPointwisePairing g a b) : HasBoundedPointwisePairing g b a := by
  obtain ⟨ca, cb, C, hC⟩ := h
  refine ⟨cb, ca, C, fun x => ?_⟩
  have e : pair (b x) (a x) = conj (pair (a x) (b x)) := by
    simp only [pair, map_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun P _ => mul_comm _ _
  rw [e, RCLike.norm_conj]
  exact hC x

theorem pi2_zero {b : Frm G Gf ι δ} (hb : Continuous b) : HasBoundedPointwisePairing g 0 b :=
  ⟨continuous_const, hb, 0, fun x => by simp [pair]⟩

theorem innr_zero_left (b : Frm G Gf ι δ) : formInnerProduct g 0 b = 0 := by simp [formInnerProduct]

theorem adj {c f : Frm G Gf ι δ} (cc : Continuous c) (cf : Continuous f)
    (ic : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (iF : ∀ γ ∈ latticeImage g, ∀ x, f (γ * x) = f x)
    (cs : HasCompactSupportModLattice (latticeImage g) c) (T : MonoidAlgebra ℂ Gf) :
    HasBoundedPointwisePairing g (heckeActionForm T c) f ∧ HasBoundedPointwisePairing g c (heckeActionForm (ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint T) f) ∧
      formInnerProduct g (heckeActionForm T c) f = formInnerProduct g c (heckeActionForm (ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint T) f) := by
  induction T using MonoidAlgebra.induction_linear with
  | zero =>
    rw [groupAlgebraAdjoint_zero, heckeAction_zero₃, heckeAction_zero₃, innr_zero_left, formInnerProduct_swap_eq_conj, innr_zero_left, map_zero]
    exact ⟨pi2_zero g cf, pi2_swap g (pi2_zero g cc), rfl⟩
  | single a s =>
    have h1 : HasBoundedPointwisePairing g (tr a c) f := pi2_cpt (tr_cont cc a) cf (tr_inv g ic a) iF (.inl (tr_cpt g cs a))
    have h2 : HasBoundedPointwisePairing g c (tr a⁻¹ f) := pi2_cpt cc (tr_cont cf a⁻¹) ic (tr_inv g iF a⁻¹) (.inl cs)
    rw [groupAlgebraAdjoint_single, heckeAction_single, heckeAction_single]
    refine ⟨by simpa using pi2_add g s h1 (pi2_zero g cf), by
      simpa using pi2_swap g (pi2_add g (conj s) (pi2_swap g h2) (pi2_zero g cc)), ?_⟩
    rw [← add_zero (s • tr a c), formInnerProduct_smul_add_left_of_pointwisePairing s h1 (pi2_zero g cf), innr_zero_left, add_zero]
    rw [formInnerProduct_swap_eq_conj (conj s • tr a⁻¹ f) c, ← add_zero (conj s • tr a⁻¹ f),
      formInnerProduct_smul_add_left_of_pointwisePairing (conj s) (pi2_swap g h2) (pi2_zero g cc), innr_zero_left, add_zero, map_mul, Complex.conj_conj,
      ← formInnerProduct_swap_eq_conj, innr_rightTranslate_left g ic iF a]
  | add S T hS hT =>
    obtain ⟨hS1, hS2, hS3⟩ := hS
    obtain ⟨hT1, hT2, hT3⟩ := hT
    rw [groupAlgebraAdjoint_add, heckeAction_add₃, heckeAction_add₃]
    refine ⟨by simpa using pi2_add g 1 hS1 hT1, by
      simpa using pi2_swap g (pi2_add g 1 (pi2_swap g hS2) (pi2_swap g hT2)), ?_⟩
    have eL := formInnerProduct_smul_add_left_of_pointwisePairing 1 hS1 hT1
    have eR := formInnerProduct_smul_add_left_of_pointwisePairing 1 (pi2_swap g hS2) (pi2_swap g hT2)
    rw [one_smul, one_mul] at eL eR
    rw [eL, formInnerProduct_swap_eq_conj (heckeActionForm (ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint S) f + heckeActionForm (ArtinGalois.HarmonicCochainModel.groupAlgebraAdjoint T) f) c, eR, map_add, ← formInnerProduct_swap_eq_conj, ← formInnerProduct_swap_eq_conj, hS3, hT3]

theorem cont_lev {L : ArithmeticGroupCohomology.Level ℂ Gf} (ol : OpenLev L) {c : Frm G Gf ι δ} (hy : ∀ y, Continuous fun x => c (x, y))
    (lev : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x) : Continuous c := by
  obtain ⟨-, J, oJ, -, h, hJ⟩ := ol
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hn : (fun x : G × Gf => x₀.2⁻¹ * x.2) ⁻¹' (J : Set Gf) ∈ nhds x₀ :=
    (oJ.preimage (continuous_const.mul continuous_snd)).mem_nhds (by simp [J.one_mem])
  refine ((hy x₀.2).comp continuous_fst).continuousAt.congr ?_
  filter_upwards [hn] with x hx
  have e := lev ⟨x₀.2⁻¹ * x.2, h hx⟩ (x.1, x₀.2)
  rw [hJ _ hx] at e
  simp only [mul_inv_cancel_left, Units.val_one, one_smul] at e
  exact e.symm
end gen
end ArtinGaloisProofs.HeckeAdjointTranslation

namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

set_option maxHeartbeats 800000 in
theorem heckeAdjointHarmonic_holds : ArtinGalois.HarmonicCochainModel.HeckeAdjointHarmonic := by
  intro hIn B D Uw S A M i hr hh T c hc y hy
  have ol : LocallySymmetricDeRham.OpenLev (AutomorphicCohomology.pulledBackGeneralLinearLevel (E := D.K) (n := M.n) M.L) :=
    (ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds D.K M.n M.l M.u M.L M.S0 M.hLev).1
  have cf : Continuous (hr y) := by
    refine continuous_pi fun p => ?_
    obtain ⟨φ, -, e⟩ := hh.rep y p
    have h := φ.2.1.comp M.u.d.g.e.symm.continuous
    refine h.congr fun x => ?_
    exact (e _).trans (congrArg (fun z => hr y z p) (M.u.d.g.e.apply_symm_apply x))
  have iF : ∀ γ ∈ LocallySymmetricDeRham.latticeImage M.u.d.g, ∀ x, hr y (γ * x) = hr y x := by
    rintro _ ⟨γ, hγ, rfl⟩ x
    funext p
    obtain ⟨φ, -, e⟩ := hh.rep y p
    have h := φ.2.2.1 γ hγ (M.u.d.g.e.symm x)
    rw [e, e, map_mul, ContinuousMulEquiv.apply_symm_apply] at h
    exact h
  have cc : Continuous c := ArtinGaloisProofs.HeckeAdjointTranslation.cont_lev ol (fun z => (hc.1.2 z).cont) hc.1.1.lev
  exact (ArtinGaloisProofs.HeckeAdjointTranslation.adj M.u.d.g cc cf hc.1.1.inv iF hc.2.2.2 T).2.2
end ArtinGalois.HarmonicCochainModel
