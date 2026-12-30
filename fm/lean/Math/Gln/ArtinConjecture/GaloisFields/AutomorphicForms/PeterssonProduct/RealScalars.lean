import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Statement
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.CuspForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Disintegration
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PeriodSlabDisintegration
open DworkFamily.St ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGaloisProofs.a12_conj
variable {k : Fld} [NumberField k] [IsCMField k]

def RealScalarsInfiniteAdele : ℝ →+* InfiniteAdeleRing k :=
  RingHom.pi fun w =>
    ((ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm : ℂ →+* w.Completion).comp Complex.ofRealHom

theorem continuous_realScalarsInfiniteAdele : Continuous (RealScalarsInfiniteAdele (k := k)) := continuous_pi fun w =>
  (isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.continuous.comp Complex.continuous_ofReal

theorem norm_Rr_infinitePlace (r : ℝ) (w : InfinitePlace k) : ‖RealScalarsInfiniteAdele (k := k) r w‖ = |r| := by
  rw [← (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]
  show ‖(ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w))
    ((ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (r : ℂ))‖ = _
  rw [RingEquiv.apply_symm_apply, Complex.norm_real, Real.norm_eq_abs]

theorem tau_realScalarsInfiniteAdele (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (r : ℝ) : tau c (RealScalarsInfiniteAdele r) = RealScalarsInfiniteAdele r := by
  refine congrFun (Rat.denseRange_cast.equalizer ((tau_cont c hc).comp continuous_realScalarsInfiniteAdele) continuous_realScalarsInfiniteAdele (funext fun q : ℚ => ?_)) r
  show tau c (RealScalarsInfiniteAdele (q : ℝ)) = RealScalarsInfiniteAdele (q : ℝ)
  have h : RealScalarsInfiniteAdele (k := k) (q : ℝ) = algebraMap k (InfiniteAdeleRing k) (q : k) := by
    have h1 := RingHom.ext_iff.1 (Subsingleton.elim ((RealScalarsInfiniteAdele (k := k)).comp (Rat.castHom ℝ))
      ((algebraMap k (InfiniteAdeleRing k)).comp (Rat.castHom k))) q
    simpa using h1
  rw [h, tau_alg c hc, map_ratCast]

def realExpIdele (s : ℝ) : (RamanujanSelberg.Ad k)ˣ where
  val := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (RealScalarsInfiniteAdele (Real.exp s), 1))
  inv := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (RealScalarsInfiniteAdele (Real.exp (-s)), 1))
  val_inv := Prod.ext
    (show RealScalarsInfiniteAdele (Real.exp s) * RealScalarsInfiniteAdele (Real.exp (-s)) = 1 by rw [← map_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, map_one])
    (one_mul _)
  inv_val := Prod.ext
    (show RealScalarsInfiniteAdele (Real.exp (-s)) * RealScalarsInfiniteAdele (Real.exp s) = 1 by rw [← map_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, map_one])
    (one_mul _)

theorem realExpIdele_add (s t : ℝ) : realExpIdele (k := k) (s + t) = realExpIdele s * realExpIdele t :=
  Units.ext (Prod.ext (show RealScalarsInfiniteAdele (Real.exp (s + t)) = RealScalarsInfiniteAdele (Real.exp s) * RealScalarsInfiniteAdele (Real.exp t) by
    rw [← map_mul, Real.exp_add]) (one_mul _).symm)

theorem continuous_realExpIdele : Continuous (realExpIdele (k := k)) :=
  Units.continuous_iff.2 ⟨(continuous_realScalarsInfiniteAdele.comp Real.continuous_exp).prodMk continuous_const,
    (continuous_realScalarsInfiniteAdele.comp (Real.continuous_exp.comp continuous_neg)).prodMk continuous_const⟩

theorem conj_realExpIdele (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (s : ℝ) : c (realExpIdele s).val = (realExpIdele s).val := by
  rw [c_eq c hc, show (realExpIdele (k := k) s).val.1 = RealScalarsInfiniteAdele (Real.exp s) from rfl, tau_realScalarsInfiniteAdele c hc,
    show (realExpIdele (k := k) s).val.2 = 1 from rfl]
  have h : sig c (1 : FiniteAdeleRing (𝓞 k) k) = 1 := by
    have := sig_alg c hc (1 : k)
    simpa using this
  rw [h]
  exact Prod.ext (add_zero _) (zero_add _)

def cst (k : Fld) [NumberField k] : ℝ := ∑ w : InfinitePlace k, (w.mult : ℝ)

theorem ideleNorm_unitR (s : ℝ) : ArtinGaloisProofs.IdeleNormCharacters₂.nA (realExpIdele (k := k) s) = Real.exp (cst k * s) := by
  have h : ArtinGaloisProofs.IdeleNormCharacters₂.fin (realExpIdele (k := k) s) = 1 := Units.ext rfl
  rw [ArtinGaloisProofs.IdeleNormCharacters₂.nA, h, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one, cst, Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [show (realExpIdele (k := k) s).val.1 w = RealScalarsInfiniteAdele (Real.exp s) w from rfl, norm_Rr_infinitePlace, abs_of_pos (Real.exp_pos s),
    ← Real.exp_nat_mul]

theorem cst_pos : 0 < cst k :=
  Finset.sum_pos (fun _ _ => Nat.cast_pos.2 InfinitePlace.mult_pos) Finset.univ_nonempty

variable (g : GlobalChoices k) (N : ℕ)

theorem ab_pos (x : RamanujanSelberg.G k N) : 0 < ab x := by
  rw [ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det]; exact ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_pos₄ _

theorem ab_mul (x y : RamanujanSelberg.G k N) : ab (x * y) = ab x * ab y := by
  simp only [ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det, map_mul, ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_mul₅]

theorem ab_cont : Continuous (ab : RamanujanSelberg.G k N → ℝ) := by
  rw [funext (ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det (k := k) (N := N))]
  exact ArtinGaloisProofs.IdeleNormCharacters₂.continuous_ideleNorm₅.comp
    (Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩)

theorem bar_cont : Continuous (Matrix.GeneralLinearGroup.map (n := Fin N) g.c.toRingHom) :=
  Continuous.units_map (g.c.toRingHom.mapMatrix (m := Fin N)).toMonoidHom (continuous_id.matrix_map g.hc.1)

theorem isClosed_fixedSubgroup_of_t2Space [T2Space (RamanujanSelberg.G k N)] : IsClosed (ConjugationFixedSubgroup g N : Set (RamanujanSelberg.G k N)) :=
  isClosed_eq (bar_cont g N) continuous_id

theorem ab_dia_eq_nA_pow₂ (u : (RamanujanSelberg.Ad k)ˣ) : ab (RamanujanSelberg.blockScalarDiagonal N u : RamanujanSelberg.G k N) = ArtinGaloisProofs.IdeleNormCharacters₂.nA u ^ N := by
  rw [ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det, ArtinGaloisProofs.e_tw.det_diagonal_dia_eq_pow le_rfl]
  induction N with
  | zero => simp [ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_one₄]
  | succ m ih => rw [pow_succ, ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_mul₅, ih, pow_succ]

theorem scalarMatrix_mem_fixedSubgroup (u : (RamanujanSelberg.Ad k)ˣ) (hu : g.c u.val = u.val) : (RamanujanSelberg.blockScalarDiagonal N u : RamanujanSelberg.G k N) ∈ ConjugationFixedSubgroup g N := by
  show Matrix.GeneralLinearGroup.map g.c.toRingHom (RamanujanSelberg.blockScalarDiagonal N u) = RamanujanSelberg.blockScalarDiagonal N u
  refine Units.ext ?_
  show ((RamanujanSelberg.blockScalarDiagonal N u : RamanujanSelberg.G k N).val).map g.c = (RamanujanSelberg.blockScalarDiagonal N u : RamanujanSelberg.G k N).val
  rw [ArtinGaloisProofs.F8B_cen.val_scalarGL, Matrix.diagonal_map (map_zero _)]
  simp [hu]

def split (hN : 0 < N) : Split (RamanujanSelberg.G k N) where
  H := ConjugationFixedSubgroup g N
  L x := Real.log (ab x)
  z s := RamanujanSelberg.blockScalarDiagonal N (realExpIdele (s / (cst k * N)))
  hL := (ab_cont N).log fun x => (ab_pos N x).ne'
  hz := ArtinGaloisProofs.F8B_cen.continuous_scalarGL.comp (continuous_realExpIdele.comp (continuous_id.div_const _))
  L_mul x y := by rw [ab_mul, Real.log_mul (ab_pos N x).ne' (ab_pos N y).ne']
  L_z s := by
    rw [ab_dia_eq_nA_pow₂, ideleNorm_unitR, Real.log_pow, Real.log_exp]
    have h1 := (cst_pos (k := k)).ne'
    have h2 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
  z_add s t := by rw [add_div, realExpIdele_add, ArtinGaloisProofs.F8B_cen.scalarGL_mul₃]
  z_comm s x := (ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm _ x).symm
  z_mem s := scalarMatrix_mem_fixedSubgroup g N _ (conj_realExpIdele g.c g.hc _)

end ArtinGaloisProofs.PeriodSlabDisintegration
