import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.ArchimedeanMajorant
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.PureTensorModification
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.TwistsAndNonvanishing
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.RectangularMatrices
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ContDiff
open AutomorphicRepresentationsGL (Cusp RP CP Wh Hecke adelicDet chC localIdeleEmbedding₂)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal pW Adm AeS ψb lc rI uI)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def cX (ξ : Hecke K) (g : G K n) : ℂ := (ξ.χ (adelicDet g) : ℂ)
theorem heckeCharDet_mul (ξ : Hecke K) (a b : G K n) : cX ξ (a * b) = cX ξ a * cX ξ b := by
  simp [cX, AutomorphicRepresentationsGL.adelicDet_mul]
theorem unr_ae (ξ : Hecke K) : ∀ᶠ v in cofinite, ∀ x : (Fv K v)ˣ, ‖x.val‖ = 1 → ξ.loc v x = 1 := by
  obtain ⟨α, a⟩ := RankinSelbergTheory.C4.ae_hecke ξ.cusp
  exact a.mono fun v h x hx => (RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.sphChar K ξ v (α v) h).1 x hx
theorem det_ev (r : GF K n) (v : Pl K) : GeneralLinearGroup.det (cp v r) = RankinSelbergTheory.EisensteinWhittakerGL2.evU v (GeneralLinearGroup.det r) :=
  Units.ext (by
    show ((cp v r).val).det = AutomorphicRepresentationsGL.ev v r.val.det
    exact ((AutomorphicRepresentationsGL.ev v).map_det r.val).symm)
theorem fin_det (ξ : Hecke K) (r : GF K n) : (Function.mulSupport fun v : Pl K => (ξ.loc v (GeneralLinearGroup.det (cp v r)) : ℂ)).Finite ∧
    (ξ.χ (1, GeneralLinearGroup.det r) : ℂ) = ∏ᶠ v, (ξ.loc v (GeneralLinearGroup.det (cp v r)) : ℂ) := by
  simp only [det_ev]
  exact RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.finChar1 ξ _
theorem lev_ker (ξ : Hecke K) : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ ∀ u ∈ U, ξ.χ (1, GeneralLinearGroup.det u) = 1 := by
  have e := unr_ae ξ
  set S := e.toFinset with hS
  let U : Subgroup (GF K n) := AutomorphicRepresentationsGL.Loc.Kf K (Fin n) ⊓ ⨅ v ∈ S, (((ξ.loc v).comp (GeneralLinearGroup.det (n := Fin n))).ker).comap (cp v)
  refine ⟨U, Subgroup.isOpen_of_mem_nhds (g := 1) U ?_, fun u hu => ?_⟩
  · have A := (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open (K := K) (n := n)).mem_nhds (one_mem _)
    have B : (⋂ v ∈ S, (cp v) ⁻¹' (((ξ.loc v).comp (GeneralLinearGroup.det (n := Fin n))).ker : Set (GLv (Fin n) v))) ∈ 𝓝 (1 : GF K n) :=
      (Filter.biInter_finset_mem S).2 fun v _ => ((LocalCoefficients.BaseChangeRankOne.ker_open (ι := Fin n) (ξ.loc_cont v)).preimage (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v)).mem_nhds (by simp [one_mem])
    refine Filter.mem_of_superset (Filter.inter_mem A B) fun g hg => Subgroup.mem_inf.2 ⟨hg.1, ?_⟩
    refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun h => ?_
    exact Set.mem_iInter₂.1 hg.2 v h
  · obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hu
    refine Units.ext ?_
    rw [(fin_det ξ u).2, Units.val_one]
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    by_cases c : v ∈ S
    · have := (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h2 v) c)
      have e1 : ξ.loc v (GeneralLinearGroup.det (cp v u)) = 1 := this
      rw [e1, Units.val_one]
    · have e1 : ∀ x : (Fv K v)ˣ, ‖x.val‖ = 1 → ξ.loc v x = 1 := not_not.1 fun z => c ((Set.Finite.mem_toFinset e).2 z)
      have h3 : ‖(cp v u).val.det‖ = 1 := SymplecticTransfer.norm_det_K (AutomorphicRepresentationsGL.Loc.mem_Kf.1 h1 v)
      have h4 : ξ.loc v (GeneralLinearGroup.det (cp v u)) = 1 := e1 _ h3
      rw [h4, Units.val_one]
theorem det_unipotent_eq_one (u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1) : adelicDet u.1.1 = 1 := by
  have hu : SymplecticTransfer.UniT (LocalHarmonicAnalysis.FlathNumberField.jG u.1.1) := LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.1 u.2)
  have : (LocalHarmonicAnalysis.FlathNumberField.jG u.1.1).val.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j h => (hu i j (le_of_lt h)).trans (one_apply_ne (ne_of_gt h)))]
    simp [fun i => hu i i le_rfl]
  exact LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, this, map_one])
theorem whittaker_mul_heckeCharDet (χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ) (φ : G K n → ℂ) (ξ : Hecke K) (g : G K n) :
    PartialWhittakerCoefficient χ 1 (fun g => φ g * cX ξ g) g = PartialWhittakerCoefficient χ 1 φ g * cX ξ g := by
  simp only [PartialWhittakerCoefficient]
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have : cX ξ (u.1.1 * g) = cX ξ g := by rw [cX, AutomorphicRepresentationsGL.adelicDet_mul, det_unipotent_eq_one u, one_mul]; rfl
  simp only [this]
  ring
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ContDiff
open AutomorphicRepresentationsGL (Cusp RP CP Wh Hecke adelicDet chC localIdeleEmbedding₂ twC)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal pW Adm AeS ψb lc rI uI RightDerivativesBounded₂ ArchimedeanMatrixAlgebra₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
open DedekindConjecture (Pure IsUnipotentEquivariant₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def ArchimedeanMatrixTwist (l : CP K → ℤ) (z : CP K → ℂ) (M : ArchimedeanMatrixAlgebra₂ K n) : ℂ := ∏ w, chC (l w) (z w) (M.2 w).det
theorem Cc_c (l : CP K → ℤ) (z : CP K → ℂ) : ContDiffOn ℝ ∞ (ArchimedeanMatrixTwist l z : ArchimedeanMatrixAlgebra₂ K n → ℂ) (range rI) := by
  refine contDiffOn_prod fun w _ => ?_
  have a : ContDiff ℝ ∞ fun M : ArchimedeanMatrixAlgebra₂ K n => (M.2 w).det := AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries fun i j => by
    let L : ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] ℂ := { toFun := fun M => M.2 w i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (LinearMap.toContinuousLinearMap L).contDiff
  refine (AutomorphicRepresentationsGL.Loc.contDiffOn_complexCharHom (l w) (z w)).comp a.contDiffOn ?_
  rintro _ ⟨h, rfl⟩
  exact (h.2 w).det_ne_zero
variable [IsTotallyComplex K]
theorem cX_mk_one_eq_Cc {ξ : Hecke K} {e u l z} (hξ : ArchimedeanWhittakerTheory.HasHeckeInfinityType ξ e u l z) (h : ArchimedeanGL₃ K n) : cX ξ ((h, 1) : G K n) = ArchimedeanMatrixTwist l z (rI h) := by
  have := empty_case (K := K)
  have e1 : adelicDet ((h, 1) : G K n) = ((fun w => GeneralLinearGroup.det (h.1 w), fun w => GeneralLinearGroup.det (h.2 w)), 1) :=
    Prod.ext rfl (map_one _)
  rw [cX, e1, hξ]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rfl
theorem norm_cX_eq_one {ξ : Hecke K} (uξ : ArchimedeanWhittakerTheory.UHe ξ) (g : G K n) : ‖cX ξ g‖ = 1 := uξ _
theorem sc_tw {ξ : Hecke K} {e u l z} (hξ : ArchimedeanWhittakerTheory.HasHeckeInfinityType ξ e u l z) (uξ : ArchimedeanWhittakerTheory.UHe ξ) {τ : Cusp K (Fin n)} {φ : G K n → ℂ} (m : φ ∈ τ.1) (s : IsSmoothBoundedCuspidal φ) :
    IsSmoothBoundedCuspidal fun g => φ g * cX ξ g := by
  have m₁ : (fun g => φ g * cX ξ g) ∈ (τ.tw ξ).1 := RankinSelbergTheory.CuspFormTwists.tw_mem τ ξ m
  have key : ∀ g, EqOn (lc (fun g => φ g * cX ξ g) g) (cX ξ g • fun M => lc φ g M * ArchimedeanMatrixTwist l z M) (range rI) := by
    rintro g _ ⟨h, rfl⟩
    simp only [lc, RankinSelbergTheory.L2.unitOf_archimedeanMatrix, Pi.smul_apply, smul_eq_mul]
    rw [heckeCharDet_mul, cX_mk_one_eq_Cc hξ]
    ring
  have cm : ∀ g, ContDiffOn ℝ ∞ (fun M => lc φ g M * ArchimedeanMatrixTwist l z M) (range rI) := fun g => (s.sm g).mul (Cc_c l z)
  have o : IsOpen (range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n)) := RankinSelbergTheory.L2.isOpen_range_archimedeanMatrix
  have h1 : (1 : ArchimedeanMatrixAlgebra₂ K n) ∈ range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := ⟨1, map_one _⟩
  refine { toCu := RankinSelbergTheory.A1.cu_of_mem_cusp (τ.tw ξ) m₁, sm := fun g => ((cm g).const_smul (cX ξ g)).congr fun x hx => key g hx, lev := ?_, bd := fun k => ?_ }
  · obtain ⟨U₁, o₁, f₁⟩ := s.lev
    obtain ⟨U₂, o₂, f₂⟩ := lev_ker (K := K) (n := n) ξ
    refine ⟨U₁ ⊓ U₂, by rw [Subgroup.coe_inf]; exact o₁.inter o₂, fun u hu g => ?_⟩
    have e2 : cX ξ ((1, u) : G K n) = 1 := by
      have e1 : adelicDet ((1, u) : G K n) = (1, GeneralLinearGroup.det u) := Prod.ext (Prod.ext (funext fun w => map_one _) (funext fun w => map_one _)) rfl
      rw [cX, e1, f₂ u hu.2, Units.val_one]
    simp only [heckeCharDet_mul, e2, mul_one, f₁ u hu.1 g]
  · obtain ⟨B, hB⟩ := s.bd k
    have B0 : 0 ≤ B := RankinSelbergTheory.A1.RightDerivativesBounded.nn hB
    set D : ℝ := ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (ArchimedeanMatrixTwist l z : ArchimedeanMatrixAlgebra₂ K n → ℂ) 1‖ with hD
    have D0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨(k + 1) * (2 ^ k * B * D), fun i hi g => ?_⟩
    have ud := o.uniqueDiffOn (𝕜 := ℝ)
    rw [← iteratedFDerivWithin_of_isOpen i o h1, iteratedFDerivWithin_congr (key g) h1 i,
      iteratedFDerivWithin_const_smul_apply (((cm g).contDiffWithinAt h1).of_le (by exact_mod_cast le_top)) ud h1, norm_smul, norm_cX_eq_one uξ, one_mul]
    refine (norm_iteratedFDerivWithin_mul_le (s.sm g) (Cc_c l z) ud h1 (by exact_mod_cast le_top)).trans ?_
    have T : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (lc φ g) (range rI) 1‖ *
        ‖iteratedFDerivWithin ℝ (i - j) (ArchimedeanMatrixTwist l z : ArchimedeanMatrixAlgebra₂ K n → ℂ) (range rI) 1‖ ≤ 2 ^ k * B * D := fun j hj => by
      have j' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [iteratedFDerivWithin_of_isOpen j o h1, iteratedFDerivWithin_of_isOpen (i - j) o h1]
      have a1 : (i.choose j : ℝ) ≤ 2 ^ k := by
        exact_mod_cast (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by norm_num) hi)
      have a2 := hB j (j'.trans hi) g
      have a3 : ‖iteratedFDeriv ℝ (i - j) (ArchimedeanMatrixTwist l z : ArchimedeanMatrixAlgebra₂ K n → ℂ) 1‖ ≤ D :=
        Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (ArchimedeanMatrixTwist l z : ArchimedeanMatrixAlgebra₂ K n → ℂ) 1‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.2 (by omega))
      gcongr
    calc _ ≤ ∑ j ∈ Finset.range (i + 1), 2 ^ k * B * D := Finset.sum_le_sum T
      _ = (i + 1) * (2 ^ k * B * D) := by simp
      _ ≤ _ := by
        have : (i : ℝ) ≤ k := by exact_mod_cast hi
        gcongr
theorem Xt_mul_left_of_inN (l : CP K → ℤ) (t : CP K → ℝ) {u : ArchimedeanGL₃ K n} (hu : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u) (g : ArchimedeanGL₃ K n) : ArchimedeanDetTwist l t (u * g) = ArchimedeanDetTwist l t g := by
  simp only [ArchimedeanDetTwist]
  refine Finset.prod_congr rfl fun v _ => ?_
  have : ((u * g).2 v).val.det = (g.2 v).val.det := ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.glDet_unipotent_mul (hu.2 v) (g.2 v)
  rw [this]
theorem Xt_eq_Cc_mul_I (l : CP K → ℤ) (t : CP K → ℝ) (h : ArchimedeanGL₃ K n) : ArchimedeanDetTwist l t h = ArchimedeanMatrixTwist l (fun w => t w * Complex.I) (rI h) := rfl
theorem mul_char_det_mem_whittakerModel_twist {v : Pl K} {ρ : AutomorphicComparison.Rp (GLv (Fin n) v)} {ψ} {W : GLv (Fin n) v → ℂ} (h : W ∈ Wh ρ ψ) (c : (Fv K v)ˣ →* ℂˣ) :
    (fun g => W g * (c (GeneralLinearGroup.det g) : ℂ)) ∈ Wh (twC ρ (c.comp GeneralLinearGroup.det)) ψ := by
  obtain ⟨Λ, a, y, rfl⟩ := h
  refine ⟨Λ, fun u hu y => ?_, y, funext fun g => ?_⟩
  · have d : GeneralLinearGroup.det u = 1 := Units.ext (by
      show u.val.det = 1
      rw [det_of_isUpperTriangular (fun i j h => (hu i j (le_of_lt h)).trans (one_apply_ne (ne_of_gt h)))]
      simp [fun i => hu i i le_rfl])
    show Λ (((c (GeneralLinearGroup.det u) : ℂˣ) : ℂ) • ρ.π u y) = _
    rw [d, map_one, Units.val_one, one_smul]
    exact a u hu y
  · show _ = Λ (((c (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • ρ.π g y)
    rw [map_smul, smul_eq_mul, mul_comm]
theorem pure_tw {ξ : Hecke K} {e u l t} (hξ : ArchimedeanWhittakerTheory.HasHeckeInfinityType ξ e u l fun w => t w * Complex.I) (uξ : ArchimedeanWhittakerTheory.UHe ξ) {τ : Cusp K (Fin n)} {φ : G K n → ℂ} {w W}
    (h : Pure false τ φ w W) : Pure false (τ.tw ξ) (fun g => φ g * cX ξ g) (fun x => w x * ArchimedeanDetTwist l t x)
      (fun v g => W v g * (ξ.loc v (GeneralLinearGroup.det g) : ℂ)) := by
  obtain ⟨hm, hs, hA, he, wc, wN⟩ := h
  have aes : AeS fun v (g : GLv (Fin n) v) => W v g * (ξ.loc v (GeneralLinearGroup.det g) : ℂ) := by
    filter_upwards [hA.2, unr_ae ξ] with v a b
    refine ⟨by simp [a.1], fun k hk g => ?_⟩
    have h3 : ‖k.val.det‖ = 1 := SymplecticTransfer.norm_det_K hk
    have h4 : ξ.loc v (GeneralLinearGroup.det k) = 1 := b _ h3
    rw [a.2 k hk, map_mul, map_mul, h4, mul_one]
  refine ⟨RankinSelbergTheory.CuspFormTwists.tw_mem τ ξ hm, sc_tw hξ uξ hm hs, ⟨fun v => ?_, aes⟩, funext fun g => ?_, wc.mul (continuous_Xt l t), fun u' hu' x => ?_⟩
  · have L := LocalCoefficients.locF_holds K n τ v
    have L' := LocalCoefficients.locF_holds K n (τ.tw ξ) v
    rw [← UnitaryLift.La.Wh_eq_of_rIso (L'.2.2.1 _ (L.2.2.2.1 ξ)) (ψb false v)]
    exact mul_char_det_mem_whittakerModel_twist (hA.1 v) (ξ.loc v)
  · rw [whittaker_mul_heckeCharDet, he]
    have e1 : g = (g.1, 1) * (1, g.2) := Prod.ext (by simp) (by simp)
    have e2 : cX ξ ((1, g.2) : G K n) = (ξ.χ (1, GeneralLinearGroup.det g.2) : ℂ) := by
      have e1 : adelicDet ((1, g.2) : G K n) = (1, GeneralLinearGroup.det g.2) :=
        Prod.ext (Prod.ext (funext fun w => map_one _) (funext fun w => map_one _)) rfl
      rw [cX, e1]
    have e3 : cX ξ g = ArchimedeanDetTwist l t g.1 * ∏ᶠ v, (ξ.loc v (GeneralLinearGroup.det (cp v g.2)) : ℂ) := by
      conv_lhs => rw [e1]
      rw [heckeCharDet_mul, cX_mk_one_eq_Cc hξ, e2, (fin_det ξ g.2).2]
      rfl
    rw [e3]
    simp only [pW]
    rw [finprod_mul_distrib (RankinSelbergTheory.LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS hA.2 g.2) (fin_det ξ g.2).1]
    ring
  · show w (u' * x) * ArchimedeanDetTwist l t (u' * x) = _ * (w x * ArchimedeanDetTwist l t x)
    rw [wN u' hu' x, Xt_mul_left_of_inN l t hu']
    ring
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
open AutomorphicRepresentationsGL (Cusp RP CP chC)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
open DedekindConjecture (zI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem complexCharacter_inv_eq_neg (k : ℤ) (u : ℂ) {x : ℂ} (h : x ≠ 0) : chC k u x⁻¹ = chC (-k) (-u) x := by
  have a : chC k u x⁻¹ * chC k u x = 1 := by
    have := map_mul (AutomorphicRepresentationsGL.Loc.complexCharHom k u) x⁻¹ x
    rw [inv_mul_cancel₀ h, map_one] at this
    exact this.symm
  have b := CyclicBaseChange.I.NRAISp.chC_cancel k u h
  have c : chC k u x ≠ 0 := fun z => by simp [z] at a
  exact mul_right_cancel₀ c (a.trans (by rw [mul_comm]; exact b.symm))
theorem complexCharacter_eq_of_norm_eq_one (k : ℤ) (u : ℂ) {x : ℂ} (h : ‖x‖ = 1) : chC k u x = chC k 0 x := by
  simp [chC, h]
theorem Xt_zero_zero_eq_one (h : ArchimedeanGL₃ K n) : ArchimedeanDetTwist (0 : CP K → ℤ) (0 : CP K → ℝ) h = 1 := by
  simp [ArchimedeanDetTwist, chC]
theorem Xt_JI_mul_tI (l : CP K → ℤ) (t : CP K → ℝ) (h : ArchimedeanGL₃ K n) : ArchimedeanDetTwist l t (ArchimedeanWhittakerTheory.ArchimedeanAntidiagonal K n * ArchimedeanWhittakerTheory.tI h) = sJ n l * ArchimedeanDetTwist (-l) (-t) h := by
  have d : ‖(SymplecticTransfer.Jn n ℂ).val.det‖ = 1 := TotallyRealFunctoriality.RectangularMatrixCoordinates.norm_det_Jn_eq_one n
  simp only [ArchimedeanDetTwist, sJ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hz : (h.2 v).val.det ≠ 0 := (h.2 v).det_ne_zero
  have e : ((ArchimedeanWhittakerTheory.ArchimedeanAntidiagonal K n * ArchimedeanWhittakerTheory.tI h).2 v).val.det = (SymplecticTransfer.Jn n ℂ).val.det * ((h.2 v).val.det)⁻¹ := by
    rw [Prod.snd_mul, Pi.mul_apply, ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.JI_snd_eq_Jn_complex, ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.archimedeanInvTranspose_snd, Units.val_mul, det_mul]
    congr 1
    show (((h.2 v)⁻¹).val)ᵀ.det = _
    rw [det_transpose]
    have e9 : (h.2 v).val.det * ((h.2 v)⁻¹).val.det = 1 := by rw [← det_mul, ← Units.val_mul]; simp
    exact eq_inv_of_mul_eq_one_right e9
  rw [e]
  have := map_mul (AutomorphicRepresentationsGL.Loc.complexCharHom (l v) ((t v : ℂ) * Complex.I)) (SymplecticTransfer.Jn n ℂ).val.det ((h.2 v).val.det)⁻¹
  refine this.trans ?_
  show chC _ _ _ * chC _ _ _ = _
  rw [complexCharacter_eq_of_norm_eq_one _ _ d, complexCharacter_inv_eq_neg _ _ hz]
  simp
theorem twistedArchimedeanZetaIntegral_mul_detTwist (ν : Measure (ArchimedeanGL₃ K n)) (w w' : ArchimedeanGL₃ K n → ℂ) (P : ArchimedeanRowVector K (Fin n) → ℂ) (l t) (s : ℂ) :
    TwistedArchimedeanZetaIntegral ν w (fun x => w' x * ArchimedeanDetTwist l t x) P 0 0 s = TwistedArchimedeanZetaIntegral ν w w' P l t s := by
  simp only [twistedArchimedeanZetaIntegral_eq_integral]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [zI, Xt_zero_zero_eq_one]
  ring
theorem ZI_tilI_mul_Xt (ν : Measure (ArchimedeanGL₃ K n)) (w w' : ArchimedeanGL₃ K n → ℂ) (P : ArchimedeanRowVector K (Fin n) → ℂ) (l t) (s : ℂ) :
    TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction fun x => w' x * ArchimedeanDetTwist l t x) P 0 0 s = sJ n l * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') P (-l) (-t) s := by
  simp only [twistedArchimedeanZetaIntegral_eq_integral]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have e : (archimedeanDualFunction fun x => w' x * ArchimedeanDetTwist l t x) h = archimedeanDualFunction w' h * (sJ n l * ArchimedeanDetTwist (-l) (-t) h) := by
    show w' _ * ArchimedeanDetTwist l t _ = _
    rw [show ArchimedeanDetTwist l t (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * RankinSelbergTheory.iT ((h, 1) : G K n)).1 = ArchimedeanDetTwist l t (ArchimedeanWhittakerTheory.ArchimedeanAntidiagonal K n * ArchimedeanWhittakerTheory.tI h) from rfl, Xt_JI_mul_tI]
    rfl
  simp only [zI, Xt_zero_zero_eq_one, e]
  ring
theorem half_zero {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 0 < s.re}) {X : ℝ} (h : ∀ s : ℂ, X < s.re → F s = 0) {s : ℂ} (hs : 0 < s.re) : F s = 0 := by
  have o : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have an : AnalyticOnNhd ℂ F {s | 0 < s.re} := hF.analyticOnNhd o
  have pc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  set y : ℝ := max X 0 + 1
  have ev : F =ᶠ[𝓝 (y : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show X < ((y : ℂ)).re by
      simp only [Complex.ofReal_re, y]; linarith [le_max_left X 0])] with a ha using h a ha
  exact an.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc (show 0 < ((y : ℂ)).re by
    simp only [Complex.ofReal_re, y]; linarith [le_max_right X 0]) ev hs
theorem continuousAt_complexGammaFactor₂ {l : ℤ} {u s : ℂ} (hu : u.re = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    ContinuousAt (fun p : ℂ × ℂ => BaseChangeAndInduction.gC l p.1 p.2) (u, s) := by
  unfold BaseChangeAndInduction.gC
  have d := (ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.differentiable_inverseComplexGammaFactor l).continuous
  refine ContinuousAt.div ?_ ?_ ?_
  · exact continuousAt_const.mul (d.continuousAt.comp (by fun_prop))
  · exact d.continuousAt.comp (by fun_prop)
  · exact ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.inverseComplexGammaFactor_ne_zero (by simp [hu]; linarith)
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
section
open Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
theorem nz_cod {F : ℂ → ℂ} (d : Differentiable ℂ F) (h : F ≠ 0) : ∀ᶠ s in codiscrete ℂ, F s ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  have a : AnalyticOnNhd ℂ F univ := fun s _ => d.analyticAt s
  have := a.preimage_zero_mem_codiscrete hx
  filter_upwards [this] with s hs
  simpa using hs
theorem functional_equation_on_critical_strip {Zf Zd f g e₁ e₂ H Q Qp a b eps gm : ℂ → ℂ} {c sgn : ℂ} {X : ℝ} (dZf : DifferentiableOn ℂ Zf {s | 0 < s.re})
    (dZd : DifferentiableOn ℂ Zd {s | 0 < s.re}) (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (de₁ : Differentiable ℂ e₁)
    (de₂ : Differentiable ℂ e₂) (dH : Differentiable ℂ H) (dQ : Differentiable ℂ Q) (dQp : Differentiable ℂ Qp) (db : Differentiable ℂ b)
    (c0 : c ≠ 0) (E1 : ∀ s : ℂ, X < s.re → Q s * H s = Qp s * c * Zf s * e₁ s * f s)
    (E2 : ∀ s : ℂ, X < s.re → Q (1 - s) * H (1 - s) = Qp (1 - s) * c * Zd s * e₂ s * g s)
    (F2 : ∀ s, e₂ (1 - s) = sgn * eps s * e₁ s) (F1 : ∀ s, f s * b s = a s * eps s * g (1 - s)) (eps0 : ∀ s, eps s ≠ 0)
    (Qp0 : Qp ≠ 0) (e0 : e₁ ≠ 0) (g0 : g ≠ 0) (b0 : b ≠ 0) (hg : (a / b) =ᶠ[codiscrete ℂ] gm)
    (cg : ∀ s : ℂ, 0 < s.re → s.re < 1 → ContinuousAt gm s) {s₀ : ℂ} (h0 : 0 < s₀.re) (h1 : s₀.re < 1) :
    sgn * Zd (1 - s₀) = gm s₀ * Zf s₀ := by
  have o : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have A : ∀ s : ℂ, 0 < s.re → Q s * H s = Qp s * c * Zf s * e₁ s * f s := fun s hs => by
    have hd : DifferentiableOn ℂ (fun s => Q s * H s - Qp s * c * Zf s * e₁ s * f s) {s | 0 < s.re} :=
      (dQ.mul dH).differentiableOn.sub ((((dQp.differentiableOn.mul_const c).mul dZf).mul de₁.differentiableOn).mul df.differentiableOn)
    exact sub_eq_zero.1 (half_zero hd (X := X) (fun s h => sub_eq_zero.2 (E1 s h)) hs)
  have B : ∀ s : ℂ, 0 < s.re → Q (1 - s) * H (1 - s) = Qp (1 - s) * c * Zd s * e₂ s * g s := fun s hs => by
    have r : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
    have hd : DifferentiableOn ℂ (fun s => Q (1 - s) * H (1 - s) - Qp (1 - s) * c * Zd s * e₂ s * g s) {s | 0 < s.re} :=
      ((dQ.comp r).mul (dH.comp r)).differentiableOn.sub
        (((((dQp.comp r).differentiableOn.mul_const c).mul dZd).mul de₂.differentiableOn).mul dg.differentiableOn)
    exact sub_eq_zero.1 (half_zero hd (X := X) (fun s h => sub_eq_zero.2 (E2 s h)) hs)
  have pt : ∀ s : ℂ, 0 < s.re → s.re < 1 → Qp s ≠ 0 → e₁ s ≠ 0 → g (1 - s) ≠ 0 → b s ≠ 0 → (a / b) s = gm s →
      sgn * Zd (1 - s) = gm s * Zf s := fun s p1 p2 q1 q2 q3 q4 q5 => by
    have a1 := A s p1
    have a2 := B (1 - s) (by simp; linarith)
    rw [sub_sub_cancel, F2 s] at a2
    have a3 : Qp s * c * (e₁ s) * (Zf s * f s) = Qp s * c * e₁ s * (Zd (1 - s) * (sgn * eps s) * g (1 - s)) := by
      linear_combination a2 - a1
    have a4 : Zf s * f s = Zd (1 - s) * (sgn * eps s) * g (1 - s) := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero q1 c0) q2) a3
    have a5 : eps s * g (1 - s) * (Zf s * a s) = eps s * g (1 - s) * (Zd (1 - s) * sgn * b s) := by
      linear_combination (b s) * a4 + (-(Zf s)) * F1 s
    have a6 : Zf s * a s = Zd (1 - s) * sgn * b s := mul_left_cancel₀ (mul_ne_zero (eps0 s) q3) a5
    have a7 : a s = gm s * b s := by rw [← q5, Pi.div_apply, div_mul_cancel₀ _ q4]
    have a8 : b s * (sgn * Zd (1 - s)) = b s * (gm s * Zf s) := by
      rw [a7] at a6; linear_combination -a6
    exact mul_left_cancel₀ q4 a8
  have r : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
  have g0' : (fun s => g (1 - s)) ≠ 0 := fun z => g0 (funext fun s => by
    have := congrFun z (1 - s); simpa using this)
  have ev := (nz_cod dQp Qp0).and ((nz_cod de₁ e0).and ((nz_cod (dg.comp r) g0').and ((nz_cod db b0).and hg)))
  have ev' : ∀ᶠ s in 𝓝[≠] s₀, Qp s ≠ 0 ∧ e₁ s ≠ 0 ∧ g (1 - s) ≠ 0 ∧ b s ≠ 0 ∧ (a / b) s = gm s := by
    have := (mem_codiscrete.1 ev) s₀
    rw [disjoint_principal_right, compl_compl] at this
    exact this
  have st : ∀ᶠ s in 𝓝[≠] s₀, 0 < s.re ∧ s.re < 1 :=
    nhdsWithin_le_nhds (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨h0, h1⟩)
  have eq : (fun s => sgn * Zd (1 - s)) =ᶠ[𝓝[≠] s₀] fun s => gm s * Zf s := by
    filter_upwards [ev', st] with s p q using pt s q.1 q.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have c1 : ContinuousAt (fun s => sgn * Zd (1 - s)) s₀ := by
    have : ContinuousAt Zd (1 - s₀) := (dZd.continuousOn).continuousAt (o.mem_nhds (by simp; linarith))
    exact continuousAt_const.mul (ContinuousAt.comp (f := fun s : ℂ => 1 - s) this (by fun_prop))
  have c2 : ContinuousAt (fun s => gm s * Zf s) s₀ :=
    (cg s₀ h0 h1).mul ((dZf.continuousOn).continuousAt (o.mem_nhds h0))
  exact tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.mono_left nhdsWithin_le_nhds) (c2.tendsto.mono_left nhdsWithin_le_nhds) eq
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
open AutomorphicRepresentationsGL (Cusp RP CP Wh PsiE tilde hat chC centralCharacterNegOne twC)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal pW Adm AeS ψb AdmΦ IsLocalFactorData IsSec IsRationalFundamentalDomain)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open BaseChangeAndInduction (MeromorphicEq gC)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
open DedekindConjecture (Pure IsUnipotentEquivariant₂)
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sg_hecke_twist_eq (hn : 0 < n) (τ : Cusp K (Fin n)) (ξ : AutomorphicRepresentationsGL.Hecke K) : sg (τ.tw ξ) = sg τ := by
  refine finprod_congr fun v => ?_
  have L := LocalCoefficients.locF_holds K n τ v
  have L' := LocalCoefficients.locF_holds K n (τ.tw ξ) v
  have g : (τ.loc v).Good := L.1.1
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.Ld.ex_cc g (-1)
  obtain ⟨e, he⟩ := L'.2.2.1 _ (L.2.2.2.1 ξ)
  have g' : ((τ.tw ξ).loc v).Good := L'.1.1
  have := g.2.1
  have := g'.2.1
  set d : (Fv K v)ˣ := (-1) ^ n with hd
  have h1 : ((τ.tw ξ).loc v).π (GeneralLinearGroup.scalar (Fin n) (-1)) = (((ξ.loc v d : ℂˣ) : ℂ) * c) • 1 := by
    refine LinearMap.ext fun y => ?_
    have := he (GeneralLinearGroup.scalar (Fin n) (-1)) (e.symm y)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← this]
    have dd : ((ξ.loc v).comp GeneralLinearGroup.det) (GeneralLinearGroup.scalar (Fin n) (-1)) = ξ.loc v d := by
      simp only [MonoidHom.comp_apply, AutomorphicRepresentationsGL.det_scalar', Fintype.card_fin, hd]
    show e (((((ξ.loc v).comp GeneralLinearGroup.det) (GeneralLinearGroup.scalar (Fin n) (-1)) : ℂˣ) : ℂ) •
      (τ.loc v).π (GeneralLinearGroup.scalar (Fin n) (-1)) (e.symm y)) = _
    rw [hc, dd]
    show e (((ξ.loc v d : ℂˣ) : ℂ) • (c • e.symm y)) = (((ξ.loc v d : ℂˣ) : ℂ) * c) • y
    rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, smul_smul]
  rw [AutomorphicRepresentationsGL.Ld.sgn_eq h1, AutomorphicRepresentationsGL.Ld.sgn_eq hc, mul_pow]
  have e2 : (ξ.loc v (-1) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow]; simp
  have e3 : ((ξ.loc v d : ℂˣ) : ℂ) ^ (n - 1) = 1 := by
    rw [hd, map_pow, Units.val_pow_eq_pow_val, ← pow_mul]
    obtain ⟨m, hm⟩ := (Nat.even_mul_pred_self n)
    rw [hm, ← two_mul, pow_mul, e2, one_pow]
  rw [e3, one_mul]
end
section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsTotallyComplex k] {n : ℕ}
theorem isCh_trivial : IsCh (1 : AutomorphicRepresentationsGL.IdeleGroup₃ k →* ℂˣ) (0 : CP k → ℤ) (0 : CP k → ℝ) (0 : Pl k → ℂ) :=
  ⟨(continuous_const : Continuous fun _ : AutomorphicRepresentationsGL.IdeleGroup₃ k => (1 : ℂˣ)), fun x => by simp [chC], fun v => ⟨by simp, fun x => by simp⟩⟩
theorem gammaFactorProd_eq {e u l z e' u' l' z'} (s : ℂ) : TotallyRealFunctoriality.gP (k := k) (n := n) (m := n) e u l z e' u' l' z' s = gI l l' z z' 0 0 s := by
  have := empty_case (K := k)
  simp [TotallyRealFunctoriality.gP, gI]
theorem continuousAt_archimedeanGammaFactor {l l' : CP k → Fin n → ℤ} {z z' : CP k → Fin n → ℂ} (l₀ : CP k → ℤ) (t : CP k → ℝ) {s : ℂ}
    (hz : ∀ v a, (z v a).re = 0 ∧ (z' v a).re = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    ContinuousAt (fun p : (CP k → ℝ) × ℂ => gI l l' z z' l₀ p.1 p.2) (t, s) := by
  unfold gI
  refine tendsto_finset_prod _ fun w _ => tendsto_finset_prod _ fun a _ => tendsto_finset_prod _ fun b _ => ?_
  have hu : (z w a + z' w b + t w * Complex.I).re = 0 := by simp [(hz w a).1, (hz w b).2]
  exact (ContinuousAt.comp (f := fun p : (CP k → ℝ) × ℂ => (z w a + z' w b + p.1 w * Complex.I, p.2)) (continuousAt_complexGammaFactor₂ hu h0 h1) (by fun_prop)).tendsto
theorem twistedArchimedeanZetaIntegral_functional_equation (hc : ArchimedeanConvergence) (ha : SelfDualEulerProduct) (hf : FinitePlacesStatement) (hx : TotallyRealFunctoriality.MbX) (hn : 0 < n) {ν : Measure (ArchimedeanGL₃ k n)} (hν : IsSec ν)
    {σ τ : Cusp k (Fin n)} (uσ : σ.Unitary) (uτ : τ.Unitary) {φ φ' : G k n → ℂ} {w w' W W'} (p : Pure true σ φ w W) (p' : Pure false τ φ' w' W')
    (h0 : φ ≠ 0) (h0' : φ' ≠ 0) (gw : Gd w) (gw' : Gd w') {P Pd : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ}
    (hPd : ⇑Pd = fun y => (RankinSelbergTheory.D.cS k n : ℂ)⁻¹ * RankinSelbergTheory.ArchimedeanFourierTransform₂ P y) {e u l z e' u' l' z'} (Iσ : RankinSelbergTheory.Ind σ e u l z) (Iτ : RankinSelbergTheory.Ind τ e' u' l' z')
    (hz : ∀ v a, (z v a).re = 0 ∧ (z' v a).re = 0) {s : ℂ} (s0 : 0 < s.re) (s1 : s.re < 1) :
    sg τ * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd 0 0 (1 - s) = gI l l' z z' 0 0 s * TwistedArchimedeanZetaIntegral ν w w' P 0 0 s := by
  have wc := p.2.2.2.2.1
  have wc' := p'.2.2.2.2.1
  obtain ⟨cg, -, -⟩ := hc k n hn inferInstance
  have tc : ∀ {f : ArchimedeanGL₃ k n → ℂ}, Continuous f → Continuous (archimedeanDualFunction f) := fun c => c.comp (continuous_const.mul ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.continuous_archimedeanInvTranspose)
  have gZf := (hol hn hν wc wc' gw gw' P 0 0).1
  have gZd := (hol hn hν (tc wc) (tc wc') (cg w gw) (cg w' gw') Pd 0 0).1
  let μ : Measure (G k n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨DP, hDP⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds k n μ hμ).1 (n - 1)
  obtain ⟨DN, hDN⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds k n μ hμ).1 0
  obtain ⟨Pp, Pq, ε, J⟩ := RankinSelbergTheory.HeckeEigenvalueBound.exists_local_factor_data RankinSelbergTheory.Main.facEx hn hn uσ uτ
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k n n σ τ hn hn uσ uτ
  have G' := hab σ τ uσ uτ (RankinSelbergTheory.WhittakerModels.same_self σ) (RankinSelbergTheory.WhittakerModels.same_self τ)
  have mb := hx k n n σ τ e u l z e' u' l' z' a b hn hn uσ uτ Iσ Iτ G'
  obtain ⟨da, db, a0, b0, hG⟩ := G'
  obtain ⟨f, g, Q, df, dg, dQ, Q0, Lf, Lg, fe⟩ := hG Pp Pq ε (RankinSelbergTheory.C4.areFiniteLocalFactors_iff_isLocalFactorData.2 J)
  obtain ⟨φ₂, φ₂', W₂, W₂', Φ₂, eN, x₀, p₂, p₂', hΦ₂, deN, eN0, hN⟩ := ex_data hn uσ uτ p p' h0 h0' J
  obtain ⟨c, c0, hc'⟩ := ha k n hn inferInstance μ DN ν hμ hDN hν
  obtain ⟨x₁, h₁⟩ := hc' σ τ φ₂ φ₂' w w' W₂ W₂' P Pd Φ₂ 1 0 0 0 uσ uτ p₂ p₂' hΦ₂ hPd isCh_trivial
  obtain ⟨e₁, e₂, x₂, d1, -, d2, -, fe₂, h₂⟩ := hf k n hn σ τ W₂ W₂' Φ₂ Pp Pq ε 0 uσ uτ p₂.2.2.1 p₂'.2.2.1 hΦ₂ J (fun v => rfl)
  obtain ⟨t₀, H, dH, hH⟩ := glob hn hμ hDP hDN uσ uτ p₂.1 p₂.2.1 p₂'.1 p₂'.2.1 P hΦ₂
  obtain ⟨D⟩ := RankinSelbergTheory.C4.exDat RankinSelbergTheory.Main.facEx RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ hn hn uσ uτ
  obtain ⟨⟨E₀, y₀, -, hy₀⟩, ⟨E₁, y₁, -, hy₁⟩⟩ := D.ep hn hn J
  obtain ⟨x₃, hf3⟩ := Lf
  obtain ⟨x₄, hg4⟩ := Lg
  set X : ℝ := max (max (max x₀ x₁) (max x₂ x₃)) (max (max x₄ y₀) (max y₁ 1)) with hX
  have b0' : x₀ ≤ X := by simp [hX]
  have b1' : x₁ ≤ X := by simp [hX]
  have b2' : x₂ ≤ X := by simp [hX]
  have b3' : x₃ ≤ X := by simp [hX]
  have b4' : x₄ ≤ X := by simp [hX]
  have b5' : y₀ ≤ X := by simp [hX]
  have b6' : y₁ ≤ X := by simp [hX]
  have b7' : 1 ≤ X := by simp [hX]
  have lp : ∀ (R : Pl k → Polynomial ℂ) (s : ℂ) (a' : ℂ), HasProd (fun v => ((R v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a' → HasShiftedEulerProduct R 0 s a' := fun R s a' h => by
    simpa [HasShiftedEulerProduct] using h
  have lp' : ∀ (R : Pl k → Polynomial ℂ) (s : ℂ) (a' : ℂ), HasProd (fun v => ((R v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a' → HasShiftedEulerProduct R (-0) s a' := fun R s a' h => by
    simpa [HasShiftedEulerProduct] using h
  have E1 : ∀ s : ℂ, X < s.re → Q s * H s = ((s - 1 - t₀ * Complex.I) * (s - t₀ * Complex.I)) * c * TwistedArchimedeanZetaIntegral ν w w' P 0 0 s * e₁ s * f s := fun s hs => by
    obtain ⟨a₃, A₃, e₃⟩ := hf3 s (lt_of_le_of_lt b3' hs)
    have hp := (h₂ s (lt_of_le_of_lt b2' hs)).1 a₃ (lp _ _ _ A₃)
    have z1 := (h₁ s (lt_of_le_of_lt b1' hs)).1 _ hp
    have z2 := (hH s (lt_of_le_of_lt b7' hs)).1
    rw [z1] at z2
    rw [z2, e₃]
    ring
  have E2 : ∀ s : ℂ, X < s.re → Q (1 - s) * H (1 - s) = ((1 - s - 1 - t₀ * Complex.I) * (1 - s - t₀ * Complex.I)) * c * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd 0 0 s * e₂ s * g s := fun s hs => by
    obtain ⟨a₄, A₄, e₄⟩ := hg4 s (lt_of_le_of_lt b4' hs)
    have hp := (h₂ s (lt_of_le_of_lt b2' hs)).2 a₄ (lp' _ _ _ A₄)
    have z1 := (h₁ s (lt_of_le_of_lt b1' hs)).2 _ hp
    have z2 := (hH s (lt_of_le_of_lt b7' hs)).2
    have i1 : (1 : AutomorphicRepresentationsGL.IdeleGroup₃ k →* ℂˣ)⁻¹ = 1 := MonoidHom.ext fun x => by simp
    rw [i1] at z1
    rw [z1] at z2
    simp only [neg_zero] at z2
    rw [z2, e₄]
    ring
  have F2 : ∀ s, e₂ (1 - s) = sg τ * (∏ᶠ v, ε v s) * e₁ s := fun s => by simpa using fe₂ s
  have eps0 : ∀ s, (∏ᶠ v, ε v s) ≠ 0 := fun s => finprod_induction (fun x => x ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun v => by
    obtain ⟨c', f', c0', h⟩ := D.mono hn hn J v
    rw [h]
    exact mul_ne_zero c0' (Complex.cpow_ne_zero_iff.2 (.inl LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0))
  have Qp0 : (fun s : ℂ => (s - 1 - t₀ * Complex.I) * (s - t₀ * Complex.I)) ≠ 0 := fun z => by
    have h := congrFun z ((2 : ℂ) + t₀ * Complex.I)
    have e : ((2 : ℂ) + t₀ * Complex.I - 1 - t₀ * Complex.I) * ((2 : ℂ) + t₀ * Complex.I - t₀ * Complex.I) = 2 := by ring
    simp only [Pi.zero_apply] at h
    rw [e] at h
    norm_num at h
  have e0 : e₁ ≠ 0 := fun z => eN0 (RankinSelbergTheory.C4.ext_lR deN (differentiable_const 0) (ev_lR.2 ⟨X, fun s hs => by
    have hy := hy₀ s (lt_of_le_of_lt b5' hs)
    have p1 := (h₂ s (lt_of_le_of_lt b2' hs)).1 _ (lp _ _ _ hy.2.2)
    have p2 := hN s (lt_of_le_of_lt b0' hs) _ hy.2.2
    simp only [Pi.zero_apply, add_zero] at p1
    have := p1.unique p2
    rw [z] at this
    simpa [hy.1] using this.symm⟩))
  have r : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
  have g0 : g ≠ 0 := fun z => Q0 (by
    have hq : (fun s => Q (1 - s)) = fun _ => 0 := RankinSelbergTheory.C4.ext_lR (dQ.comp r) (differentiable_const 0) (ev_lR.2 ⟨X, fun s hs => by
      obtain ⟨a₄, A₄, e₄⟩ := hg4 s (lt_of_le_of_lt b4' hs)
      have hy := hy₁ s (lt_of_le_of_lt b6' hs)
      have ea : a₄ = (E₁ s)⁻¹ := A₄.unique hy.2.2
      rw [z, ea] at e₄
      simpa [hy.1] using e₄.symm⟩)
    funext x
    have := congrFun hq (1 - x)
    simpa using this)
  have hg : (a / b) =ᶠ[codiscrete ℂ] gI l l' z z' 0 0 := mb.trans (.of_forall fun s => gammaFactorProd_eq s)
  exact functional_equation_on_critical_strip gZf gZd df dg d1 d2 dH dQ (by fun_prop) db c0 E1 E2 F2 fe eps0 Qp0 e0 g0 b0 hg
    (fun s h0 h1 => (ContinuousAt.comp (f := fun s : ℂ => ((0 : CP k → ℝ), s)) (continuousAt_archimedeanGammaFactor 0 0 hz h0 h1) (by fun_prop))) s0 s1
end
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
