import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.PlaceByPlace
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConditionalContinuation
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.IntegralLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.PureTensors
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV sA qV)
open UnitaryWhittaker.SiegelBruhatDecomposition (mat_w0 w0_inv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section ring
variable {A : Type} [CommRing A] [StarRing A]
theorem Jn_mul_apply (M : Matrix (Fin n) (Fin n) A) (i j) : ((Jn n A).val * M) i j = M i.rev j := by
  simp [mul_apply, Jn_val]
theorem mul_Jn_apply (M : Matrix (Fin n) (Fin n) A) (i j) : (M * (Jn n A).val) i j = M i j.rev := by
  simp only [mul_apply, Jn_val]
  rw [Finset.sum_eq_single j.rev (fun b _ hb => ?_) (by simp)]
  · simp
  · rw [if_neg fun e => hb (by rw [e, Fin.rev_rev]), mul_zero]
theorem stU_val_apply (a : GL (Fin n) A) (i j) : (stU a).val i j = star ((a⁻¹).val j.rev i.rev) := rfl
theorem w0_inv_mul_mH (a : GL (Fin n) A) : (w0 n A)⁻¹ * UnitaryLift.mH a = UnitaryLift.mH (stU a) * (w0 n A)⁻¹ := by
  rw [w0_inv]
  refine Subtype.ext (Units.ext ?_)
  show UnitaryLift.mat (w0 n A) * UnitaryLift.mat (UnitaryLift.mH a) = UnitaryLift.mat (UnitaryLift.mH (stU a)) * UnitaryLift.mat (w0 n A)
  rw [mat_w0, UnitaryWhittaker.SiegelBruhatDecomposition.mat_siegelLevi, UnitaryWhittaker.SiegelBruhatDecomposition.mat_siegelLevi, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · ext i j
    rw [Jn_mul_apply, mul_Jn_apply, stU_val_apply, Fin.rev_rev]; rfl
  · ext i j
    have e : (stU a)⁻¹ = stU a⁻¹ := by simp only [stU, starGL_inv, map_inv]
    rw [Jn_mul_apply, mul_Jn_apply, e, conjTranspose_apply, stU_val_apply, Fin.rev_rev, star_star, inv_inv]
end ring
def dA : LA E n := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (dSign n E)
def WeylLeviTranslate : AdelicUnitaryNN E n := (mA dA)⁻¹ * (w0 n (AdeleRingProduct E))⁻¹
def αA (a : LA E n) : LA E n := dA⁻¹ * stA a * dA
def βA (a : LA E n) : LA E n := stA (dA * a * dA⁻¹)
theorem jG_dA_eq_dSign : jG (dA : LA E n) = dSign n (AdeleRingProduct E) := by rw [dA, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, map_dSign]
theorem αβ (a : LA E n) : αA (βA a) = a := by
  rw [αA, βA, UnitaryWhittaker.UnitaryHeckeSmoothing.leviInvolution_involutive₂]; group
theorem βα (a : LA E n) : βA (αA a) = a := by
  rw [αA, βA, show dA * (dA⁻¹ * stA a * dA) * dA⁻¹ = stA a by group, UnitaryWhittaker.UnitaryHeckeSmoothing.leviInvolution_involutive₂]
theorem jG_unipotent_automorphism_eq_conj (a : LA E n) : jG (αA a) = dSign n (AdeleRingProduct E) * stU (jG a) * (dSign n (AdeleRingProduct E))⁻¹ := by
  simp only [αA, map_mul, map_inv, jG_dA_eq_dSign, stA, jG_tG_eq_self, dSign_inv]
theorem unitriangular_stU {A : Type} [CommRing A] [StarRing A] {u : GL (Fin n) A} (h : UniT u) : UniT (stU u) :=
  h.star.map (starRingEnd A)
theorem uni_α {a : LA E n} (h : UniT (jG a)) : UniT (jG (αA a)) := by
  rw [jG_unipotent_automorphism_eq_conj]; exact (unitriangular_stU h).conj_diagonalGL _
theorem uni_β {a : LA E n} (h : UniT (jG a)) : UniT (jG (βA a)) := by
  rw [βA, stA, jG_tG_eq_self, map_mul, map_mul, map_inv, jG_dA_eq_dSign]
  exact unitriangular_stU (h.conj_diagonalGL _)
theorem sup_α {a : LA E n} (h : UniT (jG a)) : supA (jG (αA a)).val = star (supA (jG a).val) := by
  rw [jG_unipotent_automorphism_eq_conj, superdiagonalSum_signDiagonal_conj]
  have : supA (stU (jG a)).val = star (supA (starGL (jG a)).val) := superdiagonalSum_map₂ (starRingEnd (AdeleRingProduct E)) _
  rw [this, superdiagonalSum_starGL h, star_neg, neg_neg]
theorem mem_V1 {u : AutomorphicRepresentationsGL.G1 E (Fin n)} : u ∈ AdelicColumnRadical n E 1 ↔ UniT (jG u.1) := by
  have hw : StrictAnti (LocalHarmonicAnalysis.Four.wV n 1) := fun a b h => by
    simp only [LocalHarmonicAnalysis.Four.wV]; have : (a : ℕ) < b := h; omega
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL]
  exact (isUnitriangular_iff_radical hw).symm
theorem mem_G1_of_unitriangular {x : LA E n} (h : UniT (jG x)) : x ∈ AutomorphicRepresentationsGL.G1 E (Fin n) := by
  have := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 (jG x) h.det).2
  rwa [show (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 (jG x) h.det).1 = x from tG_jG_eq_self x] at this
def mkV (x : LA E n) (h : UniT (jG x)) : AdelicColumnRadical n E 1 := ⟨⟨x, mem_G1_of_unitriangular h⟩, mem_V1.2 h⟩
theorem continuous_stA : Continuous (stA : LA E n → LA E n) := UnitaryWhittaker.UnitaryHeckeSmoothing.continuous_leviInvolution
def αN : AdelicColumnRadical n E 1 ≃ₜ* AdelicColumnRadical n E 1 where
  toFun a := mkV (αA a.1.1) (uni_α (mem_V1.1 a.2))
  invFun a := mkV (βA a.1.1) (uni_β (mem_V1.1 a.2))
  left_inv a := Subtype.ext (Subtype.ext (βα _))
  right_inv a := Subtype.ext (Subtype.ext (αβ _))
  map_mul' a b := Subtype.ext (Subtype.ext (by
    show αA (a.1.1 * b.1.1) = αA a.1.1 * αA b.1.1
    simp [αA, UnitaryWhittaker.CuspidalAdmissibility.leviInvolution_mul, mul_assoc]))
  continuous_toFun := (((continuous_const.mul (continuous_stA.comp (continuous_subtype_val.comp
    continuous_subtype_val))).mul continuous_const).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_stA.comp ((continuous_const.mul (continuous_subtype_val.comp
    continuous_subtype_val)).mul continuous_const)).subtype_mk _).subtype_mk _
theorem αN_val (a : AdelicColumnRadical n E 1) : (αN a).1.1 = αA a.1.1 := rfl
theorem αA_rat (γ : GL (Fin n) E) : αA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) ((dSign n E)⁻¹ * stU γ * dSign n E) := by
  simp only [αA, dA, stA_ratG, map_mul, map_inv]
theorem βA_rat (γ : GL (Fin n) E) : βA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (stU (dSign n E * γ * (dSign n E)⁻¹)) := by
  simp only [βA, dA, ← stA_ratG, map_mul, map_inv]
theorem int_α {J : AdelicColumnRadical n E 1 → ℂ} (hJ : ∀ γ : AdelicColumnRadical n E 1, γ.1 ∈ AutomorphicRepresentationsGL.Γ1 E (Fin n) → ∀ u, J (γ * u) = J u) :
    ∫ a in ColumnRadicalFundamentalDomain n E 1, J (αN a) ∂νV n E 1 = ∫ a in ColumnRadicalFundamentalDomain n E 1, J a ∂νV n E 1 := by
  have h := (qV (n := n) (F := E) 1).iso (Γ' := AutomorphicRepresentationsGL.Γ1 E (Fin n)) αN fun u => by
    constructor
    · intro h
      obtain ⟨γ, e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 h
      exact AutomorphicRepresentationsGL.mem_Γ1.2 ⟨_, (αA_rat γ).symm.trans (by rw [e]; rfl)⟩
    · intro h
      obtain ⟨γ, e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 h
      exact AutomorphicRepresentationsGL.mem_Γ1.2 ⟨_, (βA_rat γ).symm.trans (by rw [e]; exact βα _)⟩
  rw [(qV 1).integral_eq h hJ]
  exact (integral_transport αN.toHomeomorph J).symm
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV sA qV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool}
  {f : AdelicUnitaryNN E n → ℂ} {ψ : UnramifiedTraceCharacter E} {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {F : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
def Mop (ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))) (s : ℂ) (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : ℂ :=
  ∫ u, fl s f ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν
def TranslatedWhittakerIntegrand (ψ : UnramifiedTraceCharacter E) (s : ℂ) (f : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) (u : SiegelUnipotentRadical n (AdeleRingProduct E)) : ℂ :=
  (hH (WeylLeviTranslate * u.1 * x) : ℂ) ^ s * SectionWhittakerValue₂ ψ f (WeylLeviTranslate * u.1 * x)
theorem integral_comp_cU (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) (a : AutomorphicRepresentationsGL.G1 E (Fin n)) (g : SiegelUnipotentRadical n (AdeleRingProduct E) → ℂ) :
    ∫ u, g (UnitaryWhittaker.Hh.cU a.1 u) ∂ν = ∫ u, g u ∂ν := by
  obtain ⟨DL, -, hDL⟩ := LocalHarmonicAnalysis.exists_fd (AutomorphicRepresentationsGL.Γ1 E (Fin n))
  let μL : Measure (AutomorphicRepresentationsGL.G1 E (Fin n)) := Measure.haar
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField E n μL DL inferInstance (hDL μL)).1
  have : μL.IsMulRightInvariant := WhittakerFunctionals.right_of_lattice μL (hDL μL) fin
  have h := UnitaryWhittaker.Hh.map_leviConjRadical_normOne hq (hDL μL) fin a
  conv_rhs => rw [← h]
  exact ((UnitaryWhittaker.Hh.cU a.1).toHomeomorph.measurableEmbedding.integral_map g).symm
theorem fl_mA_rational_mul (hs : SiegelHeightProperties E n) (hf : Sec π du f) (s : ℂ) (γ : GL (Fin n) E) (y : AdelicUnitaryNN E n) :
    fl s f (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) * y) = fl s f y := by
  simp only [fl, sec_rat hf, siegelHeight_levi_mul hs, adL_ratG_eq_one, one_mul]
theorem w0_inv_mul_mA (a : LA E n) : (w0 n (AdeleRingProduct E))⁻¹ * mA a = mA dA * mA (αA a) * (mA dA)⁻¹ * (w0 n (AdeleRingProduct E))⁻¹ := by
  have e : (w0 n (AdeleRingProduct E))⁻¹ * mA a = mA (stA a) * (w0 n (AdeleRingProduct E))⁻¹ := by
    show (w0 n (AdeleRingProduct E))⁻¹ * UnitaryLift.mH (jG a) = UnitaryLift.mH (jG (stA a)) * (w0 n (AdeleRingProduct E))⁻¹
    rw [w0_inv_mul_mH, stA, jG_tG_eq_self]
  have e2 : mA (stA a) = mA dA * mA (αA a) * (mA dA)⁻¹ := by
    rw [αA, map_mul, map_mul, map_inv]; group
  rw [e, e2]
theorem Mop_m (hs : SiegelHeightProperties E n) (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) (hf : Sec π du f) (s : ℂ) (x : AdelicUnitaryNN E n)
    (a : AdelicColumnRadical n E 1) : Mop ν s f (mA a.1.1 * x) = ∫ u, fl s f (mA (αA a.1.1) * (WeylLeviTranslate * u.1 * x)) ∂ν := by
  rw [Mop, ← integral_comp_cU hq a.1]
  congr 1; ext u
  have e : (w0 n (AdeleRingProduct E))⁻¹ * (UnitaryWhittaker.Hh.cU a.1.1 u).1 * (mA a.1.1 * x) =
      mA dA * (mA (αA a.1.1) * (WeylLeviTranslate * u.1 * x)) := by
    rw [UnitaryWhittaker.Hh.leviConjRadical_val, WeylLeviTranslate]
    have k : ∀ (w m u' x' : AdelicUnitaryNN E n), w * (m * u' * m⁻¹) * (m * x') = w * m * (u' * x') := fun _ _ _ _ => by group
    rw [k, w0_inv_mul_mA]; group
  rw [e]
  exact fl_mA_rational_mul hs hf s _ _
theorem adL_alpha_eq_one (a : AdelicColumnRadical n E 1) : adL (αA a.1.1) = 1 := adL_eq_one_of_mem_G1 (αN a).1
theorem hH_YH_mul_eq_hH_w0_inv_mul (hs : SiegelHeightProperties E n) (y : AdelicUnitaryNN E n) : hH (WeylLeviTranslate * y) = hH ((w0 n (AdeleRingProduct E))⁻¹ * y) := by
  rw [WeylLeviTranslate, mul_assoc, ← map_inv, siegelHeight_levi_mul hs, show (dA : LA E n)⁻¹ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (dSign n E)⁻¹ from (map_inv _ _).symm,
    adL_ratG_eq_one, one_mul]
theorem sfin {X : Type} [MeasurableSpace X] {μ : Measure X} (h : IsProbabilityMeasure μ) : SFinite μ := inferInstance
theorem continuous_fl₂ (hs : SiegelHeightProperties E n) (s : ℂ) {f : AdelicUnitaryNN E n → ℂ} (hf : Continuous f) : Continuous (fl s f) :=
  (Continuous.cpow (Complex.continuous_ofReal.comp hs.1) continuous_const
    fun _ => Complex.ofReal_mem_slitPlane.2 (hs.2.1 _)).mul hf
theorem norm_fl_eq_siegelHeight_rpow_mul (hs : SiegelHeightProperties E n) (s : ℂ) (f : AdelicUnitaryNN E n → ℂ) (x) : ‖fl s f x‖ = hH x ^ s.re * ‖f x‖ := by
  rw [fl, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hs.2.1 _)]
theorem whM (hs : SiegelHeightProperties E n) (hb : SecBd π) (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) (hf : Sec π du f) {s : ℂ}
    (hsr : (n : ℝ) / 2 < s.re) (x : AdelicUnitaryNN E n) :
    Integrable (TranslatedWhittakerIntegrand ψ s f x) ν ∧ SectionWhittakerValue₂ ψ (Mop ν s f) x = ∫ u, TranslatedWhittakerIntegrand ψ s f x u ∂ν := by
  have := hq.1
  have hpr := (qV (n := n) (F := E) 1).prob
  have := sfin hpr
  have := UnitaryWhittaker.Hh.sfU ν
  let K : AdelicColumnRadical n E 1 → SiegelUnipotentRadical n (AdeleRingProduct E) → ℂ := fun a u => fl s f (mA (αA a.1.1) * (WeylLeviTranslate * u.1 * x)) * conj (ψ.χ (sA a.1))
  have e3 : ∀ u, ∫ a in ColumnRadicalFundamentalDomain n E 1, K a u ∂νV n E 1 = TranslatedWhittakerIntegrand ψ s f x u := fun u => by
    have h1 := int_α (n := n) (E := E) (J := fun a => fl s f (mA a.1.1 * (WeylLeviTranslate * u.1 * x)) * conj (ψ.χ (sA a.1))) ?_
    · have h2 : ∀ a : AdelicColumnRadical n E 1, K a u = fl s f (mA (αN a).1.1 * (WeylLeviTranslate * u.1 * x)) * conj (ψ.χ (sA (αN a).1)) := fun a => by
        have : sA (αN a).1 = star (sA a.1) := sup_α (mem_V1.1 a.2)
        simp only [K, αN_val, this, ψ.cj]
      simp only [h2]
      rw [h1, ← sectionWhittakerValue_eq_integral, sectionWhittakerValue_fl hs]; rfl
    · intro γ hγ a
      obtain ⟨δ, hδ⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
      have e1 : sA (γ * a).1 = sA γ.1 + sA a.1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul γ.2 a.2
      have e2 : ψ.χ (sA γ.1) = 1 := by
        show ψ.χ (supA (jG γ.1.1).val) = 1
        rw [← hδ, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, show supA (GeneralLinearGroup.map (φK E) δ).val = φK E (supA δ.val) from superdiagonalSum_map₂ _ _]
        exact ψ.ps.rat _
      have e3 : (γ * a).1.1 = γ.1.1 * a.1.1 := rfl
      simp only [e1, e3, map_mul, mul_assoc, ← hδ, fl_mA_rational_mul hs hf, AddChar.map_add_eq_mul, e2, one_mul]
  have hi : Integrable (Function.uncurry K) ((νV n E 1 |>.restrict (ColumnRadicalFundamentalDomain n E 1)).prod ν) := by
    obtain ⟨B, hB⟩ := hb du f hf
    have h1 := (integrable_siegelHeight_weyl_unipotent_rpow hs hq (σ := s.re + (n : ℝ) / 2) (by linarith) x).const_mul B
    refine (h1.comp_snd _).mono' ?_ (.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have c1 : Continuous fun p : AdelicColumnRadical n E 1 × SiegelUnipotentRadical n (AdeleRingProduct E) => (αN p.1).1.1 :=
        continuous_subtype_val.comp (continuous_subtype_val.comp (αN.continuous.comp continuous_fst))
      have c2 : Continuous fun p : AdelicColumnRadical n E 1 × SiegelUnipotentRadical n (AdeleRingProduct E) => WeylLeviTranslate * p.2.1 * x :=
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_const
      exact ((continuous_fl₂ hs s hf.1).comp ((continuous_adelicSiegelLevi₂.comp c1).mul c2)).mul (Complex.continuous_conj.comp
        (ψ.ps.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp (continuous_subtype_val.comp continuous_fst))))
    · obtain ⟨a, u⟩ := p
      have e1 : hH (mA (αA a.1.1) * (WeylLeviTranslate * u.1 * x)) = hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) := by
        rw [siegelHeight_levi_mul hs, adL_alpha_eq_one, one_mul, mul_assoc, hH_YH_mul_eq_hH_w0_inv_mul hs, mul_assoc]
      have e2 : ‖conj (ψ.χ (sA a.1))‖ = 1 := by rw [RCLike.norm_conj, ψ.ps.nrm]
      simp only [Function.uncurry, K, norm_mul, e2, mul_one, norm_fl_eq_siegelHeight_rpow_mul hs, e1]
      rw [Real.rpow_add (hs.2.1 _)]
      have := hB (mA (αA a.1.1) * (WeylLeviTranslate * u.1 * x))
      rw [e1] at this
      calc _ ≤ hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ^ s.re * (B * hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ^ ((n : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left this (Real.rpow_nonneg (hs.2.1 _).le _)
        _ = _ := by ring
  refine ⟨by simpa only [Function.uncurry, e3] using hi.integral_prod_right, ?_⟩
  simp only [← e3]
  rw [← integral_integral_swap hi, sectionWhittakerValue_eq_integral]
  congr 1; ext a
  rw [Mop_m hs hq hf]
  simp only [K]
  rw [integral_mul_const]
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
open UnitaryWhittaker.Pl (updateOver ev_updateOver orb_eq' adele_ext_components₂ mat_ext)
open UnitaryWhittaker.Hh (AdelicSiegelRadical bl U_mat siegelRadical_block_mul bl_nH_eq_self bl_conjTranspose_eq_neg continuous_siegelRadical_block)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section gen
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B]
def mapSk (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) : Skew n A →+ Skew n B where
  toFun b := ⟨b.1.map f, by
    have h : star b.1 = -b.1 := b.2
    show star (b.1.map f) = -(b.1.map f)
    have e : star (b.1.map f) = (star b.1).map f := (conjTranspose_map f hf).symm
    rw [e, h]; ext i j; simp⟩
  map_zero' := Subtype.ext (by ext i j; simp)
  map_add' a b := Subtype.ext (by ext i j; simp)
theorem mapH_nH₂ (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (b : Skew n A) :
    mapH f hf (UnitaryLift.nH b) = UnitaryLift.nH (mapSk f hf b) := Subtype.ext (Units.ext (by
  show (fromBlocks 1 b.1 0 1).map f = fromBlocks 1 (b.1.map f) 0 1
  rw [fromBlocks_map]; simp))
theorem mapH_mH₂ (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (a : GL (Fin n) A) :
    mapH f hf (UnitaryLift.mH a) = UnitaryLift.mH (GeneralLinearGroup.map f a) := Subtype.ext (Units.ext (by
  show (fromBlocks a.val 0 0 (a⁻¹).valᴴ).map f = fromBlocks (a.val.map f) 0 0 (((GeneralLinearGroup.map f a)⁻¹).val)ᴴ
  rw [fromBlocks_map, ← map_inv]
  simp only [Matrix.map_zero _ (map_zero _)]
  congr 1
  exact conjTranspose_map f hf))
theorem map_w0 (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) : mapH f hf (w0 n A) = w0 n B := Subtype.ext (Units.ext (by
  show (UnitaryLift.mat (w0 n A)).map f = UnitaryLift.mat (w0 n B)
  rw [UnitaryWhittaker.SiegelBruhatDecomposition.mat_w0, UnitaryWhittaker.SiegelBruhatDecomposition.mat_w0, fromBlocks_map, ← map_antidiagonalMatrix f]
  simp only [Matrix.map_zero _ (map_zero _)]
  rfl))
end gen
def bU (u : AdelicSiegelRadical E n) : Skew n (AdeleRingProduct E) := ⟨bl u.1, bl_conjTranspose_eq_neg u.2⟩
theorem nH_bU_eq_val (u : AdelicSiegelRadical E n) : UnitaryLift.nH (bU u) = u.1 := Subtype.ext (Units.ext (U_mat u.2).symm)
theorem unipotentSkewPart_mul (u u' : AdelicSiegelRadical E n) : bU (u * u') = bU u + bU u' := Subtype.ext (siegelRadical_block_mul u.2 u'.2)
theorem continuous_bU : Continuous (bU : AdelicSiegelRadical E n → _) := (continuous_matrix fun i j => continuous_siegelRadical_block i j).subtype_mk _
def skV (v : V E) : Skew n (AdeleRingProduct E) →+ Skew n (SemilocalCompletion v) := mapSk (prA v) (adeleProjection_star v)
theorem continuous_skV (v : V E) : Continuous (skV (n := n) v) :=
  (continuous_matrix fun i j => (UnitaryWhittaker.Pl.continuous_adeleProjection v).comp ((continuous_apply_apply i j).comp continuous_subtype_val)).subtype_mk _
def πU (v : V E) (u : AdelicSiegelRadical E n) : Skew n (SemilocalCompletion v) := skV v (bU u)
theorem πU_spec (v : V E) (u : AdelicSiegelRadical E n) : evenFinitePlaceProjection v u.1 = UnitaryLift.nH (πU v u) := by
  rw [πU, skV, ← mapH_nH₂, nH_bU_eq_val]; rfl
theorem πU_mul (v : V E) (u u' : AdelicSiegelRadical E n) : πU v (u * u') = πU v u + πU v u' := by
  rw [πU, unipotentSkewPart_mul, map_add]; rfl
theorem πU_cont (v : V E) : Continuous (πU (n := n) v) := (continuous_skV v).comp continuous_bU
def eS (v : V E) (x : SemilocalCompletion v) : AdeleRingProduct E := (0, updateOver v 0 x)
theorem localProjection_localInclusion₆ (v : V E) (x) : prA v (eS v x) = x := by
  classical
  funext w
  show AutomorphicRepresentationsGL.ev w.1 (updateOver v 0 x) = x w
  rw [ev_updateOver, dif_pos w.2]
theorem prA_eS_of_ne {v v' : V E} (h : v' ≠ v) (x) : prA v' (eS v x) = 0 := by
  classical
  funext w
  show AutomorphicRepresentationsGL.ev w.1 (updateOver v 0 x) = 0
  rw [ev_updateOver, dif_neg (fun e => h (orb_eq' w.2 e))]; rfl
theorem eC_eS_eq_zero (v : V E) (x) (w : AutomorphicRepresentationsGL.CP E) : eC w (eS v x) = 0 := rfl
theorem continuous_eS₂ (v : V E) : Continuous (eS v) := by
  classical
  refine continuous_const.prodMk (AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ v.1 (fun x w hw => ?_) fun w => ?_)
  · rw [ev_updateOver, dif_neg hw]; simp
  · simp only [ev_updateOver]
    by_cases h : w ∈ v.1
    · simp only [dif_pos h]; exact continuous_apply (A := fun w : Ov v => Fv E w.1) ⟨w, h⟩
    · simp only [dif_neg h]; exact continuous_const
theorem eS_map_add (v : V E) (x y) : eS v (x + y) = eS v x + eS v y := adele_ext_components₂ (fun w => by simp [eC_eS_eq_zero]) fun v' => by
  by_cases h : v' = v
  · subst h; simp [localProjection_localInclusion₆]
  · simp [prA_eS_of_ne h]
theorem star_eS (v : V E) (x) : star (eS v x) = eS v (star x) := adele_ext_components₂ (fun w => by
    rw [eC_map_star, eC_eS_eq_zero, eC_eS_eq_zero, star_zero]) fun v' => by
  rw [adeleProjection_star]
  by_cases h : v' = v
  · subst h; simp [localProjection_localInclusion₆]
  · simp [prA_eS_of_ne h]
def eK (v : V E) (b : Skew n (SemilocalCompletion v)) : Skew n (AdeleRingProduct E) := ⟨of fun i j => eS v (b.1 i j), by
  have h : star b.1 = -b.1 := b.2
  refine Matrix.ext fun i j => ?_
  show star (eS v (b.1 j i)) = -eS v (b.1 i j)
  have e : star (b.1 j i) = -b.1 i j := congrFun₂ h i j
  have e0 : eS v (0 : SemilocalCompletion v) = 0 := adele_ext_components₂ (fun w => by simp [eC_eS_eq_zero]) fun v' => by
    by_cases h : v' = v
    · subst h; simp [localProjection_localInclusion₆]
    · simp [prA_eS_of_ne h]
  rw [star_eS, e]
  exact eq_neg_of_add_eq_zero_left (by rw [← eS_map_add]; simp [e0])⟩
theorem continuous_eK (v : V E) : Continuous (eK (n := n) v) :=
  (continuous_matrix fun i j => (continuous_eS₂ v).comp ((continuous_apply_apply i j).comp continuous_subtype_val)).subtype_mk _
theorem localSkewComponent_skewInclusion (v : V E) (b : Skew n (SemilocalCompletion v)) : skV v (eK v b) = b := Subtype.ext (by
  ext i j : 2; exact localProjection_localInclusion₆ v _)
theorem skV_eK_of_ne {v v' : V E} (h : v' ≠ v) (b : Skew n (SemilocalCompletion v)) : skV v' (eK v b) = 0 := Subtype.ext (by
  ext i j : 2; exact prA_eS_of_ne h _)
section S
variable (S : Finset (V E))
abbrev TS (S : Finset (V E)) (n : ℕ) := ∀ v : S, Skew n (SemilocalCompletion v.1)
def sk (t : TS S n) : Skew n (AdeleRingProduct E) := ∑ v : S, eK v.1 (t v)
def iU (t : TS S n) : AdelicSiegelRadical E n := ⟨UnitaryLift.nH (sk S t), mem_siegelRadical_iff₂.2 ⟨_, rfl⟩⟩
theorem bU_iU_eq_sk (t : TS S n) : bU (iU S t) = sk S t := Subtype.ext (bl_nH_eq_self _)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem continuous_iU₂ : Continuous (iU (E := E) (n := n) S) :=
  (continuous_siegelUnipotent₂.comp (continuous_finsetSum _ fun v _ => (continuous_eK v.1).comp (continuous_apply v))).subtype_mk _
theorem projection_iU_of_mem (t : TS S n) (v : S) : πU v.1 (iU S t) = t v := by
  classical
  rw [πU, bU_iU_eq_sk, sk, map_sum, Finset.sum_eq_single v (fun v' _ h => skV_eK_of_ne (fun e => h (Subtype.ext e.symm)) _)
    (by simp), localSkewComponent_skewInclusion]
theorem projection_iU_of_notMem (t : TS S n) {v : V E} (h : v ∉ S) : πU v (iU S t) = 0 := by
  rw [πU, bU_iU_eq_sk, sk, map_sum]
  exact Finset.sum_eq_zero fun v' _ => skV_eK_of_ne (fun e => h (by rw [e]; exact v'.2)) _
theorem iU_mem_Hfin (t : TS S n) : (iU S t).1 ∈ FinitePartUnitaryNN E n := mem_finitePartUnitaryNN₂.2 fun w => by
  have e : mapSk (eC w) (eC_map_star w) (sk S t) = 0 := by
    rw [sk, map_sum]
    exact Finset.sum_eq_zero fun v _ => Subtype.ext (Matrix.ext fun i j => eC_eS_eq_zero (E := E) v.1 ((t v).1 i j) w)
  show mapH (eC w) (eC_map_star w) (UnitaryLift.nH (sk S t)) = 1
  rw [mapH_nH₂, e]
  exact Subtype.ext (Units.ext (by show fromBlocks 1 0 0 1 = _; simp))
end S
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
open UnitaryWhittaker.Hh (AdelicSiegelRadical)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {ψ : UnramifiedTraceCharacter E} {du : Bool}
theorem ofReal_prod_cpow {ι : Type} (T : Finset ι) (c : ι → ℝ) (hc : ∀ v, 0 ≤ c v) (s : ℂ) :
    ((∏ v ∈ T, c v : ℝ) : ℂ) ^ s = ∏ v ∈ T, (c v : ℂ) ^ s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert w T hw ih =>
    rw [Finset.prod_insert hw, Finset.prod_insert hw, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hc w) (Finset.prod_nonneg fun v _ => hc v), ih]
theorem hv_pos (hG : StGSec ψ n) {v : V E} (g : LocalEvenUnitary n v) : 0 < hv g := ((hG.1 v 1 0 g).2.1)
theorem hv_eq_one_of_mem_KH (hG : StGSec ψ n) {v : V E} {k : LocalEvenUnitary n v} (hk : k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v) : hv k = 1 :=
  ((hG.1 v 1 0 1).2.2 k hk).2
theorem localFlatSection_apply {v : V E} (s : ℂ) (f : LocalEvenUnitary n v → FnL n v) (x : LocalEvenUnitary n v) (a) : localHeightTwist s f x a = (hv x : ℂ) ^ s * f x a := rfl
theorem pure_split (hs : SiegelHeightProperties E n) (hG : StGSec ψ n) {f : AdelicUnitaryNN E n → ℂ} {FR fv} (hp : IsPureTensorSection ψ f FR fv) (hl : LocSec ψ π du fv) (s : ℂ)
    (g : AdelicUnitaryNN E n) : (∀ᶠ v : V E in cofinite, localHeightTwist s (fv v) (evenFinitePlaceProjection v g) 1 = 1) ∧ (hH g : ℂ) ^ s * SectionWhittakerValue₂ ψ f g =
      (hH (hI g) : ℂ) ^ s * FR (hI g) * ∏ᶠ v, localHeightTwist s (fv v) (evenFinitePlaceProjection v g) 1 := by
  have h : ∀ᶠ v : V E in cofinite, hv (evenFinitePlaceProjection v g) = 1 ∧ fv v (evenFinitePlaceProjection v g) 1 = 1 := by
    filter_upwards [ae_K g, hl.2] with v h1 h2
    exact ⟨hv_eq_one_of_mem_KH hG h1, by rw [h2.2 _ h1]; exact h2.1.1⟩
  refine ⟨h.mono fun v h => by simp [localFlatSection_apply, h.1, h.2], ?_⟩
  set T := (eventually_cofinite.1 h).toFinset
  have hT : ∀ v ∉ T, hv (evenFinitePlaceProjection v g) = 1 ∧ fv v (evenFinitePlaceProjection v g) 1 = 1 := fun v hx => by
    by_contra h'; exact hx ((Set.Finite.mem_toFinset _).2 h')
  have e0 : hI g * hF g = g := hI_hF g
  have e1 := hG.2.1 _ (hI_mem g) _ (hF_mem g)
  have e2 := hp _ (hI_mem g) _ (hF_mem g)
  simp only [e0, evenFinitePlaceProjection_hF] at e1 e2
  rw [e1, e2, finprod_eq_prod_of_mulSupport_subset (s := T), finprod_eq_prod_of_mulSupport_subset (s := T),
    finprod_eq_prod_of_mulSupport_subset (s := T)]
  · rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hs.2.1 _).le (Finset.prod_nonneg fun v _ => (hv_pos hG _).le),
      ofReal_prod_cpow _ _ (fun _ => (hv_pos hG _).le)]
    simp only [localFlatSection_apply, Finset.prod_mul_distrib]; ring
  all_goals
    intro v hx
    by_contra h'
    exact hx (by simp [localFlatSection_apply, (hT v h').1, (hT v h').2])
theorem evenFinitePlaceProjection_weylLeviTranslate (v : V E) : evenFinitePlaceProjection v (WeylLeviTranslate : AdelicUnitaryNN E n) = UnitaryLift.mH (dSign n (SemilocalCompletion v)) * UnitaryLift.nH 0 * (w0 n (SemilocalCompletion v))⁻¹ := by
  have e0 : UnitaryLift.nH (0 : Skew n (SemilocalCompletion v)) = 1 := Subtype.ext (Units.ext (by simp [UnitaryLift.nH, mkU]))
  have e1 : evenFinitePlaceProjection v (mA (dA : LA E n)) = UnitaryLift.mH (dSign n (SemilocalCompletion v)) := by
    show mapH (prA v) (adeleProjection_star v) (UnitaryLift.mH (jG dA)) = _
    rw [mapH_mH₂, jG_dA_eq_dSign, map_dSign]
  have e2 : evenFinitePlaceProjection v (w0 n (AdeleRingProduct E)) = w0 n (SemilocalCompletion v) := map_w0 _ _
  rw [WeylLeviTranslate, map_mul, map_inv, map_inv, e1, e2, e0, mul_one, ← map_inv, dSign_inv]
theorem abA_dSign (v : V E) : abA (dSign n (SemilocalCompletion v)) = 1 := by
  have h := absDet_mul₂ (dSign n (SemilocalCompletion v)) (dSign n (SemilocalCompletion v))
  rw [dSign_sq, absDet_one₃] at h
  have p := absDet_pos₃ (dSign n (SemilocalCompletion v))
  nlinarith
theorem loc_Y (hG : StGSec ψ n) {v : V E} {P : Submodule ℂ (FnL n v)} {g : LocalEvenUnitary n v → FnL n v} (hg : IsSec P 0 g) (s : ℂ)
    (z : LocalEvenUnitary n v) : localHeightTwist s g (evenFinitePlaceProjection v WeylLeviTranslate * z) 1 = localHeightTwist s g ((w0 n (SemilocalCompletion v))⁻¹ * z) (dSign n _) := by
  rw [evenFinitePlaceProjection_weylLeviTranslate, mul_assoc, localFlatSection_apply, localFlatSection_apply, hg.2.1, (hG.1 v _ _ _).1, abA_dSign]
  simp [SymplecticTransfer.rt]
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
open UnitaryWhittaker.Hh (AdelicSiegelRadical)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {ψ : UnramifiedTraceCharacter E} {du : Bool}
  {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {F : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
theorem fp_split {V : Type} {g : V → ℂ} (h : ∀ᶠ v in cofinite, g v = 1) (S : Finset V) :
    open Classical in ∏ᶠ v, g v = (∏ v ∈ S, g v) * ∏ᶠ v, if v ∈ S then 1 else g v := by
  classical
  have e : g = fun v => (if v ∈ S then g v else 1) * if v ∈ S then 1 else g v := by
    ext v; split_ifs <;> simp
  conv_lhs => rw [e]
  rw [finprod_mul_distrib (S.finite_toSet.subset fun v hv => by by_contra h'; exact hv (if_neg h'))
    ((eventually_cofinite.1 h).subset fun v hv h' => hv (by simp [h'])),
    finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by by_contra h'; exact hv (if_neg h')]
  congr 1
  exact Finset.prod_congr rfl fun v hv => if_pos hv
theorem neg_inv {T : Type} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] (τ : Measure T) [τ.IsAddHaarMeasure] :
    τ.IsNegInvariant := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (0 : T)
  have := Measure.regular_of_isAddLeftInvariant (μ := τ) hK ⟨0, mem_interior_iff_mem_nhds.2 hK1⟩ hK.measure_lt_top.ne
  infer_instance
def LocalIntertwiningIntegral {v : V E} (s : ℂ) (g : LocalEvenUnitary n v → FnL n v) (x : LocalEvenUnitary n v) : ℂ :=
  ∫ b, localHeightTwist s g ((w0 n (SemilocalCompletion v))⁻¹ * UnitaryLift.nH b * x) (dSign n _) ∂volU n v
theorem whittaker_intertwining_factorization₂ (hs : SiegelHeightProperties E n) (hG : StGSec ψ n) (hb : SecBd π) (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) (S : Finset (V E))
    (FR : AdelicUnitaryNN E n → ℂ) (fA : LocalSectionFamily₃ E n) : ∃ B : ℂ → AdelicUnitaryNN E n → ℂ, ∀ f fv, Sec π du f → IsPureTensorSection ψ f FR fv → LocSec ψ π du fv →
      (∀ v ∉ S, fv v = fA v) → ∀ s : ℂ, (n : ℝ) / 2 < s.re → ∀ y ∈ ArchimedeanPartUnitaryNN E n, ∀ x ∈ FinitePartUnitaryNN E n, (∀ v ∉ S, evenFinitePlaceProjection v x = 1) →
      SectionWhittakerValue₂ ψ (Mop ν s f) (y * x) = B s y * ∏ v ∈ S, LocalIntertwiningIntegral s (fv v) (evenFinitePlaceProjection v x) := by
  classical
  have := hq.1
  have := UnitaryWhittaker.Hh.sfU ν
  let b : ℂ → AdelicUnitaryNN E n → AdelicSiegelRadical E n → ℂ := fun s y u => (hH (hI (WeylLeviTranslate * u.1 * y)) : ℂ) ^ s * FR (hI (WeylLeviTranslate * u.1 * y)) *
    ∏ᶠ v, if v ∈ S then 1 else localHeightTwist s (fA v) (evenFinitePlaceProjection v WeylLeviTranslate * UnitaryLift.nH (πU v u)) 1
  let A : Set (TS S n) := Set.univ.pi fun v => {b | ∀ i j, ‖b.1 i j‖ ≤ 1}
  have hA : MeasurableSet A := .univ_pi fun v => skew_ball_open (v := v.1) one_pos |>.measurableSet
  have hA1 : Measure.pi (fun v : S => volU n v.1) A = 1 := by simp [A, Measure.pi_pi, UnitaryLift.matrixVolume_integral_eq_one]
  refine ⟨fun s y => ∫ u, A.indicator 1 (fun v : S => πU v.1 u) * b s y u ∂ν, fun f fv hf hp hl hA' s hsr y hy x hx hxv => ?_⟩
  obtain ⟨h1, h2⟩ := whM (ψ := ψ) hs hb hq hf hsr (y * x)
  let a : TS S n → ℂ := fun t => ∏ v : S, localHeightTwist s (fv v) ((w0 n (SemilocalCompletion v.1))⁻¹ * UnitaryLift.nH (t v) * evenFinitePlaceProjection v.1 x) (dSign n _)
  have e : TranslatedWhittakerIntegrand ψ s f (y * x) = fun u => a (fun v : S => πU v.1 u) * b s y u := by
    ext u
    obtain ⟨k1, k2⟩ := pure_split hs hG hp hl s (WeylLeviTranslate * u.1 * (y * x))
    have hc : ∀ v, evenFinitePlaceProjection v (WeylLeviTranslate * u.1 * (y * x)) = evenFinitePlaceProjection v WeylLeviTranslate * UnitaryLift.nH (πU v u) * evenFinitePlaceProjection v x := fun v => by
      rw [map_mul, map_mul, map_mul, πU_spec, mem_archimedeanPartUnitaryNN₂.1 hy v, one_mul]
    have hc2 : hI (WeylLeviTranslate * u.1 * (y * x)) = hI (WeylLeviTranslate * u.1 * y) := by
      rw [← mul_assoc, map_mul _ _ x, hI_fin hx, mul_one]
    rw [TranslatedWhittakerIntegrand, k2, fp_split k1 S, ← Finset.prod_coe_sort S, hc2]
    have p1 : ∏ v : S, localHeightTwist s (fv v.1) (evenFinitePlaceProjection v.1 (WeylLeviTranslate * u.1 * (y * x))) 1 =
        ∏ v : S, localHeightTwist s (fv v.1) ((w0 n (SemilocalCompletion v.1))⁻¹ * UnitaryLift.nH (πU v.1 u) * evenFinitePlaceProjection v.1 x) (dSign n _) :=
      Finset.prod_congr rfl fun v _ => by rw [hc, mul_assoc, loc_Y hG (hl.1 v.1) s, mul_assoc]
    have key : ∀ P Q Q' A : ℂ, Q = Q' → A * (P * Q) = P * (A * Q') := fun P Q Q' A h => by subst h; ring
    rw [p1]
    simp only [a, b]
    exact key _ _ _ _ (finprod_congr fun v => by
      split_ifs with h
      · rfl
      · rw [hc, hxv v h, mul_one, hA' v h])
  rw [e] at h1
  have hτ : (Measure.pi fun v : S => volU n v.1).IsNegInvariant := by
    have := fun v : S => neg_inv (volU n v.1)
    infer_instance
  rw [h2, e, SymplecticTransfer.GlobalIntertwining.shear ν (Measure.pi fun v : S => volU n v.1) (continuous_iU₂ S).measurable
    (continuous_pi fun v : S => πU_cont v.1).measurable (fun t u => funext fun v => by
      rw [πU_mul, projection_iU_of_mem]; rfl) (measurable_one.indicator hA)
    ((integrable_indicator_iff hA).2 (integrableOn_const (by simp [hA1])))
    (by rw [integral_indicator hA]; simp [Measure.real, hA1]) (fun t u => ?_) h1]
  · simp only [a]
    rw [integral_fintype_prod_eq_prod (fun (v : S) b => localHeightTwist s (fv v)
      ((w0 n (SemilocalCompletion v.1))⁻¹ * UnitaryLift.nH b * evenFinitePlaceProjection v.1 x) (dSign n _))]
    rw [← Finset.prod_coe_sort S, mul_comm]
    rfl
  · have e1 : hI (WeylLeviTranslate * (iU S t * u).1 * y) = hI (WeylLeviTranslate * u.1 * y) := by
      rw [Subgroup.coe_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hI_fin (iU_mem_Hfin S t), one_mul]
    simp only [b, e1]
    congr 1
    refine finprod_congr fun v => ?_
    split_ifs with h
    · rfl
    · rw [πU_mul, projection_iU_of_notMem S t h, zero_add]
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingPlaceByPlace
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC jG tG jG_tG_eq_self tG_jG_eq_self)
open UnitaryWhittaker.UnramifiedFixedVectorUnique (SphOff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {ψ : UnramifiedTraceCharacter E} {du : Bool}
theorem sec_maximalCompactInvariant {v : V E} (hI : UnitaryLift.IwasawaProperties n v) {P} {g : LocalEvenUnitary n v → FnL n v} (hg : IsSec P 0 g)
    (hk : ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, g k = g 1) (x : LocalEvenUnitary n v) {k} (hk' : k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v) : g (x * k) = g x := by
  obtain ⟨a, b, k0, h0, rfl⟩ := hI.2.1 x
  rw [mul_assoc, hg.2.1, hg.2.1, hk _ (mul_mem h0 hk'), hk _ h0]
theorem ae_one {fv : LocalSectionFamily₃ E n} (hG : StGSec ψ n) (hl : LocSec ψ π du fv) (x : AdelicUnitaryNN E n) :
    ∀ᶠ v : V E in cofinite, fv v (evenFinitePlaceProjection v x) 1 = 1 := by
  filter_upwards [ae_K x, hl.2] with v h1 h2
  rw [h2.2 _ h1]; exact h2.1.1
theorem pure_T {fv : LocalSectionFamily₃ E n} {f FR : AdelicUnitaryNN E n → ℂ} (hG : StGSec ψ n) (hp : IsPureTensorSection ψ f FR fv) (hl : LocSec ψ π du fv)
    (T : Finset (V E)) {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (hx : x ∈ FinitePartUnitaryNN E n) : open Classical in
    SectionWhittakerValue₂ ψ f (y * x) = FR y * ((∏ v ∈ T, fv v (evenFinitePlaceProjection v x) 1) * ∏ᶠ v, if v ∈ T then 1 else fv v (evenFinitePlaceProjection v x) 1) := by
  rw [hp y hy x hx, fp_split (ae_one hG hl x) T]
theorem right_inv {v : V E} (hG : StGSec ψ n) {P} {g : LocalEvenUnitary n v → FnL n v} (hg : IsSec P 0 g) {k : LocalEvenUnitary n v}
    (h : ∀ y, g (y * k) 1 = g y 1) (y : LocalEvenUnitary n v) : g (y * k) = g y := by
  funext a
  have e0 : UnitaryLift.nH (0 : Skew n (SemilocalCompletion v)) = 1 := Subtype.ext (Units.ext (by simp [UnitaryLift.nH, mkU]))
  have e := h (UnitaryLift.mH a * UnitaryLift.nH 0 * y)
  rw [mul_assoc, hg.2.1, hg.2.1] at e
  simp only [Pi.smul_apply, SymplecticTransfer.rt, one_mul, smul_eq_mul] at e
  have n0 : ((abA a : ℝ) : ℂ) ^ ((0 : ℂ) + n / 2) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, (absDet_pos₃ a).ne']
  exact mul_left_cancel₀ n0 e
end UnitaryWhittaker.UnfoldingPlaceByPlace
end
end
