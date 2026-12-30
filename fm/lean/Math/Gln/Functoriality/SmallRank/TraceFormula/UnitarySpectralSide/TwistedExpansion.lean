import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.LocalOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.TwistedOrbitalIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.StandardFrame
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.BlockDiagonalMatrices
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.KernelConvolution
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LefschetzNumber
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.HomotopyToIdentity
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.ArchimedeanComponent
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.TrivialCoefficients
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
open scoped NumberField Matrix Topology Classical Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalOperatorTraces
open MatrixAlgebraLatticeDatum OrbitalEulerProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem locConstCompact_twistedTestFunction (hS : SimpleTraceFormula.Soft E (n + 1)) (hO : LocalOrbitalIntegralBasics) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)) : IsLocallyConstantCompactSupport₂ (fH W τ) := by
  obtain ⟨S, s1, s2⟩ := exS W τ.ae
  rw [← Ph_empty_eq_fH W 0 S hS s1 τ s2]
  exact lcc_Ph_of_forall_lcc _ S _ hS hO (fun w => (τ.cj w).1) _
theorem cuspLoc_fH_mul_inc_mul (hS : SimpleTraceFormula.Soft E (n + 1)) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)) {w} (hw : w ∈ W.W) (hc : CuspLoc (τ.f w)) (y z) :
    CuspLoc fun g => fH W τ (y * UnitaryTraceFormula.inc w g * z) := by
  obtain ⟨S₀, s1, s2⟩ := exS W τ.ae
  have hW : ∀ u ∈ insert w S₀, u ∈ W.W := fun u hu => by rcases Finset.mem_insert.1 hu with rfl | h; exacts [hw, s1 u h]
  have wS := Finset.mem_insert_self w S₀
  rw [← Ph_empty_eq_fH W 0 _ hS hW τ fun u a b => s2 u a fun c => b (Finset.mem_insert_of_mem c)]
  have a : ∀ g u, u ≠ w → cp u (y * finiteAdelicPlaceInclusion w g * z) = cp u (y * z) := fun g u h => by simp [cp_iw_eq_one_of_ne w h]
  have e : ∀ g, IndicatorFactorProduct 0 (insert w S₀) τ.f ∅ (y * UnitaryTraceFormula.inc w g * z) = (if cp w (th (y * z)) ∈ Kw w _ then 1 else 0) *
      (ind (insert w S₀) (y * z) * ∏ u ∈ (insert w S₀).erase w, fac 0 τ.f ∅ u (y * z)) *
      τ.f w (cp w (th (y * z)) * cp w y * g * cp w z) := fun g => by
    rw [inc_eq, IndicatorFactorProduct, ← Finset.mul_prod_erase _ _ wS, mul_left_comm, rest_eq W 0 _ τ.f hW ∅ wS fun u h _ => a g u h, fac,
      if_neg (Finset.notMem_empty _), th_loc (a g _ (W_ne W hw))]
    simp only [map_mul (cp w), cp_iw_self, mul_assoc]
    split_ifs <;> ring
  intro c h _ _ ν hν x x'
  simp only [e, integral_const_mul]
  have := hc c h ν hν (cp w (th (y * z)) * cp w y * x) (x' * cp w z)
  simp only [mul_assoc] at this ⊢
  rw [this, mul_zero, mul_zero, mul_zero]
theorem regS_of_fH_ne_zero (hS : SimpleTraceFormula.Soft E (n + 1)) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)) {u} (hu : u ∈ W.W) (hr : SupportedOnRegularSemisimple (τ.f u))
    (b : (StandardMatrixAlgebra E (n + 1))ˣ) (x) (h : fH W τ (e0 E _ (star x * rat b * x)) ≠ 0) : IsRegularSemisimpleUnit (E := E) (n + 1) (twistedNorm₂ b) := by
  have h1 : τ.f u (cp u (twistedNorm₂ (e0 E _ (star x * rat b * x)))) ≠ 0 := fun z => h (by
    unfold fH
    split_ifs
    · rw [finprod_mem_def]
      refine finprod_eq_zero _ u (by rw [Set.mulIndicator_of_mem hu, z]) ?_
      have : ∀ᶠ w in cofinite, Set.mulIndicator W.W (fun w => τ.f w (cp w (twistedNorm₂ (e0 E _ (star x * rat b * x))))) w = 1 := by
        filter_upwards [τ.ae, hS.ae (twistedNorm₂ (e0 E _ (star x * rat b * x)))] with w b1 b2
        exact Set.mulIndicator_apply_eq_one.2 fun _ => by rw [b1, UnitaryTraceFormula.one, if_pos b2]
      exact this
    · rfl)
  have h2 := hr _ h1
  have st : star (rat (E := E) b) = rat (star b) := Units.ext (by simp [rat])
  have e : twistedNorm₂ (e0 E _ (star x * rat b * x)) = (e0 E _ x)⁻¹ * e0 E _ (rat (twistedNorm₂ b)) * e0 E _ x := by
    rw [twistedNorm₂, ← e0_star, twistedNorm₂]
    simp only [star_mul, star_star, st, map_mul, map_inv]
    group
  rw [e, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← mul_assoc, Units.mul_inv, one_mul] at h2
  have e2 : (cp u (e0 E _ (rat (twistedNorm₂ b)))).val = (twistedNorm₂ b).val.map (algebraMap E (Fv E u)) := by
    show (e0 E _ (rat (twistedNorm₂ b))).val.map (AutomorphicRepresentationsGL.ev u) = _
    rw [e0_rat]; rfl
  rw [e2, Matrix.charpoly_map, Polynomial.separable_map] at h2
  exact BlockIntegralVolume.regularSemisimple_of_separable_charpoly h2
end UnitaryTraceFormula.LocalOperatorTraces
namespace UnitaryTraceFormula
open LocalOperatorTraces
theorem hPK : TwistedExpansionOfInputs := by
  rintro ⟨-, -, hO, hT, hU, hP⟩ hl0 locr smo gl ms h2 spec E _ _ n hB l
  have hN := Nat.succ_pos n
  obtain ⟨A', ι, κ, δ, _, _, _, _, _, _, _, _, _, S, w, sa, sw, hsp⟩ := spec E n hB.1.1 hB.2.1 l
  obtain ⟨d⟩ := nonempty_latticeDatum E n hU hT SimpleTraceFormula.smoothedCuspFormsBounded₂_holds
  have := d.lgH
  have := d.lgF
  have := d.hf
  have := d.hG
  have sf := hU E (StandardMatrixAlgebra E (n + 1)) (n + 1) (A0 E n) hN
  have lg := sf.2.2.2.2.1
  have st := setH d l S w sa
  obtain ⟨M, i, I, hH, II, hint, htr⟩ := UnitaryBaseChange.aut eulerPoincareExists_holds eulerPoincare_casimir_eigenvalue eulerPoincare_homotopic_id eulerPoincare_decomposition _ A' ι κ _ δ d.g S w lg (smooth_of_contDiff_chart d S sa.r) sa.II 1 _ st.th
  refine ⟨d.μf, M, I, hsp d M i I hH, fun W => ?_⟩
  have L := fun (Pi : Cusp E (Fin (n + 1))) u => locr hO hl0 E (n + 1) u hN (Pi.loc u) (LocalCoefficients.locF_holds E _ Pi u).1.1
  obtain ⟨σ, ε, he, hτ⟩ := decomp_all lg fla l sa sw st.th hH (spectralComparison_latticeDatum d SimpleTraceFormula.cuspidalModelComparison_holds arc smo gl ms h2 ExteriorWeightCohomology.w5 hH) d.hS hO
    (fun Pi u h => ((L Pi u).2.2.2.2.2.2.2 h).2.2.1) d.μf W
  have lc : ∀ τ, IsLocallyConstantCompactSupport₂ fun x => fH W τ (e0 E (n + 1) x) := fun τ =>
    ⟨(locConstCompact_twistedTestFunction d.hS hO W τ).1.comp_continuous (e0 E _).continuous, (locConstCompact_twistedTestFunction d.hS hO W τ).2.comp_homeomorph (e0 E _).toHomeomorph⟩
  have v : (d.μf.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} : ℂ) ≠ 0 := by
    have c := (d.hS.cptS ∅ (fun u => Kw u (n + 1)) (fun u => (hO E u _).2.2.1) fun _ _ => subset_rfl)
    let K := (⨅ u, (Kw u (n + 1)).comap (cp u)).comap (e0 E (n + 1)).toMulEquiv.toMonoidHom
    have e : (K : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) = {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} := Set.ext fun x => by
      simp only [K, SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_iInf]; rfl
    rw [← e]
    exact vol_ne (e ▸ (isOpen_adelicMaximalCompact d.hS).preimage (e0 E _).continuous) (e ▸ (e0 E _).toHomeomorph.isCompact_preimage.2 c)
  obtain ⟨vol, hv⟩ : ∃ vol : ℂ, vol = (d.μf.real {x | e0 E _ x ∈ EverywhereIntegralSet E (n + 1)} : ℂ) := ⟨_, rfl⟩
  rw [← hv] at v
  have c0 : ∀ Pi, σ * ε Pi / vol ≠ 0 ↔ σ ≠ 0 ∧ ε Pi ≠ 0 := fun Pi => by simp [v]
  have K0 := fun u => (hO E u (n + 1)).2.2.2.2.1
  refine ⟨fun Pi => σ * ε Pi / vol, hH.hm, ⟨inferInstance, inferInstance⟩, hint, ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun Pi h => (he Pi).1 ((c0 Pi).1 h).2, fun Pi Pi' h a b => (c0 Pi).2 ⟨((c0 Pi').1 h).1, (he Pi).2 ⟨a, b⟩⟩,
    fun τ => ⟨locConstCompact_twistedTestFunction d.hS hO W τ, ?_⟩, ?_⟩
  · exact fun Pi u _ f f' c a b => (L Pi u).2.1 f f' c a.1 b.1
  · intro Pi u _ _ h f a b
    by_contra z
    have := (L Pi u).2.2.2.1 0 f a.1 (by rwa [K0]) z
    rw [K0] at this
    exact absurd h (by simp [hex, auxiliaryDatum, show (Pi.loc u).Sph from this])
  · intro Pi u _ _ α h
    have s : (Pi.loc u).Sph := by by_contra z; simp [hex, auxiliaryDatum, z] at h
    obtain rfl : AutomorphicTensorProduct.sat (Pi.loc u) = α := by simpa [hex, auxiliaryDatum, s] using h
    obtain ⟨a, b, c, e, -⟩ := (L Pi u).2.2.2.2.2.2.2 s
    exact ⟨a, b, c, fun f hf => e f hf.1⟩
  · exact fun Pi => (LocalHarmonicAnalysis.flathAll E _ Pi).unr.mono fun u h _ => by simp [hex, auxiliaryDatum, h _ (LocalCoefficients.locF_holds E _ Pi u).1]
  · intro m hm
    have := d.hS.lgF
    refine (hτ (t0 m hO hm) (lc _)).1.subset fun Pi ⟨a, b⟩ => mul_ne_zero (mul_ne_zero ((c0 Pi).1 a).1 ((c0 Pi).1 a).2)
      (finprod_ne_zero fun u => ?_)
    by_cases hu : u ∈ W.W
    · obtain ⟨f, f1, f2, f3⟩ := b u hu
      simp only [hu, finprod_true]
      exact levelTrace_ne_zero (ρ := Pi.loc) m hO (L Pi u).1 ((L Pi u).2.2.2.1 _ f f1.1 f2 f3)
    · simp [hu]
  · rw [(hτ τ (lc τ)).2, SpectralExpansionFamily.val, mul_finsum, ← hv]
    refine finsum_congr fun Pi => ?_
    show _ = vol * (σ * ε Pi / vol * (hex ε).tm W Pi τ)
    field_simp
  · rintro τ ⟨u, hu, hr⟩ ⟨u', hu', hc⟩
    obtain ⟨q, -⟩ := (fR0.1 E n).2
    obtain ⟨pr, fi⟩ := hP hT hU E _ _ _ q hN
    obtain ⟨F, V, hF, oV, KV, hg⟩ := TwistedGeometricSide.twisted_geometric_side_scalar hN eulerPoincare_lefschetz_one sf pr fi d.g S w 1 _ st _ (lc τ) (regS_of_fH_ne_zero d.hS W τ hu hr)
    choose V' o1 o2 o3 using fun k : F => eulerPoincare_lefschetz_one _ A' ι κ S d.μG inferInstance inferInstance k (st.ell k (hF k k.2).1 (hF k k.2).2)
    obtain ⟨Φ, hΦ, hs, hid⟩ := htr (V ∩ ⋂ k, V' k) (oV.inter (isOpen_iInter_of_finite o1))
      (Set.subset_inter KV (Set.subset_iInter o2))
    have pk := eulerPoincare_continuous_hasCompactSupport w hΦ 1
    have pk' := eulerPoincare_continuous_hasCompactSupport w hΦ 1⁻¹
    simp only [one_mul] at pk
    have g2 := (hg (w.φ Φ) pk.1 pk.2 (fun x hx => by simp [Sym.CoefficientSystem.φ, Sym.sc, hs x fun c => hx c.1]) fun k hk => by
      rw [UnitaryGeometricSide.arch_int d.μG w Φ k 1 k (by simp) (o3 ⟨k, hk⟩ Φ hΦ fun x hx => hs x fun c => hx (Set.mem_iInter.1 c.2 _)), st.tr]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 3
      refine Units.ext ?_
      rw [st.θ, Matrix.coe_units_inv, Matrix.inv_eq_left_inv ((st.K k).1 (hF k hk).1 j), Matrix.conjTranspose_conjTranspose]).2
    have := hid _ (lc τ) (cuspFn_ten_of_cuspidal_at_place d _ pk'.1 pk'.2 _ (locConstCompact_twistedTestFunction d.hS hO W τ) u' (cuspLoc_fH_mul_inc_mul d.hS W τ hu' hc))
    rw [DD, ← this, g2, AlgebraicWeight₂.χ, sub_self]
end UnitaryTraceFormula
