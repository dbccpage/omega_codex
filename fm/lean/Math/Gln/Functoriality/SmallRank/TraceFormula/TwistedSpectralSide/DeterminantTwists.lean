import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.FixedVectors
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.LeviCentre
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.MixedSignaturePlaces
section
open NumberField Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DeterminantTwist
open AutomorphicRepresentationsGL
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {n r : ℕ}
theorem res_re (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (t : ℝ) :
    restrictRealParameterToComplex (φ.map fun a => (a.1, a.2 + t)) = (restrictRealParameterToComplex φ).map fun a => (a.1, a.2 + (t : ℂ)) := by
  simp only [restrictRealParameterToComplex, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  obtain ⟨a | a, x⟩ := a <;> simp <;> ring_nf
theorem inf_re (π : Cusp k (Fin n)) (t : ℝ) (τ : k →+* ℂ) :
    (π.twAbs t).inf τ = (π.inf τ).map (· + (t : ℂ)) := by
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [TotallyRealFunctoriality.parR_twAbs, res_re]
    simp only [pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  · rw [CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalCoefficients.locInf]
    simp only [pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  · rw [CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalCoefficients.locInf]
    simp only [antiholomorphicExponents, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
theorem inf_z (π : Cusp k (Fin n)) (z : ℂ) (τ : k →+* ℂ) :
    (π.twAbs z).inf τ = (π.inf τ).map (· + z) := by
  rw [show π.twAbs z = (π.twAbs (z.re : ℝ)).twAbs ((z.im : ℝ) * Complex.I) by
    rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_tw, Complex.re_add_im], CyclicBaseChange.L.UnitaryCuspFormChoice.infChar_twist_abs_imaginary, inf_re, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => by
    simp only [Function.comp]; rw [add_assoc, Complex.re_add_im]
def cc (z : ℂ) (g : GA k (Fin r)) : ℂ := ((abI (adelicDet g) : ℝ) : ℂ) ^ z
theorem cc_mul (z : ℂ) (a b : GA k (Fin r)) : cc z (a * b) = cc z a * cc z b := by
  simp only [cc]
  rw [AutomorphicRepresentationsGL.adelicDet_mul, ideleNorm_mul₃, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (ideleNorm_pos₂ _).le (ideleNorm_pos₂ _).le]
theorem cc_ne (z : ℂ) (a : GA k (Fin r)) : cc z a ≠ 0 := by
  have : ((abI (adelicDet a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ideleNorm_pos₂ _).ne'
  simp [cc, Complex.cpow_eq_zero_iff, this]
theorem norm_det_eq_one_of_mem_unitary {𝕜 : Type} [RCLike 𝕜] {g : GL (Fin r) 𝕜} (h : g ∈ UnitaryMaximalCompact 𝕜 (Fin r)) : ‖g.val.det‖ = 1 := by
  have e := congrArg Matrix.det (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 h)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at e
  have e2 : ‖star g.val.det * g.val.det‖ = ‖(1 : 𝕜)‖ := by rw [e]
  rw [norm_mul, norm_star, norm_one] at e2
  nlinarith [norm_nonneg g.val.det]
theorem finiteIdeleNorm_det_of_integral (h : GL (Fin r) (FiniteAdeles₄ k)) (hk : ∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r)) :
    abF (GeneralLinearGroup.det h) = 1 := by
  have : ∀ v, ‖AutomorphicRepresentationsGL.ev v (GeneralLinearGroup.det h).val‖ = 1 := fun v => by
    have e := SymplecticTransfer.norm_det_integralGLSubgroup (hk v)
    rwa [show (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h).val.det = AutomorphicRepresentationsGL.ev v (GeneralLinearGroup.det h).val by
      simp [RingHom.map_det]] at e
  simp only [abF, this, finprod_one]
theorem cc_fin (z : ℂ) (h : GL (Fin r) (FiniteAdeles₄ k)) (hk : ∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin r)) :
    cc z ((1, h) : GA k (Fin r)) = 1 := by
  have : abI (adelicDet ((1, h) : GA k (Fin r))) = 1 := by
    rw [ideleNorm_eq_prod]
    simp [adelicDet, finiteIdeleNorm_det_of_integral h hk]
  simp [cc, this]
theorem detTwist_eq_one_of_mem_compact (z : ℂ) {g : GA k (Fin r)} (h : g ∈ TwistedTraceFormula.S.ArchimedeanMaximalCompactSet k r) : cc z g = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have : abI (adelicDet g) = 1 := by
    have a1 : ∀ w, |(g.1.1 w).val.det| = 1 := fun w => by
      simpa [Real.norm_eq_abs] using norm_det_eq_one_of_mem_unitary (h1 w)
    rw [ideleNorm_eq_prod]
    simp [adelicDet, h3, finiteIdelicNorm_one, a1, norm_det_eq_one_of_mem_unitary (h2 _)]
  simp [cc, this]
theorem lvl (π : Cusp k (Fin r)) (z : ℂ) (e : AdelicSymplecticBasics.Pl k → ℕ) (h : TwistedTraceFormula.S.HasLevelAndArchimedeanTypeBound e π) : TwistedTraceFormula.S.HasLevelAndArchimedeanTypeBound e (π.twAbs z) := by
  obtain ⟨φ, m, ne, fin, inv⟩ := h
  refine ⟨mulFn (cc z) φ, ?_, ?_, ?_, ?_⟩
  · rw [Cusp.twAbs_val]; exact ⟨φ, m, rfl⟩
  · intro e0
    refine ne (funext fun a => ?_)
    have : cc z a * φ a = 0 := congrFun e0 a
    exact (mul_eq_zero.1 this).resolve_left (cc_ne z a)
  · have e1 : (fun x => SymplecticTransfer.rt x (mulFn (cc z) φ)) '' TwistedTraceFormula.S.ArchimedeanMaximalCompactSet k r =
        (mulFn (cc z)) '' ((fun x => SymplecticTransfer.rt x φ) '' TwistedTraceFormula.S.ArchimedeanMaximalCompactSet k r) := by
      rw [Set.image_image]
      refine Set.image_congr fun x hx => funext fun g => ?_
      show cc z (g * x) * φ (g * x) = cc z g * φ (g * x)
      rw [cc_mul, detTwist_eq_one_of_mem_compact z hx, mul_one]
    unfold IsRightTranslationFinite at fin ⊢
    rw [e1, ← Submodule.map_span]
    exact inferInstance
  · intro x hx a
    show cc z (a * (1, x)) * φ (a * (1, x)) = cc z a * φ a
    rw [cc_mul, cc_fin z x fun v => (hx v).1, mul_one, inv x hx a]
end DeterminantTwist
end
end
section
namespace TwistedTraceFormula.S
theorem twInf : TwInf := fun K _ n π z τ _ => DeterminantTwist.inf_z π z τ
theorem twSat : TwSat := fun K _ n π z v hn s =>
  BaseChangeAndInduction.SupportCharacterSeparation.sat_abs BaseChangeAndInduction.Main.glob π hn z s (AutomorphicTensorProduct.Sl.sph_abs z s)
theorem twLvl : TwLvl := fun K _ n π z e h => DeterminantTwist.lvl π z e h
end TwistedTraceFormula.S
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
def LevelConstantTermDegree : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) (e : Pl K → ℕ) (d : ℕ), IsInducedRepresentationElement l z R Φ →
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Φ) '' ArchimedeanMaximalCompactSet K n)) → (∀ ℓ : R.B.E →L[ℂ] ℂ, KTd d fun a => ℓ (Φ a)) →
  (∀ i, ∃ ψ ∈ (ρ i).fin, ψ ≠ 0 ∧ KTd d ψ) →
  (∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ LocalPrincipalCongruenceSet v n (e v)) →
    ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a) → ∀ i, HasLevelAndKTypeDegree e d (ρ i)
namespace KTypeDegreeTranslates
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open RamanujanSelberg.FiniteVectorLocalAveraging (tv)
open SymplecticTransfer (IntegralGLSubgroup)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {r : ℕ}
theorem k_comm {k : AutomorphicRepresentationsGL.GA K (Fin r)} (hk : k ∈ ArchimedeanMaximalCompactSet K r) (v : Pl K) (t) : k * finitePlaceEmbeddingGL v t = finitePlaceEmbeddingGL v t * k :=
  Prod.ext (by simp [finitePlaceEmbeddingGL]) (by simp [hk.2.2])
theorem kTypeDegree_sum_translate {d : ℕ} (v : Pl K) {ι : Type} [Fintype ι] (t : ι → AutomorphicComparison.GLv (Fin r) v) {ψ : AutomorphicRepresentationsGL.GA K (Fin r) → ℂ}
    (h : KTd d ψ) : KTd d (∑ i, tv v (t i) ψ) := fun a => by
  choose P hd hP using fun i => h (a * finitePlaceEmbeddingGL v (t i))
  refine ⟨∑ i, P i, (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => hd i), fun k hk => ?_⟩
  simp only [Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hP i k hk]
  show ψ (a * k * finitePlaceEmbeddingGL v (t i)) = _
  rw [mul_assoc, k_comm hk, mul_assoc]
end KTypeDegreeTranslates
open LeviCongruenceConjugation KTypeDegreeTranslates
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
theorem twLvl' : TwLvl' := fun K _ n π z e d ⟨φ, m, ne, inv, hd⟩ => by
  refine ⟨AutomorphicRepresentationsGL.mulFn (DeterminantTwist.cc z) φ, ?_, ?_, ?_, fun a => ?_⟩
  · rw [AutomorphicRepresentationsGL.Cusp.twAbs_val]; exact ⟨φ, m, rfl⟩
  · intro e0
    refine ne (funext fun a => ?_)
    have : DeterminantTwist.cc z a * φ a = 0 := congrFun e0 a
    exact (mul_eq_zero.1 this).resolve_left (DeterminantTwist.cc_ne z a)
  · intro x hx a
    show DeterminantTwist.cc z (a * (1, x)) * φ (a * (1, x)) = DeterminantTwist.cc z a * φ a
    rw [DeterminantTwist.cc_mul, DeterminantTwist.cc_fin z x fun v => (hx v).1, mul_one, inv x hx a]
  · obtain ⟨P, h1, h2⟩ := hd a
    refine ⟨DeterminantTwist.cc z a • P, (MvPolynomial.totalDegree_smul_le _ _).trans h1, fun k hk => ?_⟩
    show DeterminantTwist.cc z (a * k) * φ (a * k) = _
    rw [DeterminantTwist.cc_mul, DeterminantTwist.detTwist_eq_one_of_mem_compact z hk, mul_one, h2 k hk, MvPolynomial.smul_eval]
theorem levelConstantTermDegree_holds : LevelConstantTermDegree := fun K _ n l ρ z R Φ e d hΦ _ _ hs hP i => by
  obtain ⟨ψ0, h0, n0, q0⟩ := hs i
  obtain ⟨φ, m, n1, q, hf⟩ := glob' (ρ i) (fun v => LocalPrincipalCongruenceSet v (l.m i) (e v)) (fun v k hk => hk.1) (fun v =>
    loc_fix R hΦ (fun j => LocalPrincipalCongruenceSet v (l.m j) (e v)) (fun j => one_mem_localPrincipalCongruenceSet v _ _) (fun j => localPrincipalCongruenceSet_mem_nhds_one v _ _) (fun j k hk => hk.1)
      (fun m hm k hk a => hP (finitePlaceEmbeddingGL v _).2 (fun u => by
        by_cases h : u = v
        · subst h
          rw [show GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) _ = _ from AutomorphicRepresentationsGL.Loc.cp_jF_snd u _]
          exact conj_mem_localPrincipalCongruenceSet hk (levi_mem_localPrincipalCongruenceSet l hm)
        · rw [show GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) _ = _ from AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h _]
          exact one_mem_localPrincipalCongruenceSet u _ _) a) i) (KTd d) (fun v ι _ t ψ h => kTypeDegree_sum_translate v t h) h0 n0 q0
  exact ⟨φ, m.1, n1, fun h hh a => hf h hh a, q⟩
end TwistedTraceFormula.S
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace TwistedTraceFormula.S
def CuspidalConstantTermDegree : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (β : SymplecticTransfer.Blocks n)
  (d : ℕ), 1 ≤ n → Lvl J → (∀ v ∈ V, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → Hyp J F → HUm F → KTd d F →
  (∀ τ, HasGelfandEigenvalues F τ (lam τ)) → HkE V c F → 2 ≤ β.r → ¬ CTz β F → (∀ β', Fine β β' → CTz β' F) →
  ∃ (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E), l.β = β ∧ IsInducedRepresentationElement l z R Φ ∧ Trans J V lam c Φ ∧ BlockCoefficientsGelfandEigenvalues l R ∧
      (∀ ℓ : R.B.E →L[ℂ] ℂ, KTd d fun a => ℓ (Φ a)) ∧ ∀ i, ∃ ψ ∈ (ρ i).fin, ψ ≠ 0 ∧ KTd d ψ
theorem eigToDat_of'' (h1 : ExistsNonzeroConstantTermSmooth) (h2 : CuspidalConstantTermDegree) (h3 : SphericalOfConstantTerm) (h4 : SatakeOfConstantTerm) (h5 : InfCharOfConstantTermBlock) (h6 : LevelConstantTermDegree)
    (t1 : TwInf) (t2 : TwSat) (t3 : TwLvl') : EigToDat' := by
  intro K _ n J V F lam c d hn hJ hV hF hum hd hA hH
  obtain ⟨β, hβ2, hβc, hβf⟩ := ProjectionCommutation.exists_max F (h1 K n J F lam hn hJ hF hum hA)
  obtain ⟨l, ρ, z, R, Φ, hl, hI, hT, hB, hΦd, hψ⟩ := h2 K n J V F lam c β d hn hJ hV hF hum hd hA hH hβ2 hβc hβf
  subst hl
  let B : AutomorphicTensorProduct.Isob K := Finset.univ.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ProjectionCommutation.m_pos l i)
  have memB : ∀ π ∈ B, ∃ i, π = AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ProjectionCommutation.m_pos l i) := by
    intro π hπ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact ⟨i, rfl⟩
  have kinv : ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → ∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K),
      GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) →
      (∀ u, u ≠ v → GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) h = 1) → ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a := by
    intro v hv h hk h1 a
    refine hT.jinv h (fun u => ?_) a
    by_cases hu : u = v
    · subst hu; rw [hv]; exact hk
    · rw [h1 u hu]; exact one_mem _
  have sph : ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → AutomorphicTensorProduct.SphI B v := by
    intro v hv π hπ
    obtain ⟨i, rfl⟩ := memB π hπ
    exact AutomorphicTensorProduct.Sl.sph_abs (z i) (h3 K n l ρ z R Φ v hI (kinv v hv) i)
  refine ⟨B, ?_, ?_, ?_, ?_, sph, ?_⟩
  · simpa [B] using hβ2
  · simp only [AutomorphicTensorProduct.rank, B, Multiset.map_map, Function.comp_def]
    rw [← Finset.sum_eq_multiset_sum]
    exact ProjectionCommutation.sum_m l
  · intro τ
    rw [← h5 K n l ρ z R Φ τ (lam τ) hI hB hT.finiteDimensionalCompactTranslates hT.smR hT.smC (fun ℓ => hT.arch τ ℓ)]
    simp only [B, Multiset.bind_map]
    exact Multiset.bind_congr fun i _ => t1 K _ (ρ i) (z i) τ (ProjectionCommutation.m_pos l i)
  · intro v hv
    refine ⟨sph v (hV v hv), fun k hk => ?_⟩
    rw [h4 K n l ρ z R Φ v (c v) hI (kinv v (hV v hv)) (fun k hk ℓ a => hT.hk ℓ v hv k hk a) k hk]
    congr 1
    simp only [AutomorphicTensorProduct.satI, B, Multiset.bind_map]
    exact Multiset.bind_congr fun i _ =>
      (t2 K _ (ρ i) (z i) v (ProjectionCommutation.m_pos l i) (h3 K n l ρ z R Φ v hI (kinv v (hV v hv)) i)).symm
  · intro e he π hπ
    obtain ⟨i, rfl⟩ := memB π hπ
    exact t3 K _ (ρ i) (z i) e d
      (h6 K n l ρ z R Φ e d hI hT.finiteDimensionalCompactTranslates hΦd hψ (fun h hh a => hT.jinv h (fun v => he v (hh v)) a) i)
end TwistedTraceFormula.S
end
end
section
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
def HasBlockDegreeLE (l : UnitaryConverseTheorem.Lev n) {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (d : ℕ) (x : R.B.E) : Prop :=
  x ≠ 0 ∧ ∀ (i : Fin l.β.r) (ℓ : R.B.E →L[ℂ] ℂ), ∃ P : MvPolynomial (KX K (l.m i)) ℂ, P.totalDegree ≤ d ∧
    ∀ k ∈ ArchimedeanMaximalCompactSet K (l.m i), ℓ (R.B.ρ (bI l i k) x) = MvPolynomial.eval (fun x => (kx k x : ℂ)) P
def BlockDegreeYieldsFiniteVectors (l : UnitaryConverseTheorem.Lev n) {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) : Prop :=
  ∀ (d : ℕ) (x : R.B.E), HasBlockDegreeLE l R d x → ∀ i, ∃ ψ ∈ (ρ i).fin, ψ ≠ 0 ∧ KTd d ψ
def TSpecS : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (f : UnitaryConverseTheorem.L1 K l → ℂ), UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l f → f ≠ 0 →
  ∃ ρ, ∃ R : UnitaryConverseTheorem.LeviCuspRealisation l ρ, R.pr f ≠ 0 ∧ BlockCoefficientsGelfandEigenvalues l R ∧ BlockDegreeYieldsFiniteVectors l R
def InducedBoundedDegreeVector : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) (d : ℕ), 1 ≤ n → IsInducedRepresentationElement l z R Φ →
  (∀ ℓ : R.B.E →L[ℂ] ℂ, KTd d fun a => ℓ (Φ a)) → ∃ x, HasBlockDegreeLE l R d x
theorem tSpecI_of (h : TSpecS) : TSpecI := fun K _ n l f hf h0 =>
  let ⟨ρ, R, a, b, _⟩ := h K n l f hf h0; ⟨ρ, R, a, b⟩
end TwistedTraceFormula.S
end
end
section
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
theorem cuspidalDataOfConstantTerm''_of (hL : LeviBoundedCuspForm) (hT : TSpecS) (hQ : ConstantTermEquivariant) (hR : ConstantTermInheritsProperties) (hZ : InducedExponentsExist) (hC : InducedBoundedDegreeVector) :
    CuspidalConstantTermDegree := by
  intro K _ n J V F lam c β d hn hJ hV hF hum hKT hE hH hβ hne hfine
  let l := lOf β
  simp only [CTz, not_forall] at hne
  obtain ⟨ν, E, q, g, hg⟩ := hne
  have H : MinimalConstantTermHyp J F lam l ν E := ⟨hn, hJ, hF, hum, hE, q, hfine⟩
  obtain ⟨hcb, hloc⟩ := hL K n J F lam l ν E H
  have t1 : LocalHarmonicAnalysis.FlathNumberField.tG (1 : GL (Fin n) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K)) = 1 := by
    simpa using LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self (1 : AutomorphicRepresentationsGL.GA K (Fin n))
  have hf0 : constantTermOnLevi l ν E F g.1 ≠ 0 := Function.ne_iff.2 ⟨1, by
    simp only [constantTermOnLevi, map_one, t1, one_mul, Pi.zero_apply]
    exact hg⟩
  obtain ⟨ρ, R, hpr, hinf, hseed⟩ := hT K n l _ (hcb g.1) hf0
  obtain ⟨hcont, heqv⟩ := hQ K n J F lam l ρ R ν E H hcb hloc
  have htk := hR K n J V F lam c d l ρ R ν E H hV hKT hH hcb hloc
  obtain ⟨z, Φ, hInd, htk'⟩ := hZ K n J V lam c d l ρ R (Phi0 l R ν E F) hn hcont ⟨g.1, hpr⟩ heqv htk
  obtain ⟨x, hx⟩ := hC K n l ρ z R Φ d hn hInd htk'.2
  exact ⟨l, ρ, z, R, Φ, rfl, hInd, htk'.1, hinf, htk'.2, hseed d x hx⟩
end TwistedTraceFormula.S
end
end
section
open Matrix Filter Topology MeasureTheory Set NumberField
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.S.ConstantTermDegree
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath EisensteinContinuation.N ContinuousLinearMap
open Complex (I)
theorem exists_factor_intertwiner_adjoint_ne_zero {J : Type} [Fintype J] [DecidableEq J] {Hs : J → Type} [∀ i, Group (Hs i)] [∀ i, TopologicalSpace (Hs i)]
    {π : ∀ i, URep (Hs i)} {B M} (T : LocalHarmonicAnalysis.RestrictedProductFlath.IsHilbertTensorProduct π B M) {x : B.E} (hx : x ≠ 0) (i) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (e : E ≃L[ℂ] (π i).E) : ∃ S : E →L[ℂ] B.E,
      (∀ g u u', e u' = (π i).ρ g (e u) → S u' = B.ρ (Pi.mulSingle i g) (S u)) ∧ adjoint S x ≠ 0 := by
  obtain ⟨a, ha⟩ := not_forall.1 fun z => hx (T.tot x z)
  obtain ⟨S, c1, c2⟩ := T.slot a i
  refine ⟨S.comp e.toContinuousLinearMap, fun g u u' b => (congrArg S b).trans (c1 _ _), fun z => ha ?_⟩
  have := ContinuousLinearMap.adjoint_inner_right (S.comp e.toContinuousLinearMap) (e.symm (a i)) x
  rw [z, inner_zero_right] at this
  simpa [c2] using this.symm
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, Cusp K (Fin (l.m i))}
def LeviBlockEmbedding (l : UnitaryConverseTheorem.Lev n) (i : Fin l.β.r) : GA K (Fin (l.m i)) →* UnitaryConverseTheorem.L1 K l :=
  (MonoidHom.mulSingle (fun i => G1 K (Fin (l.m i))) i).comp pjH
def HasIntertwinersFromLeviData (ρ : ∀ i, Cusp K (Fin (l.m i))) (B : URep (UnitaryConverseTheorem.L1 K l)) : Prop := ∀ x : B.E, x ≠ 0 → ∀ i, ∃ D : Dat (ρ i),
  D.s = 0 ∧ ∃ T : D.E.E →L[ℂ] B.E, (∀ g u, T (D.E.ρ g u) = B.ρ (LeviBlockEmbedding l i g) (T u)) ∧ adjoint T x ≠ 0
theorem nrm {G : Type} [Group G] (i : Fin l.β.r) (j0 : G →* GA K (Fin (l.m i)))
    (h : ∀ a, ∃ k, ∀ g, j0 g * a = a * j0 (k⁻¹ * g * k)) (a : UnitaryConverseTheorem.L1 K l) :
    ∃ k, ∀ g, ((LeviBlockEmbedding l i).comp j0) g * a = a * ((LeviBlockEmbedding l i).comp j0) (k⁻¹ * g * k) := by
  obtain ⟨k, hk⟩ := h (a i).1
  refine ⟨k, fun g => funext fun i' => ?_⟩
  show Pi.mulSingle (M := fun i => G1 K (Fin (l.m i))) i (pj (j0 g)) i' * a i' =
    a i' * Pi.mulSingle (M := fun i => G1 K (Fin (l.m i))) i (pj (j0 _)) i'
  by_cases e : i' = i
  · subst e
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, ← normOneProj_coe (a i'), ← normOneProj_mul, ← normOneProj_mul, hk]
  · rw [Pi.mulSingle_eq_of_ne e, Pi.mulSingle_eq_of_ne e, one_mul, mul_one]
theorem nR {m : ℕ} (w : RP K) (a : GA K (Fin m)) : ∃ k, ∀ g, jR w g * a = a * jR w (k⁻¹ * g * k) :=
  ⟨a.1.1 w, fun g => Prod.ext (Prod.ext (funext fun u => by
    by_cases e : u = w
    · subst e; simp [jR, mul_assoc]
    · simp [jR, e]) (by simp [jR])) (by simp [jR])⟩
theorem nC {m : ℕ} (w : CP K) (a : GA K (Fin m)) : ∃ k, ∀ g, jC w g * a = a * jC w (k⁻¹ * g * k) :=
  ⟨a.1.2 w, fun g => Prod.ext (Prod.ext (by simp [jC]) (funext fun u => by
    by_cases e : u = w
    · subst e; simp [jC, mul_assoc]
    · simp [jC, e])) (by simp [jC])⟩
theorem le_WP {𝕜 : Type} [RCLike 𝕜] {m : ℕ} (χ : Fin m → 𝕜 → ℂ) : Submodule.span ℂ (principalSeriesKFinite χ) ≤ SmoothEquivariantFunctions χ :=
  Submodule.span_le.2 fun f h => ⟨h.1, h.2.2⟩
theorem psR {r : ℕ} (e : Fin r → ℕ) (u : Fin r → ℂ) (m : ℕ) : ∃ c : ℂ, ∀ f ∈ SmoothEquivariantFunctions fun i => chR (e i) (u i),
    gelfandInvariantTrace (eG 1 0 (0 : ℝ) (MonoidHom.id _)) m f = c • f :=
  ps okR _ (fun a => u a + rhoB r a) (fun f a b h1 h2 => by rw [← eR_eq_eG]; exact (principalSeriesRealAction_holds r e u f a b h1 h2).2) m
theorem HasIntertwinersFromLeviData.ex {B} (h : HasIntertwinersFromLeviData ρ B) (i) : ∃ D : Dat (ρ i),
    D.s = 0 ∧ ∃ T : D.E.E →L[ℂ] B.E, (∀ g u, T (D.E.ρ g u) = B.ρ (LeviBlockEmbedding l i g) (T u)) ∧ T ≠ 0 := by
  have := B.nontriv
  obtain ⟨y, y0⟩ := exists_ne (0 : B.E)
  obtain ⟨D, hs, T, hT, t0⟩ := h y y0 i
  exact ⟨D, hs, T, hT, fun e => t0 (by simp [e])⟩
theorem plR {B} (h : HasIntertwinersFromLeviData ρ B) (i) (w : RP K) {x : B.E}
    (xr : ∀ ℓ : B.E →L[ℂ] ℂ, SmoothG fun g => ℓ (B.ρ (LeviBlockEmbedding l i (jR w g)) x)) (ℓ : B.E →L[ℂ] ℂ) (m : ℕ) :
    ∃ (e : Fin (l.m i) → ℕ) (u : Fin (l.m i) → ℂ), Finset.univ.val.map u = pz (restrictRealParameterToComplex ((ρ i).parR w)) ∧
      ∃ f ∈ principalSeriesKFinite (fun i => chR (e i) (u i)), f ≠ 0 ∧ ∃ c : ℂ, gelfandInvariantTrace (eR (MonoidHom.id _)) m f = c • f ∧
        gelfandInvariantTrace (eR (jR w)) m (fun g => ℓ (B.ρ (LeviBlockEmbedding l i g) x)) = c • fun g => ℓ (B.ρ (LeviBlockEmbedding l i g) x) := by
  obtain ⟨D, hs, T, hT, T0⟩ := h.ex i
  obtain ⟨β, a, ε, a0, a1, he, mp⟩ := (LocalHarmonicAnalysis.parR_iff (ρ i) w _).2 rfl
  have gS : IsGK (realStandardModule β a ε) := Loc.realStandardModule_eq_span β a ε ▸ Loc.isLieKModule_span_standard
  have lS : realStandardModule β a ε ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (Lr.G.InducingCharacterData β a ε i).1 (Lr.G.InducingCharacterData β a ε i).2) :=
    Submodule.span_le.2 fun _ h => Submodule.subset_span ((funext (Lr.G.realInducingCharacter_eq_realCharacter β a ε) :) ▸ h.1)
  obtain ⟨c, hc⟩ := psR (fun i => (Lr.G.InducingCharacterData β a ε i).1) (fun i => (Lr.G.InducingCharacterData β a ε i).2) m
  obtain ⟨f, f1, f2⟩ := place okR D hs T T0 hT (continuous_realPlaceEmbedding₂ w) (nrm i _ (nR _)) gS mp
    (fun f hf => hc f (le_WP _ (lS hf))) xr ℓ
  refine ⟨fun i => (Lr.G.InducingCharacterData β a ε i).1, fun i => (Lr.G.InducingCharacterData β a ε i).2, ?_, f, ?_, ?_⟩
  · rw [he, UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.pExponents_restrict_real_to_complex ε a0]
  · rw [BadulescuRenardClassification.span_principalSeriesKFinite] at lS; exact lS f1
  · rw [eR_eq_eG, eR_eq_eG]; exact f2
theorem plC {B} (h : HasIntertwinersFromLeviData ρ B) (i) (w : CP K) {x : B.E}
    (xc : ∀ ℓ : B.E →L[ℂ] ℂ, SmoothG fun g => ℓ (B.ρ (LeviBlockEmbedding l i (jC w g)) x)) (ℓ : B.E →L[ℂ] ℂ) (m : ℕ) {s : ℂ}
    (h2 : s = I ∨ s = -I) : ∃ a : Fin (l.m i) → ℤ × ℂ, (ρ i).parC w = Finset.univ.val.map a ∧
      ∃ f ∈ principalSeriesKFinite (fun i => chC (a i).1 (a i).2), f ≠ 0 ∧ ∃ c : ℂ, gelfandInvariantTrace (eH s (MonoidHom.id _)) m f = c • f ∧
        gelfandInvariantTrace (eH s (jC w)) m (fun g => ℓ (B.ρ (LeviBlockEmbedding l i g) x)) = c • fun g => ℓ (B.ρ (LeviBlockEmbedding l i g) x) := by
  obtain ⟨D, hs, T, hT, T0⟩ := h.ex i
  obtain ⟨a, a1, he, mp⟩ := (LocalHarmonicAnalysis.parC_jC_iff_eq (ρ i) w _).2 rfl
  obtain ⟨c, hc⟩ := ps (okC h2) _ _ (fun f a' b h3 h4 => (principalSeriesComplexAction_holds _ a s f a' b h2 h3 h4).2) m
  obtain ⟨f, f1, f2⟩ := place (okC h2) D hs T T0 hT (continuous_complexPlaceEmbedding w) (nrm i _ (nC _)) Loc.isGK_span_prin mp
    (fun f hf => hc f (le_WP _ hf)) xc ℓ
  rw [BadulescuRenardClassification.span_principalSeriesKFinite] at f1
  exact ⟨a, he, f, f1, f2⟩
theorem sl_of {π : ∀ i, URep (G1 K (Fin (l.m i)))} {B M} (T : LocalHarmonicAnalysis.RestrictedProductFlath.IsHilbertTensorProduct π B M) (hd : ∀ i, ∃ A : Dat (ρ i), A.s = 0 ∧
    ∃ S : A.E.E ≃L[ℂ] (π i).E, ∀ g u, S (A.E.ρ g u) = (π i).ρ (pj g) (S u)) : HasIntertwinersFromLeviData ρ (B.toURep T.nontriv T.irr) :=
  fun x hx i => by
  obtain ⟨A, b1, e, b2⟩ := hd i
  obtain ⟨S, c1, c2⟩ := exists_factor_intertwiner_adjoint_ne_zero T hx i e
  exact ⟨A, b1, S, fun g u => c1 _ _ _ (b2 g u), c2⟩
set_option maxHeartbeats 600000 in
open LocalHarmonicAnalysis.RestrictedProductFlath UnitaryConverseTheorem UC UnitaryConverseTheorem.Spec in
theorem spec (l : Lev n) (f : L1 K l → ℂ) (hf : IsBoundedLeviCuspForm₂ l f) (h0 : f ≠ 0) :
    ∃ ρ, ∃ R : LeviCuspRealisation l ρ, R.pr f ≠ 0 ∧ HasIntertwinersFromLeviData ρ R.B := by
  choose μ D hμ m1 m2 m3 using fun i => exists_m1 K (l.m i)
  have r := fun i => reductionTheoryStatement_numberField K _ (μ i) (D i) (hμ i) (m3 i _)
  have := fun i => WhittakerFunctionals.right_of_lattice (μ i) (m3 i _) (r i).1
  obtain ⟨φ, p1, p2⟩ := find (Γ := fun i => AutomorphicRepresentationsGL.Γ1 K (Fin (l.m i))) (𝒩 := fun i => AutomorphicRepresentationsGL.𝒩 K _) m1
    (fun i => specAbs (m3 i _) Γ1_fin (r i).1 (r i).2) hf h0
  choose σ s1 s2 using p1
  obtain ⟨B, M, pr, T, a1, a2, a3⟩ := realise m1 (fun i => m3 i _) (fd_pi m2 m3 _) (fun i => Γ1_fin) s1
  let ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)) := fun i =>
    ⟨up (σ i), ⟨0, up_cen _⟩, μ i, D i, hμ i, m3 i _, (up_res (σ i)).symm ▸ s1 i⟩
  refine ⟨ρ, ⟨fun i => up_cen _, B.toURep T.nontriv T.irr, pr, a1, a2, central _, fun v x hx s => ?_⟩,
    fun z => p2 (a3 f (fun i => ⟨φ i, s2 i⟩) hf z), sl_of T fun i => exists_datum_equiv_normOne (π := ρ i) (up_cen _) (m3 i _) (up_res (σ i)) (s1 i) rfl⟩
  have sm : ∀ x, IsOpen {g | B.ρ (leviLocalToNormOne l v g) x = x} → x ∈ LocalHarmonicAnalysis.OpenFixedVectors B (piJ fun i => j2 v) := fun x hx =>
    hx.mem_nhds (show B.ρ (piJ (fun i => j2 v) 1) x = x by rw [map_one, B.one])
  obtain ⟨q, q1, q2⟩ := T.fin2 (fun i => (fl v).lg) (fun i => ((ρ i).loc v).π)
    (fun i => exists_smoothTensorDecomposition_iso (fl v) (s1 i) (m3 i _) Γ1_fin (r i) _ (loc_res (ρ i) rfl v)) hx (sm x s)
  exact ⟨q, q1, fun x' g s' => q2 x' (sm x' s') g⟩
end
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, Cusp K (Fin (l.m i))}
theorem infB {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ} (h : HasIntertwinersFromLeviData ρ R.B) : BlockCoefficientsGelfandEigenvalues l R := fun i τ x xr xc ℓ => by
  by_cases hr : (InfinitePlace.mk τ).IsReal
  · rw [Cusp.inf, dif_pos hr, HasGelfandEigenvalues, dif_pos hr]
    exact plR h i ⟨InfinitePlace.mk τ, hr⟩ (x := x) (xr _) ℓ
  · rw [Cusp.inf, dif_neg hr, HasGelfandEigenvalues, dif_neg hr]
    intro m
    have k := fun s => plC h i ⟨InfinitePlace.mk τ, InfinitePlace.not_isReal_iff_isComplex.1 hr⟩ (x := x) (xc _) ℓ m
      (s := s)
    by_cases e : τ = (InfinitePlace.mk τ).embedding
    · simp only [if_pos e]
      exact (k _ (.inr rfl)).imp fun a q => ⟨by rw [q.1], q.2⟩
    · simp only [if_neg e]
      exact (k _ (.inl rfl)).imp fun a q => ⟨by rw [q.1], q.2⟩
theorem blockDegreeYieldsFiniteVectors_of_sl {R : UnitaryConverseTheorem.LeviCuspRealisation l ρ} (h : HasIntertwinersFromLeviData ρ R.B) : BlockDegreeYieldsFiniteVectors l R := fun d x hx i => by
  obtain ⟨D, hs, T, hT, t0⟩ := h x hx.1 i
  refine seed D t0 fun ℓ => ?_
  obtain ⟨P, p1, p2⟩ := hx.2 i (ℓ.comp (adjoint T))
  exact ⟨P, p1, fun k hk => (congrArg ℓ (adj_tw T _ _ (hT k) x).symm).trans (p2 k hk)⟩
end TwistedTraceFormula.S.ConstantTermDegree
namespace TwistedTraceFormula.S
theorem tSpecS : TSpecS := fun K _ n l f hf h0 =>
  let ⟨ρ, R, a, b⟩ := ConstantTermDegree.spec l f hf h0; ⟨ρ, R, a, ConstantTermDegree.infB b, ConstantTermDegree.blockDegreeYieldsFiniteVectors_of_sl b⟩
theorem tSpecI : TSpecI := tSpecI_of tSpecS
end TwistedTraceFormula.S
end
end
